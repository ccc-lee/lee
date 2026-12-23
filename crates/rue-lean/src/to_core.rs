//! Translating Lean declarations into Rue's kernel and checking them there.
//!
//! The translation is untrusted: every declaration it produces is added
//! with `rue_core::add_command`, which checks it, and the result can be
//! printed as `.core` and rechecked by `rue-check`.
//!
//! - Lean definitions unfold freely in Lean's kernel, so they become
//!   `abbrev`s; Lean `opaque` constants stay opaque.
//! - `unsafe` and `partial` declarations are refused, and so is every axiom
//!   but `propext`, `Classical.choice` and `Quot.sound` (the others in
//!   `Init.Prelude` are the compiler's: `lcProof`, `sorryAx`, …). Whatever
//!   depends on a refused declaration is refused too.
//! - A name the environment already has (Rue's prelude: `Nat`, `Bool`,
//!   `Nat.add`, …) is not declared again: its Lean type must be
//!   definitionally equal to the one there.
//! - Inductive types are declared from their type and constructors; Rue's
//!   kernel makes the recursor, whose type must agree with Lean's.

use crate::decl::{self, BinderInfo as LBi, Component, Decl, Kind, Lit};
use crate::olean::OleanError;
use crate::{open_module, Reader};
use rue_core::bignum::BigNat;
use rue_core::env::Transparency;
use rue_core::expr::{Binder, BinderInfo, Kind as RKind, Mult};
use rue_core::inductive::{IndBlock, IndType};
use rue_core::syntax::Command;
use rue_core::{add_command, Environment, Expr, Level, Name, TypeChecker};
use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::rc::Rc;

/// Axioms an import may rest on.
pub const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// What became of one Lean declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    /// Declared in Rue's environment and checked.
    Added,
    /// Already there (Rue's prelude, or the kernel made it with its
    /// inductive type), with an equal type.
    Matched,
    /// Not imported, and why.
    Refused(String),
}

/// A Lean name as a Rue name: components that Rue's `.core` syntax would
/// not read are mangled (`0` → `_0`, `x@y` → `x_x40_y`).
pub fn rue_name(n: &decl::Name) -> Name {
    let mut out = String::new();
    for (i, c) in n.0.iter().enumerate() {
        if i > 0 {
            out.push('.');
        }
        match c {
            Component::Num(k) => out.push_str(&format!("_{k}")),
            Component::Str(s) => {
                for (j, ch) in s.chars().enumerate() {
                    let ok = if j == 0 {
                        ch.is_alphabetic() || ch == '_' || (ch as u32 > 0x7f && !"→λ∀".contains(ch))
                    } else {
                        ch.is_alphanumeric()
                            || ch == '_'
                            || ch == '\''
                            || ch == '!'
                            || ch == '?'
                            || (ch as u32 > 0x7f && !"→λ∀".contains(ch))
                    };
                    if ok {
                        out.push(ch);
                    } else {
                        out.push_str(&format!("_x{:x}_", ch as u32));
                    }
                }
                if s.is_empty() {
                    out.push_str("_e");
                }
            }
        }
    }
    if out.is_empty() {
        out.push_str("_anon");
    }
    Rc::from(out.as_str())
}

/// A binder name for printing: the last string component when it is a
/// plain identifier, else `x`.
fn binder_name(n: &decl::Name) -> Name {
    let hygienic =
        n.0.iter()
            .any(|c| matches!(c, Component::Str(s) if &**s == "_@"));
    match n.0.last() {
        Some(Component::Str(s))
            if !hygienic
                && s.chars()
                    .next()
                    .is_some_and(|c| c.is_alphabetic() || c == '_')
                && s.chars()
                    .all(|c| c.is_alphanumeric() || c == '_' || c == '\'') =>
        {
            Rc::from(&**s)
        }
        _ => Rc::from("x"),
    }
}

fn level(l: &decl::Level) -> Level {
    match l {
        decl::Level::Zero => Level::Zero,
        decl::Level::Succ(a) => Level::Succ(Rc::new(level(a))),
        decl::Level::Max(a, b) => Level::Max(Rc::new(level(a)), Rc::new(level(b))),
        decl::Level::IMax(a, b) => Level::IMax(Rc::new(level(a)), Rc::new(level(b))),
        decl::Level::Param(n) => Level::Param(rue_name(n)),
    }
}

fn nat_of_limbs(ls: &[u64]) -> BigNat {
    let mut n = BigNat::from_u64(0);
    for (i, l) in ls.iter().enumerate() {
        n = n.add(&BigNat::from_u64(*l).shl(64 * i as u64));
    }
    n
}

/// The constants a Lean term mentions, and whether it has a string
/// literal (which needs `String.ofList`, `Char.ofNat`, `List`).
fn consts(e: &decl::Expr, out: &mut Vec<decl::Name>, seen: &mut HashSet<*const decl::Expr>) {
    if !seen.insert(e as *const _) {
        return;
    }
    match e {
        decl::Expr::Const(n, _) => out.push(n.clone()),
        decl::Expr::App(f, a) => {
            consts(f, out, seen);
            consts(a, out, seen);
        }
        decl::Expr::Lam(_, _, t, b) | decl::Expr::Pi(_, _, t, b) => {
            consts(t, out, seen);
            consts(b, out, seen);
        }
        decl::Expr::Let(_, t, v, b) => {
            consts(t, out, seen);
            consts(v, out, seen);
            consts(b, out, seen);
        }
        decl::Expr::Proj(s, _, x) => {
            out.push(s.clone());
            consts(x, out, seen);
        }
        decl::Expr::Lit(Lit::Str(_)) => {
            for n in [
                "String.ofList",
                "Char.ofNat",
                "List.cons",
                "List.nil",
                "Char",
            ] {
                out.push(parse_name(n));
            }
        }
        decl::Expr::BVar(_) | decl::Expr::Sort(_) | decl::Expr::Lit(Lit::Nat(_)) => {}
    }
}

pub fn parse_name(s: &str) -> decl::Name {
    decl::Name(s.split('.').map(|p| Component::Str(Rc::from(p))).collect())
}

/// Lean `Expr` → Rue `Expr`, memoized on shared subterms.
struct Tr {
    memo: HashMap<*const decl::Expr, Expr>,
}

impl Tr {
    fn expr(&mut self, e: &Rc<decl::Expr>) -> Result<Expr, String> {
        let key = Rc::as_ptr(e);
        if let Some(r) = self.memo.get(&key) {
            return Ok(r.clone());
        }
        let r = match &**e {
            decl::Expr::BVar(i) => Expr::bvar(u32::try_from(*i).map_err(|_| "bvar index")?),
            decl::Expr::Sort(l) => Expr::sort(level(l)),
            decl::Expr::Const(n, ls) => {
                Expr::cnst(rue_name(n), ls.iter().map(|l| level(l)).collect())
            }
            decl::Expr::App(f, a) => Expr::app(self.expr(f)?, self.expr(a)?),
            decl::Expr::Lam(n, bi, t, b) | decl::Expr::Pi(n, bi, t, b) => {
                let mut binder = Binder::named(binder_name(n));
                binder.info = match bi {
                    LBi::Default => BinderInfo::Default,
                    LBi::Implicit | LBi::StrictImplicit => BinderInfo::Implicit,
                    LBi::InstImplicit => BinderInfo::Instance,
                };
                let (t, b) = (self.expr(t)?, self.expr(b)?);
                if matches!(&**e, decl::Expr::Lam(..)) {
                    Expr::lam(binder, t, b)
                } else {
                    Expr::pi(binder, t, b)
                }
            }
            decl::Expr::Let(n, t, v, b) => {
                Expr::let_(binder_name(n), self.expr(t)?, self.expr(v)?, self.expr(b)?)
            }
            decl::Expr::Lit(Lit::Nat(ls)) => Expr::nat(nat_of_limbs(ls)),
            decl::Expr::Lit(Lit::Str(s)) => {
                // As Lean's kernel (4.37) reads it: `String.ofList [Char.ofNat c, …]`.
                let ch = Expr::cnst("Char".into(), vec![]);
                let mut list =
                    Expr::app(Expr::cnst("List.nil".into(), vec![Level::Zero]), ch.clone());
                for c in s.chars().rev() {
                    let k = Expr::app(
                        Expr::cnst("Char.ofNat".into(), vec![]),
                        Expr::nat(BigNat::from_u64(c as u64)),
                    );
                    list = Expr::apps(
                        Expr::cnst("List.cons".into(), vec![Level::Zero]),
                        [ch.clone(), k, list],
                    );
                }
                Expr::app(Expr::cnst("String.ofList".into(), vec![]), list)
            }
            decl::Expr::Proj(s, i, x) => Expr::proj(
                rue_name(s),
                u32::try_from(*i).map_err(|_| "projection index")?,
                self.expr(x)?,
            ),
        };
        self.memo.insert(key, r.clone());
        Ok(r)
    }
}

/// Lean declarations from a set of modules, imported into a Rue
/// environment one at a time, each after what it depends on.
pub struct Importer {
    pub env: Environment,
    decls: HashMap<String, Decl>,
    loaded: HashSet<String>,
    libdir: PathBuf,
    /// Every decision, in the order taken.
    pub outcomes: Vec<(String, Outcome)>,
    done: HashMap<String, Outcome>,
    /// The commands added, in order, for printing as `.core`.
    pub commands: Vec<Command>,
    quot_done: bool,
    tr: Tr,
}

impl Importer {
    pub fn new(libdir: PathBuf) -> Importer {
        Importer {
            env: rue_core::prelude::environment(),
            decls: HashMap::new(),
            loaded: HashSet::new(),
            libdir,
            outcomes: Vec::new(),
            done: HashMap::new(),
            commands: Vec::new(),
            quot_done: false,
            tr: Tr {
                memo: HashMap::new(),
            },
        }
    }

    /// Loads a module (`Init.Prelude`) and, first, the modules it imports.
    pub fn load(&mut self, module: &str) -> Result<(), OleanError> {
        if !self.loaded.insert(module.to_string()) {
            return Ok(());
        }
        let mut path = self.libdir.clone();
        for p in module.split('.') {
            path.push(p);
        }
        path.set_extension("olean");
        let olean = open_module(&path)?;
        let mut r = Reader::new(&olean);
        for m in r.imports()? {
            self.load(&m.to_string())?;
        }
        for d in r.decls()? {
            self.decls.insert(d.name.to_string(), d);
        }
        Ok(())
    }

    /// The names of all loaded declarations, sorted.
    pub fn names(&self) -> Vec<String> {
        let mut v: Vec<String> = self.decls.keys().cloned().collect();
        v.sort();
        v
    }

    pub fn has(&self, name: &str) -> bool {
        self.decls.contains_key(name)
    }

    pub fn outcome(&self, name: &str) -> Option<&Outcome> {
        self.done.get(name)
    }

    fn settle(&mut self, name: &str, o: Outcome) -> Outcome {
        self.outcomes.push((name.to_string(), o.clone()));
        self.done.insert(name.to_string(), o.clone());
        o
    }

    /// The Lean declarations `name` needs first.
    fn deps(&self, d: &Decl) -> Vec<String> {
        let mut out = Vec::new();
        let mut seen = HashSet::new();
        consts(&d.ty, &mut out, &mut seen);
        // Already in the environment (Rue's prelude): only the type is
        // compared, so only the type's constants are needed.
        let builtin = self.env.get(&rue_name(&d.name)).is_some();
        match &d.kind {
            _ if builtin => {}
            Kind::Def { value, .. } | Kind::Thm { value } | Kind::Opaque { value, .. } => {
                consts(value, &mut out, &mut seen)
            }
            Kind::Induct { all, ctors, .. } => {
                // The whole block: every type's constructors' types.
                for t in all {
                    if let Some(Decl {
                        kind: Kind::Induct { ctors: cs, .. },
                        ..
                    }) = self.decls.get(&t.to_string())
                    {
                        for c in cs {
                            if let Some(cd) = self.decls.get(&c.to_string()) {
                                consts(&cd.ty, &mut out, &mut seen);
                            }
                        }
                    }
                }
                let _ = ctors;
            }
            Kind::Ctor { induct, .. } => out.push(induct.clone()),
            Kind::Rec { all, .. } => out.extend(all.iter().cloned()),
            Kind::Quot(_) => out.push(parse_name("Eq")),
            Kind::Axiom { .. } => {}
        }
        let mut names: Vec<String> = out.into_iter().map(|n| n.to_string()).collect();
        names.sort();
        names.dedup();
        // A block's own members are not dependencies of each other.
        let own: Vec<String> = match &d.kind {
            Kind::Induct { all, .. } => {
                let mut v: Vec<String> = all.iter().map(|n| n.to_string()).collect();
                for t in all {
                    if let Some(Decl {
                        kind: Kind::Induct { ctors, .. },
                        ..
                    }) = self.decls.get(&t.to_string())
                    {
                        v.extend(ctors.iter().map(|c| c.to_string()));
                    }
                }
                v
            }
            _ => vec![d.name.to_string()],
        };
        names.retain(|n| !own.contains(n));
        names
    }

    /// Imports `name` and everything it needs.
    pub fn import(&mut self, name: &str) -> Outcome {
        // Depth-first, without recursion: Lean's dependency chains are deep.
        let mut stack: Vec<(String, bool)> = vec![(name.to_string(), false)];
        let mut on_stack: HashSet<String> = HashSet::new();
        while let Some((n, expanded)) = stack.pop() {
            if self.done.contains_key(&n) {
                continue;
            }
            if !expanded {
                let Some(d) = self.decls.get(&n) else {
                    self.settle(&n, Outcome::Refused("not in the loaded modules".into()));
                    continue;
                };
                if !on_stack.insert(n.clone()) {
                    continue;
                }
                let deps = self.deps(d);
                stack.push((n.clone(), true));
                for dep in deps {
                    if !self.done.contains_key(&dep) && !on_stack.contains(&dep) {
                        stack.push((dep, false));
                    }
                }
                continue;
            }
            on_stack.remove(&n);
            let d = self.decls.get(&n).expect("loaded");
            let deps = self.deps(d);
            if let Some(bad) = deps
                .iter()
                .find(|x| matches!(self.done.get(*x), Some(Outcome::Refused(_)) | None))
            {
                let why = match self.done.get(bad) {
                    Some(Outcome::Refused(_)) => format!("depends on `{bad}`, which was refused"),
                    _ => format!("depends on `{bad}` in a cycle"),
                };
                self.settle(&n, Outcome::Refused(why));
                continue;
            }
            let o = self.add_one(&n);
            self.settle(&n, o);
        }
        self.done
            .get(name)
            .cloned()
            .unwrap_or(Outcome::Refused("not reached".into()))
    }

    fn add(&mut self, cmd: Command) -> Result<(), String> {
        add_command(&mut self.env, &cmd).map_err(|e| format!("refused by the kernel: {e}"))?;
        self.commands.push(cmd);
        Ok(())
    }

    /// Translates and adds one declaration whose dependencies are in.
    fn add_one(&mut self, name: &str) -> Outcome {
        if std::env::var_os("RUE_LEAN_TRACE").is_some() {
            eprintln!("checking {name}");
        }
        match self.add_one_inner(name) {
            Ok(o) => o,
            Err(e) => Outcome::Refused(e),
        }
    }

    fn add_one_inner(&mut self, name: &str) -> Result<Outcome, String> {
        let d = self.decls.get(name).expect("loaded");
        let rname = rue_name(&d.name);
        let lparams: Vec<Name> = d.lparams.iter().map(rue_name).collect();
        let ty = self.tr.expr(&d.ty.clone())?;
        // Already there: the prelude, or made with an inductive block.
        if self.env.get(&rname).is_some() {
            return self
                .same_type(&rname, &lparams, &ty)
                .map(|_| Outcome::Matched);
        }
        let d = self.decls.get(name).expect("loaded");
        let cmd = match &d.kind {
            Kind::Axiom { unsafe_ } => {
                if *unsafe_ || !ALLOWED_AXIOMS.contains(&name) {
                    return Err(format!("`{name}` is an axiom Rue does not accept"));
                }
                Command::Axiom {
                    name: rname,
                    lparams,
                    ty,
                }
            }
            Kind::Def { value, safety } => {
                if *safety != 1 {
                    return Err("an unsafe or partial definition".into());
                }
                let value = value.clone();
                Command::Def {
                    name: rname,
                    lparams,
                    ty,
                    value: self.tr.expr(&value)?,
                    transparency: Transparency::Abbrev,
                    unfold: vec![],
                }
            }
            Kind::Thm { value } => {
                let value = value.clone();
                Command::Theorem {
                    name: rname,
                    lparams,
                    ty,
                    value: self.tr.expr(&value)?,
                    unfold: vec![],
                }
            }
            Kind::Opaque { value, unsafe_ } => {
                if *unsafe_ {
                    return Err("an unsafe opaque constant".into());
                }
                let value = value.clone();
                Command::Def {
                    name: rname,
                    lparams,
                    ty,
                    value: self.tr.expr(&value)?,
                    transparency: Transparency::Opaque,
                    unfold: vec![],
                }
            }
            Kind::Quot(_) => {
                if self.quot_done {
                    return Err("`Quot` was declared but this constant is missing".into());
                }
                self.quot_done = true;
                self.add(Command::Quot)?;
                return self
                    .same_type(&rname, &lparams, &ty)
                    .map(|_| Outcome::Added);
            }
            Kind::Induct {
                all,
                nparams,
                unsafe_,
                ..
            } => {
                if *unsafe_ {
                    return Err("an unsafe inductive type".into());
                }
                let (all, nparams) = (all.clone(), *nparams as usize);
                let mut types = Vec::new();
                for t in &all {
                    let td = self
                        .decls
                        .get(&t.to_string())
                        .ok_or("a block member is missing")?;
                    let Kind::Induct { ctors, .. } = &td.kind else {
                        return Err("a block member is not an inductive type".into());
                    };
                    let (tty, ctors) = (td.ty.clone(), ctors.clone());
                    let mut cs = Vec::new();
                    for c in ctors {
                        let cd = self
                            .decls
                            .get(&c.to_string())
                            .ok_or("a constructor is missing")?;
                        let cty = cd.ty.clone();
                        cs.push((rue_name(&c), self.tr.expr(&cty)?));
                    }
                    types.push(IndType {
                        name: rue_name(t),
                        ty: self.tr.expr(&tty)?,
                        ctors: cs,
                    });
                }
                Command::Inductive(IndBlock {
                    lparams,
                    nparams,
                    types,
                })
            }
            Kind::Ctor { .. } | Kind::Rec { .. } => {
                return Err("its inductive type did not declare it".into());
            }
        };
        self.add(cmd)?;
        Ok(Outcome::Added)
    }

    /// The declaration `name` in the environment has type `ty` (with
    /// level parameters renamed to `lparams`).
    fn same_type(&self, name: &str, lparams: &[Name], ty: &Expr) -> Result<(), String> {
        let have = self.env.get(name).ok_or("missing")?;
        if have.lparams.len() != lparams.len() {
            return Err(format!(
                "`{name}` has {} universe parameters in Rue and {} in Lean",
                have.lparams.len(),
                lparams.len()
            ));
        }
        let ls: Vec<Level> = lparams.iter().map(|p| Level::Param(p.clone())).collect();
        let have_ty = plain(&have.ty.instantiate_levels(&have.lparams, &ls));
        let ty = &plain(ty);
        let mut tc = TypeChecker::new(&self.env, lparams.to_vec(), vec![]);
        match tc.is_def_eq(&have_ty, ty) {
            Ok(true) => Ok(()),
            Ok(false) => Err(format!(
                "`{name}` has a different type in Rue:\n  Rue:  {}\n  Lean: {}",
                rue_core::print::expr_to_string(&have_ty, &[]),
                rue_core::print::expr_to_string(ty, &[])
            )),
            Err(e) => Err(format!("comparing the type of `{name}`: {e}")),
        }
    }
}

/// `e` with every binder explicit and unrestricted: Lean has neither
/// implicitness in its kernel nor multiplicities, so types are compared
/// without them.
fn plain(e: &Expr) -> Expr {
    fn go(e: &Expr, memo: &mut HashMap<Expr, Expr>) -> Expr {
        if let Some(r) = memo.get(e) {
            return r.clone();
        }
        let r = match e.kind() {
            RKind::App(f, a) => Expr::app(go(f, memo), go(a, memo)),
            RKind::Lam(b, t, x) | RKind::Pi(b, t, x) => {
                let mut b = b.clone();
                b.info = BinderInfo::Default;
                b.mult = Mult::Many;
                let (t, x) = (go(t, memo), go(x, memo));
                if matches!(e.kind(), RKind::Lam(..)) {
                    Expr::lam(b, t, x)
                } else {
                    Expr::pi(b, t, x)
                }
            }
            RKind::Let(n, t, v, x) => Expr::let_(n.clone(), go(t, memo), go(v, memo), go(x, memo)),
            RKind::Proj(s, i, x) => Expr::proj(s.clone(), *i, go(x, memo)),
            _ => e.clone(),
        };
        memo.insert(e.clone(), r.clone());
        r
    }
    go(e, &mut HashMap::new())
}
