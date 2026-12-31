//! Declarations.

use crate::elab::{binder_info, err, merr, EResult, Elab, ElabError, RecCtx, StructRec};
use crate::meta::{MOrigin, Meta};
use crate::{Diagnostic, RuntimeDef, State, StructInfo};
use lee_core::env::{DeclKind, Transparency};
use lee_core::expr::{BinderInfo, Expr, Kind};
use lee_core::inductive::{IndBlock, IndType};
use lee_core::level::{Level, Name};
use lee_core::syntax::Command;
use lee_syntax::ast::{self, DefBody, DefKind, Pos};
use std::collections::HashMap;

/// Imports first, so their operators are known when the file is lexed.
fn preload_imports(st: &mut State, src: &str) -> Result<(), Diagnostic> {
    let imports: Vec<&str> = src
        .lines()
        .map(|l| if l.starts_with("import ") { l } else { "" })
        .collect();
    if imports.iter().any(|l| !l.is_empty()) {
        if let Ok(decls) = lee_syntax::parse_file(&imports.join("\n")) {
            elab_decls(st, &decls)?;
        }
    }
    Ok(())
}

/// Elaborates a file and goes on after a declaration that fails: every
/// error, in order. (A later declaration that uses a failed one fails too.)
pub fn elab_source_all(st: &mut State, src: &str) -> Vec<Diagnostic> {
    if let Err(d) = preload_imports(st, src) {
        return vec![d];
    }
    let decls = match lee_syntax::parse_file(src) {
        Ok(d) => d,
        Err(e) => {
            return vec![Diagnostic {
                file: st.file.clone(),
                pos: e.pos,
                msg: e.msg,
            }]
        }
    };
    let saved_src = std::mem::replace(&mut st.src, src.to_string());
    let saved_digest = std::mem::replace(&mut st.src_digest, crate::cache::digest(src));
    let mut out = Vec::new();
    for (i, d) in decls.iter().enumerate() {
        st.decl_text = decl_text(src, &decls, i);
        if let Err(e) = elab_decl_at(st, d) {
            if let ast::Decl::Def { name, .. } = d {
                let full = if st.ns.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", st.ns)
                };
                st.failed_decls.insert(full);
            }
            out.push(Diagnostic {
                file: st.file.clone(),
                pos: e.pos,
                msg: e.msg,
            });
        }
    }
    st.src = saved_src;
    st.src_digest = saved_digest;
    if let Some((_, n, _, _)) = st.blocks.last() {
        out.push(Diagnostic {
            file: st.file.clone(),
            pos: Pos { line: 1, col: 1 },
            msg: format!("missing `end {n}`"),
        });
    }
    out
}

pub fn elab_source(st: &mut State, src: &str) -> Result<(), Diagnostic> {
    preload_imports(st, src)?;
    let decls = lee_syntax::parse_file(src).map_err(|e| Diagnostic {
        file: st.file.clone(),
        pos: e.pos,
        msg: e.msg,
    })?;
    let saved_src = std::mem::replace(&mut st.src, src.to_string());
    let saved_digest = std::mem::replace(&mut st.src_digest, crate::cache::digest(src));
    let r = elab_decls(st, &decls);
    st.src = saved_src;
    st.src_digest = saved_digest;
    r?;
    if let Some((_, n, _, _)) = st.blocks.last() {
        let n = n.clone();
        return Err(Diagnostic {
            file: st.file.clone(),
            pos: Pos { line: 1, col: 1 },
            msg: format!("missing `end {n}`"),
        });
    }
    Ok(())
}

fn elab_decls(st: &mut State, decls: &[ast::Decl]) -> Result<(), Diagnostic> {
    // `LEE_TIMINGS=MS` prints every declaration that takes MS milliseconds
    // or more to elaborate and check.
    let timings: Option<u128> = std::env::var("LEE_TIMINGS")
        .ok()
        .map(|v| v.parse().unwrap_or(100));
    let src = st.src.clone();
    for (i, d) in decls.iter().enumerate() {
        let start = std::time::Instant::now();
        st.decl_text = decl_text(&src, decls, i);
        elab_decl_at(st, d).map_err(|e| Diagnostic {
            file: st.file.clone(),
            pos: e.pos,
            msg: e.msg,
        })?;
        if let Some(min) = timings {
            let ms = start.elapsed().as_millis();
            if ms >= min {
                let p = d.pos();
                eprintln!("timing: {}:{}: {ms} ms", st.file, p.line);
            }
        }
    }
    Ok(())
}

/// A cached proof of the theorem `spec`, if the cache has one whose
/// statement is the one the source elaborates to now (the statement is
/// elaborated, the proof is not): universe parameters, statement, proof
/// and the definitions it unfolds. The kernel still checks the proof.
fn cached_proof(
    st: &State,
    spec: &DefSpec,
    key: &str,
    full: &str,
) -> Option<(Vec<Name>, Expr, Expr, Vec<Name>)> {
    let Command::Theorem {
        lparams,
        ty,
        value,
        unfold,
        ..
    } = crate::cache::load(key, full)?
    else {
        return None;
    };
    let (lps, t, _) = elab_defn(st, spec, Mode::Header).ok()?;
    // As the full elaboration leaves it.
    let t = crate::meta::clean(&t);
    let show = |e: &Expr| lee_core::print::expr_to_string(e, &[]);
    (lps == lparams && show(&t) == show(&ty)).then_some((lps, t, value, unfold))
}

/// The source text of `decls[i]`: up to the next declaration.
fn decl_text(src: &str, decls: &[ast::Decl], i: usize) -> String {
    let a = decls[i].pos();
    let b = decls.get(i + 1).map(|d| d.pos()).unwrap_or(Pos {
        line: u32::MAX,
        col: 1,
    });
    slice(src, a, b)
}

/// `value` with each proof in it (a maximal subterm whose type is a `Prop`)
/// replaced by a theorem `NAME.proof_k` that lists `unfold`, applied to the
/// variables bound around it; and those theorems.
fn lift_proofs(
    st: &State,
    name: &str,
    lps: &[Name],
    value: &Expr,
    unfold: &[Name],
) -> (Expr, Vec<Command>) {
    use lee_core::expr::Kind;
    struct Lift<'a, 'b> {
        tc: lee_core::tc::TypeChecker<'a>,
        locals: Vec<(u64, lee_core::expr::Binder, Expr)>,
        out: Vec<Command>,
        name: &'b str,
        lps: &'b [Name],
        unfold: &'b [Name],
    }
    impl Lift<'_, '_> {
        fn is_proof(&mut self, e: &Expr) -> bool {
            match self.tc.infer(e) {
                Ok(t) => self.tc.is_prop(&t).unwrap_or(false),
                Err(_) => false,
            }
        }
        fn lift(&mut self, e: &Expr) -> Expr {
            let Ok(ty) = self.tc.infer(e) else {
                return e.clone();
            };
            let ids: Vec<u64> = self.locals.iter().map(|l| l.0).collect();
            let mut t = ty.abstract_fvars(&ids);
            let mut v = e.abstract_fvars(&ids);
            for (i, (_, b, lty)) in self.locals.iter().enumerate().rev() {
                let lty = lty.abstract_fvars(&ids[..i]);
                t = Expr::pi(b.clone(), lty.clone(), t);
                v = Expr::lam(b.clone(), lty, v);
            }
            let n = format!("{}.proof_{}", self.name, self.out.len() + 1);
            self.out.push(Command::Theorem {
                name: n.as_str().into(),
                lparams: self.lps.to_vec(),
                ty: t,
                value: v,
                unfold: self.unfold.to_vec(),
            });
            let ls = self.lps.iter().map(|p| Level::param(p)).collect();
            Expr::apps(
                Expr::cnst(n.as_str().into(), ls),
                self.locals.iter().map(|l| Expr::fvar(l.0)),
            )
        }
        fn go(&mut self, e: &Expr) -> Expr {
            match e.kind() {
                Kind::Lam(b, t, body) => {
                    let fv = self.tc.push_local(b.clone(), t.clone(), None);
                    let Kind::FVar(id) = fv.kind() else {
                        return e.clone();
                    };
                    let id = *id;
                    self.locals.push((id, b.clone(), t.clone()));
                    let r = self.go(&body.instantiate1(&fv));
                    self.locals.pop();
                    Expr::lam(b.clone(), t.clone(), r.abstract_fvars(&[id]))
                }
                Kind::App(..) => {
                    let (h, args) = e.unfold_apps();
                    let args: Vec<Expr> = args
                        .iter()
                        .map(|a| {
                            if self.is_proof(a) {
                                self.lift(a)
                            } else {
                                self.go(a)
                            }
                        })
                        .collect();
                    Expr::apps(h, args)
                }
                _ => e.clone(),
            }
        }
    }
    let mut l = Lift {
        tc: lee_core::tc::TypeChecker::new(&st.env, lps.to_vec(), unfold.to_vec()),
        locals: Vec::new(),
        out: Vec::new(),
        name,
        lps,
        unfold,
    };
    let v = if l.is_proof(value) {
        l.lift(value)
    } else {
        l.go(value)
    };
    (v, l.out)
}

fn add(st: &mut State, cmd: &Command, pos: Pos) -> EResult<()> {
    lee_core::add_command(&mut st.env, cmd)
        .map(|_| ())
        .inspect_err(|_| {
            if std::env::var("LEE_DEBUG").is_ok() {
                if let Command::Def { value, .. } | Command::Theorem { value, .. } = cmd {
                    eprintln!(
                        "kernel rejected value: {}",
                        lee_core::print::expr_to_string(value, &[])
                    );
                }
            }
        })
        .map_err(|e| ElabError {
            pos,
            msg: format!("the kernel rejected `{}`: {}", cmd.name(), e.msg),
            auto: None,
        })
}

fn check_fresh(st: &State, n: &str, pos: Pos) -> EResult<()> {
    if st.env.get(n).is_some() {
        return err(pos, format!("`{n}` is already declared"));
    }
    Ok(())
}

/// The `variable`s a declaration mentions, as leading binders: those named
/// in it, those their types name, and instance binders about them.
/// Whether `e` mentions `n` free: binders of `∀`, `fun`, `∃` and `→`
/// shadow it (leemath #33); other forms are looked at as text, which may
/// count a bound occurrence.
fn mentions_free(e: &ast::Expr, n: &str) -> bool {
    use ast::ExprKind as K;
    match &e.kind {
        K::Ident(m, _) | K::Explicit(m, _) => {
            m == n || m.strip_prefix(n).is_some_and(|r| r.starts_with('.'))
        }
        K::Pi(bs, b) | K::Lam(bs, b) | K::Exists(bs, b) => {
            binders_mention(bs, n, || mentions_free(b, n))
        }
        K::Arrow(a, b) => mentions_free(a, n) || mentions_free(b, n),
        K::App(f, args) => {
            mentions_free(f, n)
                || args.iter().any(|a| match a {
                    ast::Arg::Pos(x) | ast::Arg::Named(_, x) => mentions_free(x, n),
                })
        }
        K::BinOp(_, a, b) => mentions_free(a, n) || mentions_free(b, n),
        K::UnOp(_, a) => mentions_free(a, n),
        K::Ascribe(a, b) => mentions_free(a, n) || mentions_free(b, n),
        K::Num(_) | K::Str(_) | K::Char(_) | K::Sort(_) | K::Type(_) | K::Prop | K::Hole => false,
        _ => {
            let t = format!("{e:?}");
            t.contains(&format!("Ident(\"{n}\"")) || t.contains(&format!("Ident(\"{n}."))
        }
    }
}

/// Binders in order, then `rest`: a binder named `n` shadows it after.
fn binders_mention(bs: &[ast::Binder], n: &str, rest: impl FnOnce() -> bool) -> bool {
    for b in bs {
        if b.ty.as_ref().is_some_and(|t| mentions_free(t, n)) {
            return true;
        }
        if b.name == n {
            return false;
        }
    }
    rest()
}

/// Whether a declaration's statement (and, for a `def`, body) mentions the
/// variable `n`.
fn decl_mentions(d: &ast::Decl, n: &str) -> bool {
    let opt = |e: &Option<ast::Expr>| e.as_ref().is_some_and(|t| mentions_free(t, n));
    let text = |x: &dyn std::fmt::Debug| {
        let t = format!("{x:?}");
        t.contains(&format!("Ident(\"{n}\"")) || t.contains(&format!("Ident(\"{n}."))
    };
    match d {
        ast::Decl::Def {
            kind: ast::DefKind::Theorem,
            binders,
            ty: Some(ty),
            ..
        } => binders_mention(binders, n, || mentions_free(ty, n)),
        ast::Decl::Def {
            binders, ty, body, ..
        } => binders_mention(binders, n, || opt(ty) || text(body)),
        ast::Decl::Axiom { binders, ty, .. } => {
            binders_mention(binders, n, || mentions_free(ty, n))
        }
        ast::Decl::Inductive {
            binders, ty, ctors, ..
        } => binders_mention(binders, n, || {
            opt(ty)
                || ctors
                    .iter()
                    .any(|c| binders_mention(&c.binders, n, || opt(&c.ty)))
        }),
        ast::Decl::Structure {
            binders,
            extends,
            ty,
            fields,
            ..
        } => binders_mention(binders, n, || {
            extends.iter().any(|e| mentions_free(e, n))
                || opt(ty)
                || fields.iter().any(|f| {
                    binders_mention(&f.binders, n, || mentions_free(&f.ty, n) || opt(&f.default))
                })
        }),
        _ => false,
    }
}

fn with_variables(st: &State, d: &ast::Decl) -> Option<ast::Decl> {
    if st.variables.is_empty() {
        return None;
    }
    let (binders, text) = match d {
        // A theorem takes the variables its statement mentions, not those
        // only its proof does (as in Lean, v2.1, leemath #32).
        ast::Decl::Def {
            kind: ast::DefKind::Theorem,
            binders,
            ty: Some(ty),
            ..
        } => (binders, format!("{binders:?}{ty:?}")),
        ast::Decl::Def {
            binders, ty, body, ..
        } => (binders, format!("{binders:?}{ty:?}{body:?}")),
        ast::Decl::Axiom { binders, ty, .. } => (binders, format!("{binders:?}{ty:?}")),
        // The variables are in scope in an inductive's constructors and a
        // structure's fields, as parameters (leemath #31).
        ast::Decl::Inductive {
            binders, ty, ctors, ..
        } => (binders, format!("{binders:?}{ty:?}{ctors:?}")),
        ast::Decl::Structure {
            binders,
            extends,
            ty,
            fields,
            ..
        } => (binders, format!("{binders:?}{extends:?}{ty:?}{fields:?}")),
        _ => return None,
    };
    let mentions = |text: &str, n: &str| {
        !n.is_empty()
            && (text.contains(&format!("Ident(\"{n}\"")) || text.contains(&format!("Ident(\"{n}.")))
    };
    let own: Vec<&str> = binders.iter().map(|b| b.name.as_str()).collect();
    let vars = &st.variables;
    let mut used = vec![false; vars.len()];
    for (i, v) in vars.iter().enumerate() {
        used[i] =
            !v.name.is_empty() && !own.contains(&v.name.as_str()) && decl_mentions(d, &v.name);
    }
    let _ = &text;
    // Close: a used variable's type names others; an instance binder comes
    // along when every variable it names is used (as in Lean, v2.1: before,
    // one was enough, and it pulled in the rest — leemath #24).
    loop {
        let mut changed = false;
        for i in 0..vars.len() {
            if used[i] {
                let ty = format!("{:?}", vars[i].ty);
                for j in 0..vars.len() {
                    if !used[j] && mentions(&ty, &vars[j].name) {
                        used[j] = true;
                        changed = true;
                    }
                }
            } else if vars[i].kind == ast::BinderKind::Instance {
                let ty = format!("{:?}", vars[i].ty);
                let named: Vec<usize> = (0..vars.len())
                    .filter(|&j| j != i && mentions(&ty, &vars[j].name))
                    .collect();
                if !named.is_empty() && named.iter().all(|&j| used[j]) {
                    used[i] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    let extra: Vec<ast::Binder> = vars
        .iter()
        .zip(&used)
        .filter(|(_, u)| **u)
        .map(|(v, _)| v.clone())
        .collect();
    if extra.is_empty() {
        return None;
    }
    let mut d = d.clone();
    match &mut d {
        ast::Decl::Def { binders, .. }
        | ast::Decl::Axiom { binders, .. }
        | ast::Decl::Inductive { binders, .. }
        | ast::Decl::Structure { binders, .. } => {
            let mut all = extra;
            all.append(binders);
            *binders = all;
        }
        _ => unreachable!(),
    }
    Some(d)
}

/// `elab_decl`, recording where the declarations it adds come from.
fn elab_decl_at(st: &mut State, d: &ast::Decl) -> EResult<()> {
    let g0 = st.env.groups().len();
    let r = elab_decl(st, d);
    let traced = std::mem::take(&mut *st.trace_out.borrow_mut());
    st.messages.extend(traced);
    let at = (st.file.clone(), d.pos());
    for g in &st.env.groups()[g0..] {
        for n in g {
            st.decl_pos
                .entry(n.to_string())
                .or_insert_with(|| at.clone());
        }
    }
    r
}

pub fn elab_decl(st: &mut State, d: &ast::Decl) -> EResult<()> {
    if let Some(d2) = with_variables(st, d) {
        let added = match (d, &d2) {
            (ast::Decl::Def { binders: a, .. }, ast::Decl::Def { binders: b, .. }) => {
                b.len() - a.len()
            }
            _ => 0,
        };
        let saved = std::mem::take(&mut st.variables);
        let saved_k = std::mem::replace(&mut st.var_prefix, added);
        let r = elab_decl(st, &d2);
        st.variables = saved;
        st.var_prefix = saved_k;
        return r;
    }
    match d {
        ast::Decl::Namespace(n, _) => {
            st.var_marks.push(st.variables.len());
            st.blocks
                .push((true, n.clone(), st.opens.len(), st.universes.len()));
            st.ns = st.full_name(n);
            Ok(())
        }
        ast::Decl::Section(n, _) => {
            st.var_marks.push(st.variables.len());
            st.blocks.push((
                false,
                n.clone().unwrap_or_default(),
                st.opens.len(),
                st.universes.len(),
            ));
            Ok(())
        }
        ast::Decl::End(n, pos) => {
            let Some((is_ns, bn, nopen, nuniv)) = st.blocks.pop() else {
                return err(*pos, "`end` without `namespace` or `section`");
            };
            let given = n.clone().unwrap_or_default();
            if given != bn {
                return err(*pos, format!("`end {given}` closes `{bn}`"));
            }
            st.opens.truncate(nopen);
            st.universes.truncate(nuniv);
            if let Some(k) = st.var_marks.pop() {
                st.variables.truncate(k);
            }
            if is_ns {
                let k = st.ns.len() - bn.len();
                st.ns.truncate(k.saturating_sub(1));
            }
            Ok(())
        }
        ast::Decl::Attribute(attrs, names, pos) => {
            for n in names {
                let Some(full) = st.resolve_global(n) else {
                    return err(*pos, format!("unknown constant `{n}`"));
                };
                for a in attrs {
                    match a.as_str() {
                        "instance" => register_instance(st, &full, *pos)?,
                        "simp" => st.simp_lemmas.push(full.to_string()),
                        _ => {
                            return err(
                                *pos,
                                format!(
                                "`attribute [{a}]`: only `instance` and `simp` can be added later"
                            ),
                            )
                        }
                    }
                }
            }
            Ok(())
        }
        ast::Decl::Export(ns, names, pos) => {
            let Some(full_ns) = st.resolve_namespace(ns) else {
                return err(*pos, format!("unknown namespace `{ns}`"));
            };
            for n in names {
                let full = format!("{full_ns}.{n}");
                if st.env.get(&full).is_none() {
                    return err(*pos, format!("unknown constant `{full}`"));
                }
                st.aliases.insert(n.clone(), full);
            }
            Ok(())
        }
        ast::Decl::Open(ns, _) => {
            for n in ns {
                st.opens.push(n.clone());
                if !st.ns.is_empty() {
                    st.opens.push(format!("{}.{n}", st.ns));
                }
            }
            Ok(())
        }
        ast::Decl::Universe(us, _) => {
            st.universes.extend(us.iter().cloned());
            Ok(())
        }
        ast::Decl::Variable(bs, _) => {
            st.variables.extend(bs.iter().cloned());
            Ok(())
        }
        ast::Decl::Import(m, pos) => import(st, m, *pos),
        ast::Decl::Macro(_) => Ok(()),
        ast::Decl::Infix {
            sym,
            prec,
            right,
            prefix,
            postfix,
            func,
            pos,
        } => {
            // The full name, so the operator works where `func`'s
            // namespace is not open.
            let Some(full) = st.resolve_global(func) else {
                return err(
                    *pos,
                    format!("unknown function `{func}` for the operator `{sym}`"),
                );
            };
            if *postfix {
                lee_syntax::notation::register_postfix(sym, *prec, full.as_ref());
            } else if *prefix {
                lee_syntax::notation::register_prefix(sym, *prec, full.as_ref());
            } else {
                lee_syntax::notation::register(sym, *prec, *right, full.as_ref());
            }
            Ok(())
        }
        ast::Decl::Command(c, e, pos) => command(st, c, e, *pos),
        ast::Decl::Axiom {
            name,
            lparams,
            binders,
            ty,
            pos,
            ..
        } => {
            let full = st.full_name(name);
            check_fresh(st, &full, *pos)?;
            let spec = DefSpec {
                full: full.clone(),
                short: name.clone(),
                kind: DefKind::Def,
                lparams,
                binders,
                ty: Some(ty),
                body: None,
                unfold: &[],
                termination: None,
                decreasing: None,
                pos: *pos,
            };
            let (lps, ty, _) = elab_defn(st, &spec, Mode::Header)?;
            add(
                st,
                &Command::Axiom {
                    name: full.into(),
                    lparams: lps,
                    ty,
                },
                *pos,
            )
        }
        ast::Decl::Def {
            kind,
            name,
            lparams,
            binders,
            ty,
            unfold,
            body,
            wheres,
            mods,
            pos,
        } => elab_def(
            st,
            *kind,
            name,
            lparams,
            binders,
            ty.as_ref(),
            unfold,
            body,
            wheres,
            mods,
            *pos,
        ),
        ast::Decl::Inductive { .. } => elab_inductives(st, std::slice::from_ref(d)),
        ast::Decl::Structure { .. } => elab_structure(st, d),
        ast::Decl::Mutual(ds, pos) => {
            if ds.iter().all(|d| matches!(d, ast::Decl::Inductive { .. })) {
                elab_inductives(st, ds)
            } else if ds.iter().all(|d| {
                matches!(
                    d,
                    ast::Decl::Def {
                        kind: DefKind::Partial | DefKind::Opaque,
                        ..
                    }
                )
            }) {
                two_pass(st, ds)
            } else if let Some(r) = mutual_inline(st, ds) {
                r
            } else {
                err(
                    *pos,
                    "a `mutual` block takes inductive types, `partial def`s, or `def`s whose \
                     members after the first are given by arms (`def g : T → R | … => …`)",
                )
            }
        }
    }
}

/// `mutual` with ordinary `def`s: when every member after the first is
/// given by arms (no parameters before the `|`), the first gets their arms
/// inline wherever it calls them, so its recursion is ordinary; then the
/// others follow, calling it (as for `where` helpers, leeda #3). `None` when
/// the block does not have that form.
fn mutual_inline(st: &mut State, ds: &[ast::Decl]) -> Option<EResult<()>> {
    let (first, rest) = ds.split_first()?;
    if rest.is_empty()
        || !matches!(
            first,
            ast::Decl::Def {
                kind: DefKind::Def,
                ..
            }
        )
    {
        return None;
    }
    let mut tbl = HashMap::new();
    for d in rest {
        match d {
            ast::Decl::Def {
                kind: DefKind::Def,
                name,
                lparams,
                binders,
                body: DefBody::Arms(arms),
                wheres,
                ..
            } if lparams.is_empty() && binders.is_empty() && wheres.is_empty() => {
                tbl.insert(name.clone(), arms.clone());
                tbl.insert(st.full_name(name), arms.clone());
            }
            _ => return None,
        }
    }
    *st.inline_arms.borrow_mut() = tbl;
    let r = elab_decl(st, first);
    st.inline_arms.borrow_mut().clear();
    Some(r.and_then(|()| rest.iter().try_for_each(|d| elab_decl(st, d))))
}

/// A module of a dependency: `LEE_PACKAGES` lists packages as
/// `NAME=SRC_DIR=MAIN_FILE`, separated by `;` (the `lee` command sets it
/// from `lee.toml`). `import NAME` is the main file, `import NAME.A.B` is
/// `SRC_DIR/A/B.lee`.
fn package_module(m: &str) -> Option<std::path::PathBuf> {
    let pkgs = std::env::var("LEE_PACKAGES").ok()?;
    let (head, rest) = match m.split_once('.') {
        Some((h, r)) => (h, Some(r)),
        None => (m, None),
    };
    for entry in pkgs.split(';') {
        let mut parts = entry.splitn(3, '=');
        let (Some(name), Some(src), Some(main)) = (parts.next(), parts.next(), parts.next()) else {
            continue;
        };
        if name != head {
            continue;
        }
        let p = match rest {
            None => std::path::PathBuf::from(main),
            Some(r) => std::path::Path::new(src).join(format!("{}.lee", r.replace('.', "/"))),
        };
        let there = match rest {
            None => p.is_file(),
            Some(r) => is_module(
                std::path::Path::new(src),
                &format!("{}.lee", r.replace('.', "/")),
            ),
        };
        return there.then_some(p);
    }
    None
}

/// Whether `root` holds the file `rel` (`A/B.lee`) under that very name. Where
/// case does not count (macOS, Windows) the file system also answers for
/// `a/b.lee`: a file `markdown.lee` that says `import Markdown` would import
/// itself, and a program would build there but not on Linux.
fn is_module(root: &std::path::Path, rel: &str) -> bool {
    if !root.join(rel).is_file() {
        return false;
    }
    let mut dir = root.to_path_buf();
    rel.split('/').all(|part| {
        let names: Vec<String> = std::fs::read_dir(if dir.as_os_str().is_empty() {
            std::path::Path::new(".")
        } else {
            &dir
        })
        .map(|es| {
            es.flatten()
                .map(|e| e.file_name().to_string_lossy().into_owned())
                .collect()
        })
        .unwrap_or_default();
        dir.push(part);
        // Only a name that differs in case is refused: a folder may not be
        // readable, or spell an accent in another way.
        names.iter().any(|n| n == part)
            || !names
                .iter()
                .any(|n| n.to_lowercase() == part.to_lowercase())
    })
}

/// Where `import A.B` looks for `A/B.lee`: the importing file's directory,
/// every `lib/` directory above it, then the directories in `LEE_PATH`.
fn search_roots(file: &str) -> Vec<std::path::PathBuf> {
    let mut roots = Vec::new();
    let path = std::path::Path::new(file);
    let dir = path.parent().map(|p| p.to_path_buf()).unwrap_or_default();
    roots.push(dir.clone());
    let abs = std::fs::canonicalize(&dir).unwrap_or(dir);
    for a in abs.ancestors() {
        let lib = a.join("lib");
        if lib.is_dir() {
            roots.push(lib);
        }
    }
    if let Ok(p) = std::env::var("LEE_PATH") {
        roots.extend(
            p.split(':')
                .filter(|s| !s.is_empty())
                .map(std::path::PathBuf::from),
        );
    }
    // Last, the folders above this file, so `import calculus.Cauchy` finds
    // `../calculus/Cauchy.lee` as Lean finds it from the package root.
    roots.extend(abs.ancestors().skip(1).map(|a| a.to_path_buf()));
    roots
}

/// The source text from `a` up to `b` (lines and columns from 1).
fn slice(src: &str, a: Pos, b: Pos) -> String {
    let mut out = String::new();
    for (i, line) in src.lines().enumerate() {
        let ln = i as u32 + 1;
        if ln < a.line || ln > b.line {
            continue;
        }
        let chars: Vec<char> = line.chars().collect();
        let from = if ln == a.line { a.col as usize - 1 } else { 0 };
        let to = if ln == b.line {
            (b.col as usize - 1).min(chars.len())
        } else {
            chars.len()
        };
        if ln == a.line && ln != b.line {
            // Keep the first line's column, so that a tactic block's
            // indentation still lines up.
            out.extend(std::iter::repeat_n(' ', from));
        }
        if from < to {
            out.extend(&chars[from..to]);
        }
        if ln != b.line {
            out.push('\n');
        }
    }
    out.trim_end().to_string()
}

/// `text` with every identifier `result` replaced by `by`.
fn subst_result(text: &str, by: &str) -> String {
    let ident = |c: char| c.is_alphanumeric() || c == '_' || c == '\'' || c == '?';
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < chars.len() {
        if ident(chars[i]) {
            let j = (i..chars.len())
                .find(|&j| !ident(chars[j]))
                .unwrap_or(chars.len());
            let w: String = chars[i..j].iter().collect();
            // `result.length` is `(f xs).length`; `p.result` is a field.
            let field = i > 0 && chars[i - 1] == '.';
            out.push_str(if w == "result" && !field { by } else { &w });
            i = j;
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out
}

/// `def f xs : T requires h : P ensures Q := body`: the theorem
/// `f.spec xs (h : P) : Q[result := f xs]`, proved by the `ensures_by`
/// tactics (with `f` unfoldable), or by default by unfolding `f` and trying
/// `rfl`, `decide`, `omega` and `simp` on each `ensures` clause.
fn contract(
    st: &mut State,
    f: &Name,
    binders: &[ast::Binder],
    mods: &ast::Modifiers,
    pos: Pos,
) -> EResult<()> {
    let spec = format!("{f}.spec");
    let short = f.rsplit('.').next().unwrap_or(f);
    if st.env.get(&spec).is_some() {
        return Ok(());
    }
    if mods.ensures.is_empty() {
        // Only preconditions: they are arguments, there is nothing to prove.
        return Ok(());
    }
    let src = st.src.clone();
    let sig = mods.sig.map(|(a, b)| slice(&src, a, b)).unwrap_or_default();
    let args: Vec<&str> = binders
        .iter()
        .filter(|b| matches!(b.kind, ast::BinderKind::Explicit))
        .map(|b| b.name.as_str())
        .collect();
    if args.contains(&"_") || args.contains(&"result") {
        return err(
            pos,
            "a definition with a contract names its explicit arguments, none of them `result`",
        );
    }
    let call = if args.is_empty() {
        format!("({f})")
    } else {
        format!("({f} {})", args.join(" "))
    };
    let mut hyps = String::new();
    for (i, c) in mods.requires.iter().enumerate() {
        let n = c.name.clone().unwrap_or_else(|| format!("pre{}", i + 1));
        hyps.push_str(&format!(" ({n} : {})", slice(&src, c.start, c.end)));
    }
    let goals: Vec<String> = mods
        .ensures
        .iter()
        .map(|c| format!("({})", subst_result(&slice(&src, c.start, c.end), &call)))
        .collect();
    let proof = match mods.ensures_by {
        Some((a, b)) => format!("by\n{}", slice(&src, a, b)),
        None => {
            let holes = vec!["?_"; goals.len()].join(", ");
            format!(
                "by\n  unfold {f}\n  refine ⟨{holes}⟩\n  all_goals first | rfl | decide | omega | simp"
            )
        }
    };
    let proof = if goals.len() == 1 && mods.ensures_by.is_none() {
        proof.replace("\n  refine ⟨?_⟩", "")
    } else {
        proof
    };
    let text = format!(
        "theorem {short}.spec {sig}{hyps} : {} unfolding {f} := {proof}\n",
        goals.join(" ∧ ")
    );
    // In the definition's namespace, with its `open`s and `variable`s.
    let r = lee_syntax::parse_file(&text)
        .map_err(|e| Diagnostic {
            file: st.file.clone(),
            pos: e.pos,
            msg: e.msg,
        })
        .and_then(|decls| {
            let saved_src = std::mem::replace(&mut st.src, text.clone());
            let saved_digest = std::mem::replace(&mut st.src_digest, crate::cache::digest(&text));
            let r = elab_decls(st, &decls);
            st.src = saved_src;
            st.src_digest = saved_digest;
            r
        });
    r.or_else(|d| {
        err(
            pos,
            format!(
                "the contract of `{f}` does not hold, or its proof failed: {}\n-- generated:\n{text}",
                d.msg
            ),
        )
    })
}

/// The number types a C function may take and return, as `uint64_t`.
const FFI_NUMS: [&str; 5] = ["UInt8", "UInt16", "UInt32", "UInt64", "Bool"];

/// How a value crosses to C.
#[derive(Clone, PartialEq)]
enum FfiTy {
    /// `UInt8`…`UInt64`, `Bool`: a `uint64_t`.
    Num(String),
    /// `String`: a NUL-terminated `const char *` (copied each way).
    Str,
    /// `Ptr`: an address, as a `uint64_t`.
    Ptr,
    /// `Unit`: a `void` result of an `IO` function.
    Unit,
    /// `Float`: a C `double` (in a floating-point register).
    Float,
    /// `Array UInt8`: as an argument a `const uint8_t *` and a `uint64_t`
    /// length; as a result a `malloc`ed buffer, its length written through
    /// a last `uint64_t *` argument (Lee copies it and frees it). leedb #1.
    Bytes,
    /// `FloatArray`: as an argument a `const double *` and a `uint64_t`
    /// length (in native code the array's own storage, not a copy); as a
    /// result a `malloc`ed buffer, its length written through a last
    /// `uint64_t *` argument (Lee copies it and frees it). leeai #2.
    Floats,
    /// `Array Nat` or `Array UInt64` (the element type): as `Bytes`, with
    /// `uint64_t` elements (a `Nat` element of 2^64 or more is a run-time
    /// error). leeai #2.
    Words(String),
    /// A function of numbers to a number (an argument only): C gets a
    /// handle, valid during the call, and calls it with `lee_callback`
    /// (leegui #4). The argument types, then the result type.
    Fn(Vec<FfiTy>, Box<FfiTy>),
    /// A structure of numbers (an argument only): C gets a pointer to a
    /// copy laid out as the C structure with the same fields in order
    /// (`const struct S *`, valid during the call). The structure and its
    /// fields with their types.
    Struct(String, Vec<(String, FfiTy)>),
}

impl FfiTy {
    fn of(n: &str) -> Option<FfiTy> {
        Some(match n {
            "String" => FfiTy::Str,
            "Ptr" => FfiTy::Ptr,
            "Unit" => FfiTy::Unit,
            "Float" => FfiTy::Float,
            _ if FFI_NUMS.contains(&n) => FfiTy::Num(n.to_string()),
            _ => return None,
        })
    }

    /// The code in the primitive's name `ffi:CODES:sym`: the C type, so
    /// the native backend declares the function exactly (`1`/`2`/`4`/`n`
    /// for `uint8_t`…`uint64_t`, `o` for `bool`, `r` for a pointer).
    fn code(&self) -> char {
        match self {
            FfiTy::Num(n) => match n.as_str() {
                "UInt8" => '1',
                "UInt16" => '2',
                "UInt32" => '4',
                "Bool" => 'o',
                _ => 'n',
            },
            FfiTy::Ptr => 'r',
            FfiTy::Str => 's',
            FfiTy::Unit => 'u',
            FfiTy::Bytes => 'b',
            FfiTy::Floats => 'd',
            FfiTy::Float => 'g',
            FfiTy::Words(_) => 'q',
            FfiTy::Fn(..) => 'f',
            FfiTy::Struct(..) => 'p',
        }
    }

    /// A pointer and a length as an argument; a third word as a result.
    fn has_len(&self) -> bool {
        matches!(self, FfiTy::Bytes | FfiTy::Floats | FfiTy::Words(_))
    }

    /// The C words the value takes as an argument.
    fn words(&self) -> usize {
        if self.has_len() {
            2
        } else {
            1
        }
    }

    fn lee(&self) -> String {
        match self {
            FfiTy::Num(n) => n.clone(),
            FfiTy::Str => "String".into(),
            FfiTy::Ptr => "Ptr".into(),
            FfiTy::Unit => "Unit".into(),
            FfiTy::Bytes => "(Array UInt8)".into(),
            FfiTy::Floats => "FloatArray".into(),
            FfiTy::Float => "Float".into(),
            FfiTy::Words(t) => format!("(Array {t})"),
            FfiTy::Fn(a, r) => format!(
                "({})",
                a.iter()
                    .map(|t| t.lee())
                    .chain(std::iter::once(r.lee()))
                    .collect::<Vec<_>>()
                    .join(" → ")
            ),
            FfiTy::Struct(n, _) => n.clone(),
        }
    }

    /// The type of the primitive's argument or result.
    fn raw(&self) -> String {
        match self {
            FfiTy::Num(_) | FfiTy::Ptr => "Nat".into(),
            FfiTy::Str => "String".into(),
            FfiTy::Unit => "Unit".into(),
            FfiTy::Bytes => "(Array Nat)".into(),
            FfiTy::Floats => "FloatArray".into(),
            FfiTy::Words(_) => "(Array Nat)".into(),
            FfiTy::Float => "Nat".into(),
            FfiTy::Fn(a, _) => format!(
                "({} → Nat)",
                a.iter().map(|_| "Nat").collect::<Vec<_>>().join(" → ")
            ),
            FfiTy::Struct(..) => "(Array Nat)".into(),
        }
    }

    /// `x : self` as the primitive's argument.
    fn to_c(&self, x: &str) -> String {
        match self {
            FfiTy::Num(t) if t == "Bool" => format!("(if {x} then 1 else 0)"),
            FfiTy::Num(_) => format!("({x}).toNat"),
            FfiTy::Ptr => format!("({x}).addr.toNat"),
            FfiTy::Str | FfiTy::Unit | FfiTy::Floats => format!("({x})"),
            FfiTy::Bytes => format!("(Array.map (fun (b : UInt8) => b.toNat) ({x}))"),
            FfiTy::Words(t) if t == "UInt64" => {
                format!("(Array.map (fun (b : UInt64) => b.toNat) ({x}))")
            }
            FfiTy::Words(_) => format!("({x})"),
            FfiTy::Float => format!("({x}).toBits"),
            FfiTy::Fn(a, r) => {
                let ys: Vec<String> = (0..a.len()).map(|i| format!("y{i}")).collect();
                let app = std::iter::once(format!("({x})"))
                    .chain(a.iter().zip(&ys).map(|(t, y)| format!("({})", t.of_c(y))))
                    .collect::<Vec<_>>()
                    .join(" ");
                format!(
                    "(fun {} => {})",
                    ys.iter()
                        .map(|y| format!("({y} : Nat)"))
                        .collect::<Vec<_>>()
                        .join(" "),
                    r.to_c(&app)
                )
            }
            // The bytes of the C structure, little-endian, with padding.
            FfiTy::Struct(_, fs) => {
                let mut bytes: Vec<String> = Vec::new();
                let mut align = 1;
                for (f, t) in fs {
                    let k = t.c_size();
                    align = align.max(k);
                    while !bytes.len().is_multiple_of(k) {
                        bytes.push("0".into());
                    }
                    let v = t.to_c(&format!("({x}).{f}"));
                    let mut d: u128 = 1;
                    for _ in 0..k {
                        bytes.push(if d == 1 {
                            format!("({v}) % 256")
                        } else {
                            format!("({v}) / {d} % 256")
                        });
                        d *= 256;
                    }
                }
                while !bytes.len().is_multiple_of(align) {
                    bytes.push("0".into());
                }
                format!("(#[{}] : Array Nat)", bytes.join(", "))
            }
        }
    }

    /// The size in bytes of a number field in a C structure.
    fn c_size(&self) -> usize {
        match self {
            FfiTy::Num(t) => match t.as_str() {
                "UInt16" => 2,
                "UInt32" => 4,
                "UInt64" => 8,
                _ => 1,
            },
            _ => 8,
        }
    }

    /// The primitive's result `x` as a `self`: numbers masked to the width.
    fn of_c(&self, x: &str) -> String {
        match self {
            FfiTy::Num(t) if t == "Bool" => format!("(({x}) % 256 != 0)"),
            FfiTy::Num(t) => format!("{t}.ofNat ({x})"),
            FfiTy::Ptr => format!("Ptr.mk (UInt64.ofNat ({x}))"),
            FfiTy::Str | FfiTy::Unit | FfiTy::Floats => format!("({x})"),
            FfiTy::Bytes => format!("(Array.map UInt8.ofNat ({x}))"),
            FfiTy::Words(t) if t == "UInt64" => format!("(Array.map UInt64.ofNat ({x}))"),
            FfiTy::Float => format!("(Float.mk ({x}))"),
            FfiTy::Words(_) | FfiTy::Fn(..) | FfiTy::Struct(..) => format!("({x})"),
        }
    }
}

/// The signature of a C function: argument types, result type, and
/// whether the result is an `IO` action (the call is then an effect, made
/// when the action runs).
struct FfiSig {
    args: Vec<FfiTy>,
    ret: FfiTy,
    io: bool,
}

impl FfiSig {
    /// `nns>n!`: argument codes, `>`, the result's code, `!` for `IO`.
    fn codes(&self) -> String {
        let mut c: String = self.args.iter().map(FfiTy::code).collect();
        c.push('>');
        c.push(self.ret.code());
        if self.io {
            c.push('!');
        }
        c
    }
}

/// The signature of `f`. `@[extern_c]` takes numbers, strings and `Ptr`s
/// and returns one, or an `IO` action of one or of `Unit`; `@[export_c]`
/// takes numbers and returns one or an `IO` action of one (run when C
/// calls the function); a `String` argument is a `const char *` the
/// function copies, a `String` result a `malloc`ed `char *` the caller frees.
fn ffi_sig(st: &State, f: &Name, attr: &str, pos: Pos) -> EResult<FfiSig> {
    let d = st.env.get(f).expect("declared");
    let full = attr == "extern_c";
    let bad = || {
        let what = if full {
            format!(
                "arguments of types {}, `String`, `Ptr`, `Array UInt8`, a function of numbers to a number or a structure of numbers, and a result of one of the first four or `IO` of one of these or of `Unit`",
                FFI_NUMS.join(", ")
            )
        } else {
            format!(
                "arguments and a result (or `IO` of one) of types {} or `String`",
                FFI_NUMS.join(", ")
            )
        };
        err(
            pos,
            format!("`@[{attr}]` needs {what}, and no universe parameters"),
        )
    };
    if !d.lparams.is_empty() {
        return bad();
    }
    let ty_of = |t: &Expr| -> Option<FfiTy> {
        let (h, xs) = t.unfold_apps();
        if full
            && h.const_name().is_some_and(|n| &**n == "Array")
            && xs.len() == 1
            && xs[0].const_name().is_some_and(|n| &**n == "UInt8")
        {
            return Some(FfiTy::Bytes);
        }
        if full
            && h.const_name().is_some_and(|n| &**n == "Array")
            && xs.len() == 1
            && xs[0]
                .const_name()
                .is_some_and(|n| &**n == "Nat" || &**n == "UInt64")
        {
            return Some(FfiTy::Words(xs[0].const_name().unwrap().to_string()));
        }
        if full && xs.is_empty() && h.const_name().is_some_and(|n| &**n == "FloatArray") {
            return Some(FfiTy::Floats);
        }
        // A non-dependent function of numbers to a number (leegui #4).
        if full {
            if let Kind::Pi(..) = t.kind() {
                let mut args = Vec::new();
                let mut u = t.clone();
                while let Kind::Pi(_, a, b) = u.kind() {
                    let an = a.const_name()?;
                    match FfiTy::of(an)? {
                        x @ FfiTy::Num(_) => args.push(x),
                        _ => return None,
                    }
                    if !b.is_closed() {
                        return None;
                    }
                    u = b.instantiate1(&Expr::prop());
                }
                let r = match FfiTy::of(u.const_name()?)? {
                    x @ FfiTy::Num(_) => x,
                    _ => return None,
                };
                if args.is_empty() || args.len() > 4 {
                    return None;
                }
                return Some(FfiTy::Fn(args, Box::new(r)));
            }
        }
        let n = t.const_name()?;
        // A structure of numbers (an argument): passed by pointer.
        if full && FfiTy::of(n).is_none() {
            let info = st.structs.get(n)?;
            if info.nparams != 0 || !info.parents.is_empty() || info.fields.is_empty() {
                return None;
            }
            let mut cty = st.env.get(&info.ctor)?.ty.clone();
            let mut fs = Vec::new();
            for f in &info.fields {
                let Kind::Pi(_, a, b) = cty.kind() else {
                    return None;
                };
                match FfiTy::of(a.const_name()?)? {
                    x @ FfiTy::Num(_) => fs.push((f.to_string(), x)),
                    _ => return None,
                }
                cty = b.instantiate1(&Expr::prop());
            }
            return Some(FfiTy::Struct(n.to_string(), fs));
        }
        let t = FfiTy::of(n)?;
        (full || matches!(t, FfiTy::Num(_) | FfiTy::Str)).then_some(t)
    };
    let mut ty = d.ty.clone();
    let mut args = Vec::new();
    while let Kind::Pi(_, t, b) = ty.kind() {
        match ty_of(t) {
            Some(a) if a != FfiTy::Unit => args.push(a),
            _ => return bad(),
        }
        ty = b.instantiate1(&Expr::prop());
    }
    let (h, xs) = ty.unfold_apps();
    let (ret, io) = match (h.const_name().map(|n| &**n), xs.as_slice()) {
        (Some("IO"), [t]) => (ty_of(t), true),
        _ => (ty_of(&ty), false),
    };
    let Some(ret) = ret else {
        return bad();
    };
    if matches!(ret, FfiTy::Fn(..) | FfiTy::Struct(..)) {
        return bad();
    }
    if ret == FfiTy::Unit && !io {
        return bad();
    }
    if ret == FfiTy::Unit && !full {
        return bad();
    }
    let min = if io && full { 0 } else { 1 };
    let words: usize = args.iter().map(FfiTy::words).sum::<usize>()
        + (ret == FfiTy::Bytes || ret == FfiTy::Floats) as usize;
    if args.len() < min || words > lee_vm_max_args() {
        return err(
            pos,
            format!("`@[{attr}]` needs {min} to {} arguments (an `Array UInt8`, `Array Nat`, `Array UInt64` or `FloatArray` counts as two, and as a result adds one)", lee_vm_max_args()),
        );
    }
    Ok(FfiSig { args, ret, io })
}

fn lee_vm_max_args() -> usize {
    8
}

/// Elaborates generated declarations at the root namespace.
fn elab_generated(st: &mut State, src: &str, pos: Pos) -> EResult<()> {
    let saved = (
        std::mem::take(&mut st.ns),
        std::mem::take(&mut st.opens),
        std::mem::take(&mut st.blocks),
        std::mem::take(&mut st.variables),
        std::mem::take(&mut st.var_marks),
    );
    let r = elab_source(st, src);
    (st.ns, st.opens, st.blocks, st.variables, st.var_marks) = saved;
    r.or_else(|d| err(pos, format!("in the generated FFI wrapper: {d}\n{src}")))
}

/// `@[extern_c "sym"] def f …`: proofs use `f`'s body, running it calls the
/// C function `sym` (which must agree with the body: see doc/trust.md).
fn ffi_extern(st: &mut State, f: &Name, sym: &str, pos: Pos) -> EResult<()> {
    let sym = sym.trim_matches('"');
    let raw = format!("{f}.ffiRaw");
    if st.env.get(&raw).is_some() {
        return Ok(());
    }
    let sig = ffi_sig(st, f, "extern_c", pos)?;
    let xs: Vec<String> = (0..sig.args.len()).map(|i| format!("a{i}")).collect();
    let raw_params: String = sig
        .args
        .iter()
        .zip(&xs)
        .map(|(t, x)| format!(" ({x} : {})", t.raw()))
        .collect();
    let params: String = sig
        .args
        .iter()
        .zip(&xs)
        .map(|(t, x)| format!(" ({x} : {})", t.lee()))
        .collect();
    let call: String = std::iter::once(raw.clone())
        .chain(sig.args.iter().zip(&xs).map(|(t, x)| t.to_c(x)))
        .collect::<Vec<_>>()
        .join(" ");
    let prim = format!("ffi:{}:{sym}", sig.codes());
    let src = if sig.io {
        format!(
            "@[extern \"{prim}\"] opaque {raw}{raw_params} : IO {}\n\
             def {f}.ffiImpl{params} : IO {} := IO.bind ({call}) (fun r => IO.pure ({}))\n",
            sig.ret.raw(),
            sig.ret.lee(),
            sig.ret.of_c("r")
        )
    } else {
        let default = match sig.ret {
            FfiTy::Str => "\"\"",
            FfiTy::Bytes => "#[]",
            FfiTy::Floats => "FloatArray.empty",
            FfiTy::Words(_) => "#[]",
            _ => "0",
        };
        format!(
            "@[extern \"{prim}\"] def {raw}{raw_params} : {} := {default}\n\
             def {f}.ffiImpl{params} : {} := {}\n",
            sig.ret.raw(),
            sig.ret.lee(),
            sig.ret.of_c(&format!("({call})"))
        )
    };
    elab_generated(st, &src, pos)?;
    if sig.ret == FfiTy::Ptr || sig.args.contains(&FfiTy::Ptr) {
        st.ptr_decls.insert(f.clone());
    }
    st.runtime.insert(
        f.clone(),
        RuntimeDef {
            lparams: vec![],
            value: Expr::cnst(format!("{f}.ffiImpl").as_str().into(), vec![]),
            recursive: false,
        },
    );
    Ok(())
}

/// `@[export_c "sym"] def f …`: the native build defines the C function
/// `uint64_t sym(uint64_t, …)`, which runs `f`.
fn ffi_export(st: &mut State, f: &Name, sym: &str, pos: Pos) -> EResult<()> {
    let sym = sym.trim_matches('"');
    let ex = format!("{f}.ffiExport");
    if st.env.get(&ex).is_some() {
        return Ok(());
    }
    let sig = ffi_sig(st, f, "export_c", pos)?;
    let xs: Vec<String> = (0..sig.args.len()).map(|i| format!("a{i}")).collect();
    // Numbers cross as `Nat` words, strings as `String` (the C wrapper
    // converts them).
    let params: String = sig
        .args
        .iter()
        .zip(&xs)
        .map(|(t, x)| {
            let ty = if *t == FfiTy::Str { "String" } else { "Nat" };
            format!("({x} : {ty})")
        })
        .collect::<Vec<_>>()
        .join(" ");
    let rty = if sig.ret == FfiTy::Str {
        "String"
    } else {
        "Nat"
    };
    let call = format!(
        "{f} {}",
        sig.args
            .iter()
            .zip(&xs)
            .map(|(t, x)| format!("({})", t.of_c(x)))
            .collect::<Vec<_>>()
            .join(" ")
    );
    // An `IO` action runs when C calls: it is applied to the unit world.
    let src = if sig.io {
        format!(
            "def {ex} {params} : {rty} unfolding IO := {}\n",
            sig.ret.to_c(&format!("(({call}) ())"))
        )
    } else {
        format!("def {ex} {params} : {rty} := {}\n", sig.ret.to_c(&call))
    };
    elab_generated(st, &src, pos)?;
    let codes: String =
        sig.args.iter().map(FfiTy::code).collect::<String>() + &sig.ret.code().to_string();
    st.exports
        .push((sym.to_string(), ex, sig.args.len(), codes));
    Ok(())
}

/// `import Lean.M`: Lean's module `M`, read from the Lean toolchain's
/// `.olean` files. Every `Lean.n` the file mentions is imported (with what
/// it needs) and checked by the kernel; a Lean declaration that is the same
/// as Lee's of that name is Lee's, the others are declared as `Lean.n`.
fn lean_import(st: &mut State, module: &str, pos: Pos) -> EResult<()> {
    use lee_lean::to_core::Importer;
    let mut im = match st.lean.take() {
        Some(im) => im,
        None => {
            let Some(lib) = lee_lean::lean_libdir() else {
                return err(
                    pos,
                    "`import Lean.…` needs a Lean toolchain (`lean --print-libdir` failed)",
                );
            };
            Box::new(Importer::with_env(lib, Default::default(), "Lean."))
        }
    };
    let r = im
        .load(module)
        .map_err(|e| format!("cannot load Lean module `{module}`: {e}"));
    st.lean = Some(im);
    r.or_else(|m| err(pos, m))?;
    lean_scan(st, pos)
}

/// Imports every `Lean.n` the current file mentions from the Lean modules
/// loaded so far.
fn lean_scan(st: &mut State, pos: Pos) -> EResult<()> {
    use lee_lean::to_core::Outcome;
    let Some(mut im) = st.lean.take() else {
        return Ok(());
    };
    std::mem::swap(&mut im.env, &mut st.env);
    let mut r = Ok(());
    {
        for tok in lean_refs(&st.src) {
            // The longest prefix that names a declaration: `Lean.f.symm`.
            let mut s = tok.as_str();
            while !s.is_empty() && !im.has(s) {
                s = match s.rfind('.') {
                    Some(i) => &s[..i],
                    None => "",
                };
            }
            if s.is_empty() {
                continue;
            }
            if let Outcome::Refused(why) = im.import(s) {
                // The first refusal on the way, which is the cause.
                let first = im
                    .outcomes
                    .iter()
                    .find(|(_, o)| matches!(o, Outcome::Refused(w) if !w.contains("which was refused")))
                    .map(|(n, o)| format!("; first refused: `{n}`: {o:?}"))
                    .unwrap_or_default();
                r = Err(format!("`Lean.{s}` cannot be imported: {why}{first}"));
                break;
            }
            // The same as Lee's: `Lean.n` is another name for Lee's `n`.
            if let Some(t) = im.lee_name_of(s) {
                let alias = format!("Lean.{s}");
                if im.env.get(&alias).is_none() {
                    st.aliases.insert(alias, t.to_string());
                }
            }
        }
    }
    std::mem::swap(&mut im.env, &mut st.env);
    st.lean = Some(im);
    r.or_else(|m| err(pos, m))
}

/// The names `Lean.…` in a source file, without the `Lean.`.
fn lean_refs(src: &str) -> Vec<String> {
    let ident = |c: char| c.is_alphanumeric() || "_.'!?".contains(c);
    let mut out = Vec::new();
    let mut prev: Option<char> = None;
    for (i, c) in src.char_indices() {
        if c == 'L' && src[i..].starts_with("Lean.") && !prev.is_some_and(ident) {
            let rest = &src[i + 5..];
            let end = rest.find(|c: char| !ident(c)).unwrap_or(rest.len());
            let tok = rest[..end].trim_end_matches('.');
            if !tok.is_empty() && !out.iter().any(|x: &String| x == tok) {
                out.push(tok.to_string());
            }
        }
        prev = Some(c);
    }
    out
}

fn import(st: &mut State, m: &str, pos: Pos) -> EResult<()> {
    if let Some(module) = m.strip_prefix("Lean.") {
        return lean_import(st, module, pos);
    }
    import_lee(st, m, pos)?;
    // A module may have loaded Lean modules: this file's `Lean.n` too.
    lean_scan(st, pos)
}

fn import_lee(st: &mut State, m: &str, pos: Pos) -> EResult<()> {
    let rel = format!("{}.lee", m.replace('.', "/"));
    let Some(path) = package_module(m).or_else(|| {
        search_roots(&st.file)
            .into_iter()
            .find(|r| is_module(r, &rel))
            .map(|r| r.join(&rel))
    }) else {
        return err(pos, format!("cannot find module `{m}` (looked for `{rel}` beside this file, in `lib/`, in LEE_PATH and in the folders above this file)"));
    };
    let key = std::fs::canonicalize(&path)
        .unwrap_or(path.clone())
        .to_string_lossy()
        .to_string();
    if st.imported.contains(&key) {
        return Ok(());
    }
    if st.importing.contains(&key) {
        return err(pos, format!("import cycle through `{m}`"));
    }
    let src = std::fs::read_to_string(&path).map_err(|e| ElabError {
        pos,
        msg: format!("cannot read `{}`: {e}", path.display()),
        auto: None,
    })?;
    // Each file starts at the root namespace with nothing opened.
    let saved = (
        std::mem::replace(&mut st.file, path.to_string_lossy().to_string()),
        std::mem::take(&mut st.ns),
        std::mem::take(&mut st.opens),
        std::mem::take(&mut st.blocks),
    );
    st.loaded_digest = crate::cache::digest(&format!("{}\0{}", st.loaded_digest, src));
    st.importing.push(key.clone());
    let r = elab_source(st, &src);
    st.importing.pop();
    (st.file, st.ns, st.opens, st.blocks) = saved;
    match r {
        Ok(()) => {
            st.imported.push(key);
            Ok(())
        }
        Err(d) => err(pos, format!("in module `{m}`: {d}")),
    }
}

/// Adds every kernel declaration of the group, then elaborates every runtime
/// body, so the bodies may call each other.
fn two_pass(st: &mut State, ds: &[ast::Decl]) -> EResult<()> {
    let saved = st.phase;
    for phase in [1, 2] {
        st.phase = phase;
        for d in ds {
            if let Err(e) = elab_decl(st, d) {
                st.phase = saved;
                return Err(e);
            }
        }
    }
    st.phase = saved;
    Ok(())
}

fn command(st: &mut State, c: &str, e: &ast::Expr, pos: Pos) -> EResult<()> {
    match c {
        "init_quot" => add(st, &Command::Quot, pos),
        "aux" => {
            let ast::ExprKind::Ident(n, _) = &e.kind else {
                return err(pos, "`#aux T`");
            };
            let Some(n) = st.resolve_global(n) else {
                return err(pos, format!("unknown `{n}`"));
            };
            gen_aux(st, &n, pos)
        }
        // `#print axioms f`: the axioms `f` rests on, as Lean prints them.
        "print" => {
            let ast::ExprKind::App(h, args) = &e.kind else {
                return err(pos, "`#print axioms NAME`");
            };
            let (ast::ExprKind::Ident(kw, _), [ast::Arg::Pos(x)]) = (&h.kind, args.as_slice())
            else {
                return err(pos, "`#print axioms NAME`");
            };
            let ast::ExprKind::Ident(n, _) = &x.kind else {
                return err(pos, "`#print axioms NAME`");
            };
            if kw != "axioms" {
                return err(pos, "`#print axioms NAME`");
            }
            let Some(full) = st.resolve_global(n) else {
                return err(pos, format!("unknown `{n}`"));
            };
            let mut ax: Vec<String> = st
                .env
                .axioms_of(&full)
                .iter()
                .map(|a| a.to_string())
                .collect();
            ax.sort();
            st.messages.push(if ax.is_empty() {
                format!("'{full}' does not depend on any axioms")
            } else {
                format!("'{full}' depends on axioms: [{}]", ax.join(", "))
            });
            Ok(())
        }
        "check" => {
            let msg = {
                let mut el = Elab::new(st, vec![], pos);
                el.auto_univ = false;
                let (t, ty) = el.elab(e, None)?;
                el.synthesize(true)?;
                format!("{} : {}", el.show(&t), el.show(&ty))
            };
            st.messages.push(msg);
            Ok(())
        }
        "eval" => {
            let mut raw = false;
            let cmd = {
                let mut el = Elab::new(st, vec![], pos);
                el.auto_univ = false;
                let (mut t, mut ty) = el.elab(e, None)?;
                el.synthesize(false)?;
                // A proposition is evaluated by deciding it.
                if matches!(el.whnf(&ty, pos)?.kind(), Kind::Sort(l) if l.is_zero()) {
                    let b = Expr::cnst("Bool".into(), vec![]);
                    t = el.check(e, &b)?;
                    ty = b;
                }
                el.synthesize(true)?;
                let t = el.m.instantiate(&t);
                let ty = el.m.instantiate(&ty);
                check_solved(&mut el, &t, pos)?;
                zero_levels(&mut el, &t);
                zero_levels(&mut el, &ty);
                let mut t = crate::meta::clean(&el.m.instantiate(&t));
                let mut ty = crate::meta::clean(&el.m.instantiate(&ty));
                // As in Lean, a value is shown with its `Repr` instance when
                // it has one (`Nat`, `String`, `Bool` and actions print the
                // same without it).
                let head = el
                    .whnf(&ty, pos)?
                    .head()
                    .const_name()
                    .map(|n| n.to_string());
                let plain = matches!(
                    head.as_deref(),
                    Some("Nat" | "String" | "Bool" | "IO" | "PUnit" | "Unit")
                );
                if !plain {
                    let sort = el.infer(&ty, pos)?;
                    let sort = el.whnf(&sort, pos)?;
                    if let Kind::Sort(lee_core::level::Level::Succ(u)) = sort.kind() {
                        let u = (**u).clone();
                        let goal =
                            Expr::app(Expr::cnst("Repr".into(), vec![u.clone()]), ty.clone());
                        let ctx = el.m.live.clone();
                        if let Some(inst) = el.synth(&goal, &ctx, 0, pos)? {
                            let inst = el.m.instantiate(&inst);
                            t = Expr::apps(
                                Expr::cnst("repr".into(), vec![u]),
                                vec![ty.clone(), inst, t],
                            );
                            ty = Expr::cnst("String".into(), vec![]);
                            raw = true;
                        }
                    }
                }
                crate::EvalCmd {
                    value: t,
                    ty,
                    pos,
                    raw,
                }
            };
            st.evals.push(cmd);
            Ok(())
        }
        _ => err(pos, format!("unknown command `#{c}`")),
    }
}

fn gen_aux(st: &mut State, n: &Name, pos: Pos) -> EResult<()> {
    let cmds = crate::auxgen::cases_on(&st.env, n).map_err(|m| ElabError {
        pos,
        msg: m,
        auto: None,
    })?;
    for c in &cmds {
        add(st, c, pos)?;
    }
    let cmds = crate::auxgen::brec_on(&st.env, n).map_err(|m| ElabError {
        pos,
        msg: m,
        auto: None,
    })?;
    for c in &cmds {
        add(st, c, pos)?;
    }
    Ok(())
}

// ---- definitions ----------------------------------------------------------------

pub struct DefSpec<'s> {
    pub full: String,
    pub short: String,
    pub kind: DefKind,
    pub lparams: &'s [String],
    pub binders: &'s [ast::Binder],
    pub ty: Option<&'s ast::Expr>,
    pub body: Option<&'s DefBody>,
    pub unfold: &'s [String],
    pub termination: Option<&'s (Vec<String>, ast::Expr)>,
    pub decreasing: Option<&'s Vec<ast::Tactic>>,
    pub pos: Pos,
}

#[derive(Clone, Debug, PartialEq)]
enum Mode {
    /// The type only.
    Header,
    Plain,
    Runtime,
    /// Structural recursion on argument `p`, with the arguments `vary`
    /// before it moved into the motive.
    Struct(usize, Vec<usize>),
    /// Well-founded recursion on the `termination_by` measure.
    Wf,
    Partial,
}

fn mentions(body: &DefBody, names: &[&str]) -> bool {
    let s = format!("{body:?}");
    names.iter().any(|n| {
        s.contains(&format!("Ident(\"{n}\", "))
            || s.contains(&format!("Explicit(\"{n}\", "))
            || s.contains(&format!(".{n}\""))
            || s.contains(&format!(", \"{n}\")"))
    })
}

#[allow(clippy::too_many_arguments)]
fn elab_def(
    st: &mut State,
    kind: DefKind,
    name: &str,
    lparams: &[String],
    binders: &[ast::Binder],
    ty: Option<&ast::Expr>,
    unfold: &[String],
    body: &DefBody,
    wheres: &[ast::Decl],
    mods: &ast::Modifiers,
    pos: Pos,
) -> EResult<()> {
    let name = if kind == DefKind::Instance && name.is_empty() {
        instance_name(st, binders, ty, pos)?
    } else if kind == DefKind::Example {
        "_example".to_string()
    } else {
        name.to_string()
    };
    let full = st.full_name(&name);
    if mods.protected {
        st.protected.insert(full.clone());
    }
    if let (DefKind::Def | DefKind::Abbrev, DefBody::Arms(arms)) = (kind, body) {
        st.def_arms
            .insert(full.as_str().into(), (binders.to_vec(), arms.clone()));
        if st.var_prefix > 0 {
            let vs = binders
                .iter()
                .take(st.var_prefix)
                .map(|b| b.name.clone())
                .collect();
            st.def_vars.insert(full.as_str().into(), vs);
        }
    }
    // `requires h : P` is a last argument `(h : P)` that each call proves.
    let with_pre;
    let binders = if mods.requires.is_empty() {
        binders
    } else {
        let mut bs = binders.to_vec();
        let mut names = Vec::new();
        for (i, c) in mods.requires.iter().enumerate() {
            let n = c.name.clone().unwrap_or_else(|| format!("pre{}", i + 1));
            bs.push(ast::Binder {
                name: n.clone(),
                ty: Some(c.expr.clone()),
                kind: ast::BinderKind::Explicit,
                mult: ast::Mult::Many,
                pos: c.start,
            });
            names.push(n);
        }
        st.auto_params.insert(full.as_str().into(), names);
        with_pre = bs;
        &with_pre[..]
    };
    if kind == DefKind::Partial && !wheres.is_empty() && st.phase == 0 {
        // The helpers and the definition may call each other.
        let d = ast::Decl::Def {
            kind,
            name: name.clone(),
            lparams: lparams.to_vec(),
            binders: binders.to_vec(),
            ty: ty.cloned(),
            unfold: unfold.to_vec(),
            body: body.clone(),
            wheres: wheres.to_vec(),
            mods: mods.clone(),
            pos,
        };
        return two_pass(st, std::slice::from_ref(&d));
    }
    if kind != DefKind::Example && st.phase != 2 {
        check_fresh(st, &full, pos)?;
    }
    // `where` clauses are `f.g`, visible inside `f`'s namespace.
    let saved_ns = st.ns.clone();
    let mut deferred: Vec<&ast::Decl> = Vec::new();
    if !wheres.is_empty() {
        st.ns = full.clone();
        for w in wheres {
            let mut r = elab_decl(st, w);
            // A helper given by arms that calls the definition back: the
            // definition gets its arms inline, and the helper comes after
            // it (leeda #3).
            if let (
                Err(e),
                ast::Decl::Def {
                    kind: DefKind::Def,
                    name: wn,
                    lparams: wl,
                    binders: wb,
                    body: DefBody::Arms(arms),
                    wheres: ww,
                    ..
                },
            ) = (&r, w)
            {
                if e.msg.starts_with(&format!("unknown identifier `{name}`"))
                    && wl.is_empty()
                    && wb.is_empty()
                    && ww.is_empty()
                    && matches!(kind, DefKind::Def | DefKind::Abbrev)
                {
                    let mut tbl = st.inline_arms.borrow_mut();
                    tbl.insert(wn.clone(), arms.clone());
                    tbl.insert(format!("{name}.{wn}"), arms.clone());
                    tbl.insert(format!("{full}.{wn}"), arms.clone());
                    drop(tbl);
                    deferred.push(w);
                    continue;
                }
            }
            if let Err(e) = &mut r {
                st.ns = saved_ns.clone();
                // A helper calling the definition back: only `partial def`
                // elaborates them together (mutual structural recursion is
                // not there yet).
                if e.msg.starts_with(&format!("unknown identifier `{name}`")) {
                    e.msg = format!(
                        "unknown identifier `{name}`\nhelp: a `where` helper that calls `{name}` back needs `partial def {name}`"
                    );
                }
            }
            r?;
        }
        st.ns = full.clone();
    }
    if wheres.is_empty() {
        if let Some(i) = full.rfind('.') {
            st.ns = full[..i].to_string();
        }
    }
    let mut r = elab_def_main(
        st, kind, &full, &name, lparams, binders, ty, unfold, body, mods, pos,
    );
    if !deferred.is_empty() {
        st.inline_arms.borrow_mut().clear();
        if r.is_ok() {
            st.ns = full.clone();
            for w in deferred {
                r = elab_decl(st, w);
                if r.is_err() {
                    break;
                }
            }
        }
    }
    st.ns = saved_ns;
    r
}

#[allow(clippy::too_many_arguments)]
fn elab_def_main(
    st: &mut State,
    kind: DefKind,
    full: &str,
    name: &str,
    lparams: &[String],
    binders: &[ast::Binder],
    ty: Option<&ast::Expr>,
    unfold: &[String],
    body: &DefBody,
    mods: &ast::Modifiers,
    pos: Pos,
) -> EResult<()> {
    for u in unfold {
        if let Some(n) = st.resolve_global(u) {
            if let Some(lee_core::env::DeclKind::Def {
                transparency: Transparency::Sealed,
                ..
            }) = st.env.get(&n).map(|d| &d.kind)
            {
                return err(pos, crate::tactic::sealed_msg(&n));
            }
        }
    }
    st.tac_unfold.borrow_mut().clear();
    st.tac_axioms.borrow_mut().clear();
    *st.cur_decl.borrow_mut() = full.to_string();
    let spec = DefSpec {
        full: full.to_string(),
        short: name.to_string(),
        kind,
        lparams,
        binders,
        ty,
        body: Some(body),
        unfold,
        termination: mods.termination.as_ref(),
        decreasing: mods.decreasing.as_ref(),
        pos,
    };
    let short_last = name.rsplit('.').next().unwrap_or(name).to_string();
    if st.phase == 2 {
        if kind != DefKind::Partial {
            return Ok(());
        }
        let rt = elab_defn(st, &spec, Mode::Runtime)?.2;
        let fname: Name = full.into();
        let lps = st
            .env
            .get(full)
            .map(|d| d.lparams.clone())
            .unwrap_or_default();
        let ls: Vec<Level> = lps.iter().map(|p| Level::Param(p.clone())).collect();
        let rt = fix_self_levels(&rt, &fname, &ls);
        st.runtime.insert(
            fname,
            RuntimeDef {
                lparams: lps,
                value: rt,
                recursive: true,
            },
        );
        return Ok(());
    }
    // Inlined `where` helpers call the definition back.
    let recursive =
        mentions(body, &[name, full, &short_last]) || !st.inline_arms.borrow().is_empty();
    let mut wf = false;
    // The proof cache, for theorems (recursive ones too: the result is one
    // kernel term), while goals are not recorded (the language server shows
    // them), and not when the proof prints its goals with `trace_state`
    // (output a cached proof would lose).
    let cache_key = (kind == DefKind::Theorem
        && ty.is_some()
        && !st.cache_off.get()
        && st.goal_log.borrow().is_none()
        && !st.decl_text.is_empty()
        && !st.decl_text.contains("trace_state")
        && crate::cache::dir().is_some())
    .then(|| crate::cache::key(full, &st.decl_text));
    let msgs_before = st.messages.len();
    let mut from_cache = false;
    // `opaque f : T := v` (as in Lean): `v` shows `T` is inhabited and is
    // the value at run time unless `f` is `@[extern]`; it never unfolds.
    let opaque_body = kind == DefKind::Opaque
        && !matches!(
            body,
            DefBody::Expr(ast::Expr {
                kind: ast::ExprKind::Hole,
                ..
            })
        );
    // Everything a declaration's elaboration sees: the files imported so
    // far, its module's text and its own. An entry under a key with it was
    // checked by this kernel in the same context, and is trusted
    // (doc/trust.md, rule 4). `LEE_RECHECK=1` reads none of these: then only
    // proofs are taken from the cache, under statements elaborated afresh.
    let ctx = format!(
        "{}\0{}\0{}\0{}",
        st.phase, st.loaded_digest, st.src_digest, st.decl_text
    );
    let thm_ctx_key = cache_key
        .as_ref()
        .map(|_| crate::cache::key(full, &format!("thm\0{ctx}")));
    let recheck = std::env::var_os("LEE_RECHECK").is_some();
    let mut trusted = false;
    let cached = if kind == DefKind::Theorem {
        let in_ctx = thm_ctx_key
            .as_deref()
            .and_then(|k| match crate::cache::load(k, full)? {
                Command::Theorem {
                    lparams,
                    ty,
                    value,
                    unfold,
                    ..
                } => Some((lparams, ty, value, unfold)),
                _ => None,
            });
        if in_ctx.is_some() && !recheck {
            trusted = true;
            in_ctx
        } else {
            cache_key
                .as_deref()
                .and_then(|k| cached_proof(st, &spec, k, full))
        }
    } else {
        None
    };
    // The definition cache: a plain, structurally recursive, `partial` or
    // `opaque` definition's elaborated value (and runtime body), keyed by everything its
    // elaboration sees: the files imported so far, its module's text and
    // its own (`ctx`); trusted like a theorem's entry in context.
    let def_key = (matches!(
        kind,
        DefKind::Def | DefKind::Abbrev | DefKind::Instance | DefKind::Partial | DefKind::Opaque
    ) && spec.termination.is_none()
        && !st.cache_off.get()
        && st.goal_log.borrow().is_none()
        && !st.decl_text.is_empty()
        && crate::cache::dir().is_some())
    .then(|| crate::cache::key(full, &format!("def\0{ctx}")));
    let cached_def = def_key
        .as_deref()
        .filter(|_| !recheck)
        .and_then(|k| crate::cache::load_def(k, full));
    let (lps, kty, kval, runtime) = if let Some((lps, t, v, unfold)) = cached {
        from_cache = true;
        st.tac_unfold.borrow_mut().extend(unfold);
        (lps, t, v, None)
    } else if let Some((lps, t, v, rt, unfold)) = cached_def {
        from_cache = true;
        trusted = true;
        st.tac_unfold.borrow_mut().extend(unfold);
        (lps, t, v, rt)
    } else if opaque_body {
        let (lps, t, v) = elab_defn(st, &spec, Mode::Plain)?;
        (lps, t, v, None)
    } else if kind == DefKind::Partial || kind == DefKind::Opaque {
        let (lps, t, v) = elab_defn(st, &spec, Mode::Partial)?;
        let rt = if kind == DefKind::Partial && st.phase == 0 {
            Some(elab_defn(st, &spec, Mode::Runtime)?.2)
        } else {
            None
        };
        (lps, t, v, rt)
    } else if !recursive {
        let (lps, t, v) = elab_defn(st, &spec, Mode::Plain)?;
        (lps, t, v, None)
    } else if spec.termination.is_some() {
        let (lps, t, v) = elab_defn(st, &spec, Mode::Wf)?;
        // A theorem never runs: no runtime body.
        let rt = if kind == DefKind::Theorem {
            None
        } else {
            Some(elab_defn(st, &spec, Mode::Runtime)?.2)
        };
        wf = true;
        (lps, t, v, rt)
    } else {
        // Structural recursion: try each explicit argument, left to right,
        // then the implicit ones (an index such as a vector's length is a
        // poor choice: it would be computed at run time).
        let n = 64;
        let implicit: Vec<usize> = spec
            .binders
            .iter()
            .enumerate()
            .filter(|(_, b)| b.kind != ast::BinderKind::Explicit)
            .map(|(i, _)| i)
            .collect();
        let mut order: Vec<usize> = (0..n).filter(|p| !implicit.contains(p)).collect();
        order.extend(implicit.iter().copied());
        let mut first_err = None;
        let mut first_rank = 0;
        let mut found = None;
        let mut exhausted = false;
        for p in order {
            if exhausted && !implicit.contains(&p) {
                continue;
            }
            let mut vary: Vec<usize> = Vec::new();
            let r = loop {
                st.vary_hint.set(None);
                st.rec_used.set(false);
                let r = elab_defn(st, &spec, Mode::Struct(p, vary.clone()));
                if std::env::var("LEE_DEBUG").is_ok() {
                    eprintln!(
                        "struct attempt {p} {vary:?}: {:?}",
                        r.as_ref().err().map(|e| &e.msg)
                    );
                }
                match (r.is_err(), st.vary_hint.take()) {
                    (true, Some(i)) if !vary.contains(&i) && i < p => {
                        vary.push(i);
                        vary.sort();
                    }
                    _ => break r,
                }
            };
            match r {
                Err(e) if e.msg == NO_MORE_ARGS => {
                    if implicit.contains(&p) {
                        break;
                    }
                    exhausted = true;
                    continue;
                }
                Ok(r) => {
                    // The name only looked recursive (`(xs.get? i).getD d`
                    // in `List.getD`): a plain definition reduces.
                    if !st.rec_used.get() {
                        found = Some(elab_defn(st, &spec, Mode::Plain)?);
                    } else {
                        found = Some(r);
                    }
                    break;
                }
                Err(e) => {
                    // Prefer the error of an argument recursion could use.
                    // and among those, an error in the body over a call
                    // that does not decrease this argument.
                    let rank = if e.msg.contains("is not of an inductive type")
                        || e.msg.contains("is not an earlier argument")
                        || e.msg.contains("is not available")
                    {
                        0
                    } else if e.msg.contains("is not a structural subterm") {
                        1
                    } else {
                        2
                    };
                    if first_err.is_none() || rank > first_rank {
                        first_rank = rank;
                        first_err = Some(e);
                    }
                }
            }
        }
        if found.is_none() {
            if let Ok(r) = elab_defn(st, &spec, Mode::Plain) {
                found = Some(r);
            }
        }
        match found {
            Some((lps, t, v)) => {
                // A theorem never runs: no runtime body.
                let rt = if kind == DefKind::Theorem {
                    None
                } else {
                    Some(elab_defn(st, &spec, Mode::Runtime)?.2)
                };
                (lps, t, v, rt)
            }
            None => {
                let e = first_err.unwrap_or(ElabError {
                    pos,
                    msg: "no argument to recurse on".into(),
                    auto: None,
                });
                return Err(ElabError {
                    pos: e.pos,
                    msg: format!("{}\n(`{full}` is recursive: Lee tried structural recursion on each argument; give a measure with `termination_by`, or use `partial def`)", e.msg),
                    auto: None,
                });
            }
        }
    };
    // What the definition cache stores (taken before the steps below).
    let def_entry = (def_key.is_some() && !from_cache).then(|| {
        (
            lps.clone(),
            kty.clone(),
            kval.clone(),
            runtime.clone(),
            st.tac_unfold.borrow().clone(),
        )
    });
    let fname: Name = full.into();
    let mut unfold_n: Vec<Name> = unfold
        .iter()
        .map(|u| st.resolve_global(u).unwrap_or_else(|| u.as_str().into()))
        .collect();
    // Definitions a tactic unfolded (`unfold f`, `simp [f]`, `rw [f]`).
    // Its value may hold proofs that unfold others: those too.
    let mut todo: Vec<Name> = st.tac_unfold.borrow_mut().drain(..).collect();
    // So do the definitions it lists itself.
    for n in &unfold_n {
        if let Some(lee_core::env::DeclKind::Def { unfold, .. }) = st.env.get(n).map(|d| &d.kind) {
            todo.extend(unfold.iter().cloned());
        }
    }
    while let Some(n) = todo.pop() {
        if unfold_n.contains(&n) {
            continue;
        }
        if let Some(d) = st.env.get(&n) {
            if let lee_core::env::DeclKind::Def { unfold, .. } = &d.kind {
                todo.extend(unfold.iter().cloned());
            }
        }
        unfold_n.push(n);
    }
    // Axioms a tactic relies on (`smt`), declared first.
    let axioms: Vec<Command> = st.tac_axioms.borrow_mut().drain(..).collect();
    for a in &axioms {
        add(st, a, pos)?;
    }
    let reducible =
        kind != DefKind::Theorem && mods.attrs.iter().any(|a| a == "reducible" || a == "simp");
    if kind == DefKind::Theorem && mods.attrs.iter().any(|a| a == "simp") {
        st.simp_lemmas.push(full.to_string());
    }
    // Implicit arguments never used at run time get multiplicity 0, so
    // callers may pass erased values to them.
    let (kty, kval) = if kind == DefKind::Theorem {
        (kty, kval)
    } else {
        let mut tc = lee_core::tc::TypeChecker::new(&st.env, lps.clone(), vec![]);
        lee_core::usage::erase_unused_implicits(&mut tc, &kty, &kval)
    };
    // An instance (or other abbrev) may not list `unfolding`: its proofs
    // that need it (`zero_ne_one := by decide`) become theorems of their
    // own, `NAME.proof_k`, which list it instead.
    let abbrev = !matches!(kind, DefKind::Theorem | DefKind::Partial | DefKind::Opaque)
        && (matches!(kind, DefKind::Abbrev | DefKind::Instance) || reducible);
    let (kval, unfold_n) = if abbrev && !unfold_n.is_empty() {
        let (v, cmds) = lift_proofs(st, full, &lps, &kval, &unfold_n);
        for c in &cmds {
            add(st, c, pos)?;
        }
        (v, Vec::new())
    } else {
        (kval, unfold_n)
    };
    let cmd = match kind {
        DefKind::Theorem => Command::Theorem {
            name: fname.clone(),
            lparams: lps.clone(),
            ty: kty,
            value: kval.clone(),
            unfold: unfold_n,
        },
        _ => Command::Def {
            name: fname.clone(),
            lparams: lps.clone(),
            ty: kty,
            value: kval.clone(),
            transparency: if matches!(kind, DefKind::Partial | DefKind::Opaque) {
                Transparency::Sealed
            } else if matches!(kind, DefKind::Abbrev | DefKind::Instance) || reducible {
                Transparency::Abbrev
            } else {
                Transparency::Opaque
            },
            unfold: unfold_n,
        },
    };
    if kind == DefKind::Example {
        return lee_core::check::check_command(&st.env, &cmd)
            .map(|_| ())
            .map_err(|e| ElabError {
                pos,
                msg: format!("the kernel rejected the example: {}", e.msg),
                auto: None,
            });
    }
    unsafe_check(st, &fname, kind, mods, &kval, runtime.as_ref(), pos)?;
    let added = if trusted {
        lee_core::check::add_trusted(&mut st.env, &cmd)
            .map(|_| ())
            .map_err(|e| ElabError {
                pos,
                msg: format!("the kernel rejected `{}`: {}", cmd.name(), e.msg),
                auto: None,
            })
    } else {
        add(st, &cmd, pos)
    };
    if let Err(e) = added {
        if !from_cache {
            return Err(e);
        }
        // The kernel refused the cached proof: elaborate it.
        if std::env::var("LEE_DEBUG").is_ok() {
            eprintln!(
                "cache: kernel refused the cached proof of {full}: {}",
                e.msg
            );
        }
        if st.simp_lemmas.last().map(|s| s.as_str()) == Some(full) {
            st.simp_lemmas.pop();
        }
        st.cache_off.set(true);
        let r = elab_def_main(
            st, kind, full, name, lparams, binders, ty, unfold, body, mods, pos,
        );
        st.cache_off.set(false);
        return r;
    }
    if let (Some(k), Some((lps, t, v, rt, unfold))) = (&def_key, &def_entry) {
        if axioms.is_empty() && st.messages.len() == msgs_before {
            crate::cache::store_def(k, full, lps, t, v, rt.as_ref(), unfold);
        }
    }
    if from_cache {
        crate::cache::HITS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        // Checked by the kernel just now: in this context it is trusted.
        if !trusted && axioms.is_empty() && st.messages.len() == msgs_before {
            if let (Some(k2), Some(d)) = (&thm_ctx_key, st.env.get(full)) {
                crate::cache::store_theorem(k2, d);
            }
        }
    } else if let Some(k) = &cache_key {
        // Only proofs that said nothing (no warning to repeat) and took no
        // axiom from a tactic.
        if axioms.is_empty() && st.messages.len() == msgs_before {
            if let Some(d) = st.env.get(full) {
                crate::cache::store_theorem(k, d);
                if let Some(k2) = &thm_ctx_key {
                    crate::cache::store_theorem(k2, d);
                }
            }
        }
    }
    if let Some(rt) = runtime {
        // Recursive calls name the definition with its final universe list.
        let ls: Vec<Level> = lps.iter().map(|p| Level::Param(p.clone())).collect();
        let rt = fix_self_levels(&rt, &fname, &ls);
        if wf {
            wf_eq_def(st, &fname, &lps, &kval, &rt);
        }
        st.runtime.insert(
            fname.clone(),
            RuntimeDef {
                lparams: lps,
                value: rt,
                recursive: true,
            },
        );
    } else if kind != DefKind::Theorem {
        st.runtime.insert(
            fname.clone(),
            RuntimeDef {
                lparams: lps,
                value: kval,
                recursive: false,
            },
        );
    }
    for a in &mods.attrs {
        if a == "macro_inline" {
            st.macro_inline.insert(fname.clone());
        }
        if let Some(prim) = a.strip_prefix("extern ") {
            st.externs.insert(fname.clone(), prim.trim().to_string());
        }
        if a == "csimp" {
            csimp(st, &fname, pos)?;
        }
        if let Some(sym) = a.strip_prefix("extern_c ") {
            ffi_extern(st, &fname, sym.trim(), pos)?;
        }
        if let Some(sym) = a.strip_prefix("export_c ") {
            ffi_export(st, &fname, sym.trim(), pos)?;
        }
    }
    if !mods.requires.is_empty() || !mods.ensures.is_empty() {
        contract(st, &fname, binders, mods, pos)?;
    }
    if kind == DefKind::Instance || mods.attrs.iter().any(|a| a == "instance") {
        register_instance(st, &fname, pos)?;
        if let Some(p) = mods.attrs.iter().find_map(|a| {
            a.strip_prefix("priority ")
                .and_then(|n| n.parse::<u32>().ok())
        }) {
            st.inst_prio.insert(fname.clone(), p);
        }
        if mods.attrs.iter().any(|a| a == "scoped") {
            st.inst_scoped.insert(fname.clone(), st.ns.clone());
        }
    }
    if mods.attrs.iter().any(|a| a == "class") {
        st.classes.insert(fname);
    }
    Ok(())
}

/// `@[csimp] theorem t (x₁ … xₙ) : f x₁ … xₙ = g x₁ … xₙ`: compiled code
/// runs `g` where the program says `f` (as Lean's `@[csimp]`). Proofs still
/// use `f`; the theorem, checked by the kernel, is why running `g` gives
/// the same results, so nothing is added to what a verdict trusts.
fn csimp(st: &mut State, t: &Name, pos: Pos) -> EResult<()> {
    let bad = || {
        err(
            pos,
            format!("`@[csimp]` needs a theorem `f x₁ … xₙ = g x₁ … xₙ` over its own variables, in order, with `f` a definition: `{t}` is not one"),
        )
    };
    let Some(d) = st.env.get(t) else {
        return bad();
    };
    if !matches!(d.kind, DeclKind::Theorem { .. }) {
        return bad();
    }
    let mut binders = Vec::new();
    let mut body = d.ty.clone();
    while let Kind::Pi(b, dom, rest) = body.kind() {
        binders.push((b.clone(), dom.clone()));
        body = rest.clone();
    }
    let (eq, xs) = body.unfold_apps();
    if eq.const_name().map(|n| &**n) != Some("Eq") || xs.len() != 3 {
        return bad();
    }
    let n = binders.len();
    let (lhs, largs) = xs[1].unfold_apps();
    let (rhs, rargs) = xs[2].unfold_apps();
    let in_order = |args: &[Expr]| {
        args.len() == n
            && args.iter().enumerate().all(|(i, a)| match a.kind() {
                Kind::BVar(k) => *k as usize == n - 1 - i,
                _ => false,
            })
    };
    let (Kind::Const(f, fls), Kind::Const(g, _)) = (lhs.kind(), rhs.kind()) else {
        return bad();
    };
    if !in_order(&largs) || !in_order(&rargs) || f == g {
        return bad();
    }
    // The universe parameters of `f`, as the theorem names them.
    let mut lps = Vec::new();
    for l in fls.iter() {
        match l {
            Level::Param(p) if !lps.contains(p) => lps.push(p.clone()),
            _ => return bad(),
        }
    }
    match st.env.get(f).map(|d| (&d.kind, d.lparams.len())) {
        Some((DeclKind::Def { .. }, k)) if k == lps.len() => {}
        _ => return bad(),
    }
    let mut value = xs[2].clone();
    for (b, dom) in binders.into_iter().rev() {
        value = Expr::lam(b, dom, value);
    }
    st.runtime.insert(
        f.clone(),
        RuntimeDef {
            lparams: lps,
            value,
            recursive: true,
        },
    );
    Ok(())
}

/// `@[unsafe]` propagates: a definition (not a theorem) that uses an unsafe
/// one must be `@[unsafe]` itself, or `@[trusted]` (it vouches that its
/// uses are correct, and `lee trust` lists it).
///
/// The `Ptr` effect propagates too, without an error: a definition that
/// uses a `Ptr`-taking C function (or a definition that does) has it,
/// unless it is `@[trusted]`. A `@[safe]` definition may have neither.
fn unsafe_check(
    st: &mut State,
    fname: &Name,
    kind: DefKind,
    mods: &ast::Modifiers,
    kval: &Expr,
    runtime: Option<&Expr>,
    pos: Pos,
) -> EResult<()> {
    let marked = mods.attrs.iter().any(|a| a == "unsafe");
    let trusted = mods.attrs.iter().any(|a| a == "trusted");
    let safe = mods.attrs.iter().any(|a| a == "safe");
    if marked && trusted {
        return err(
            pos,
            "a definition cannot be both `@[unsafe]` and `@[trusted]`",
        );
    }
    if safe && (marked || trusted) {
        return err(
            pos,
            "a `@[safe]` definition cannot be `@[unsafe]` or `@[trusted]`",
        );
    }
    if marked {
        st.unsafe_decls.insert(fname.clone());
        return Ok(());
    }
    if kind == DefKind::Theorem || (st.unsafe_decls.is_empty() && st.ptr_decls.is_empty()) {
        return Ok(());
    }
    let mut used: Option<Name> = None;
    let mut used_ptr: Option<Name> = None;
    let mut look = |e: &Expr| {
        e.for_each_const(&mut |n| {
            if n == fname {
                return;
            }
            if used.is_none() && st.unsafe_decls.contains(n) {
                used = Some(n.clone());
            }
            if used_ptr.is_none() && st.ptr_decls.contains(n) {
                used_ptr = Some(n.clone());
            }
        })
    };
    look(kval);
    if let Some(rt) = runtime {
        look(rt);
    }
    if safe {
        if let Some(u) = used.as_ref().or(used_ptr.as_ref()) {
            let what = if used.is_some() {
                "is unsafe"
            } else {
                "passes a `Ptr` to C"
            };
            return err(
                pos,
                format!(
                    "`{fname}` is `@[safe]` but uses `{u}`, which {what}: go through a \
                     `@[trusted]` definition that vouches for the use"
                ),
            );
        }
        return Ok(());
    }
    if used_ptr.is_some() {
        if trusted {
            if used.is_none() {
                st.trusted_decls.push(fname.clone());
            }
        } else {
            st.ptr_decls.insert(fname.clone());
        }
    }
    match used {
        Some(_) if trusted => {
            st.trusted_decls.push(fname.clone());
            Ok(())
        }
        Some(u) => err(
            pos,
            format!(
                "`{fname}` uses `{u}`, which is unsafe: mark `{fname}` `@[unsafe]`, \
                 or `@[trusted]` if its uses are safe for every caller"
            ),
        ),
        None => Ok(()),
    }
}

/// `T a…` with `T` an `abbrev` that is not a class, unfolded once:
/// `DecidableEq α` is `(a b : α) → Decidable (a = b)` (leemath #14).
pub(crate) fn unfold_abbrev_head(st: &State, t: &Expr) -> Option<Expr> {
    let (h, args) = t.unfold_apps();
    let Kind::Const(c, ls) = h.kind() else {
        return None;
    };
    if st.classes.contains(c) {
        return None;
    }
    let d = st.env.get(c)?;
    let DeclKind::Def {
        value,
        transparency: Transparency::Abbrev,
        ..
    } = &d.kind
    else {
        return None;
    };
    let v = value.instantiate_levels(&d.lparams, ls);
    Some(crate::tactic::head_beta(&Expr::apps(
        v,
        args.iter().cloned(),
    )))
}

fn register_instance(st: &mut State, n: &Name, pos: Pos) -> EResult<()> {
    let d = st.env.get(n).unwrap();
    let mut t = d.ty.clone();
    loop {
        while let Kind::Pi(_, _, b) = t.kind() {
            t = b.clone();
        }
        match unfold_abbrev_head(st, &t) {
            Some(u) => t = u,
            None => break,
        }
    }
    let Some(c) = t.head().const_name().cloned() else {
        return err(pos, "an instance's type must be a class");
    };
    if !st.classes.contains(&c) {
        return err(pos, format!("`{c}` is not a class"));
    }
    st.instances.entry(c).or_default().push(n.clone());
    Ok(())
}

fn instance_name(
    st: &State,
    _binders: &[ast::Binder],
    ty: Option<&ast::Expr>,
    pos: Pos,
) -> EResult<String> {
    let Some(ty) = ty else {
        return err(pos, "an anonymous instance needs a type");
    };
    // instAddNat for `Add Nat`
    fn heads(e: &ast::Expr, out: &mut String) {
        match &e.kind {
            ast::ExprKind::Ident(n, _) => out.push_str(n.rsplit('.').next().unwrap_or(n)),
            ast::ExprKind::App(f, args) => {
                heads(f, out);
                for a in args {
                    if let ast::Arg::Pos(x) = a {
                        heads(x, out)
                    }
                }
            }
            ast::ExprKind::Arrow(_, b) | ast::ExprKind::Pi(_, b) => heads(b, out),
            ast::ExprKind::BinOp(op, a, b) => {
                out.push_str(match *op {
                    "=" => "Eq",
                    "<" => "Lt",
                    "≤" => "Le",
                    _ => "Op",
                });
                heads(a, out);
                heads(b, out)
            }
            _ => {}
        }
    }
    let mut s = String::from("inst");
    heads(ty, &mut s);
    let mut name = s.clone();
    let mut i = 1;
    while st.env.get(&st.full_name(&name)).is_some() {
        i += 1;
        name = format!("{s}_{i}");
    }
    Ok(name)
}

/// Elaborates a definition body given its argument locals and goal.
type BodyFn<'a> = dyn Fn(&mut Elab, Vec<Expr>, &Expr) -> EResult<Expr> + 'a;

const NO_MORE_ARGS: &str = "structural recursion: no more arguments";

/// Elaborates a header with automatic implicit arguments: restarts when an
/// unbound short name is met, adding it as `{name}` in front.
fn header<'a>(
    st: &'a State,
    spec: &DefSpec,
    unfold: Vec<Name>,
) -> EResult<(Elab<'a>, Vec<Expr>, Option<Expr>)> {
    let mut autos: Vec<String> = Vec::new();
    loop {
        let mut e = Elab::new(st, unfold.clone(), spec.pos);
        e.lparams = spec.lparams.iter().map(|s| s.as_str().into()).collect();
        for u in &st.universes {
            if !e.lparams.iter().any(|p| **p == **u) {
                e.lparams.push(u.as_str().into());
            }
        }
        e.auto_bound = true;
        e.auto_univ = true;
        let mut xs = Vec::new();
        for a in &autos {
            let t = e.m.new_type_mvar();
            xs.push(e.push_scope_local(a, t, None, BinderInfo::Implicit));
        }
        let r = (|| -> EResult<Option<Expr>> {
            for b in spec.binders {
                let t = match &b.ty {
                    Some(t) => e.elab_type(t)?,
                    None => e.m.new_type_mvar(),
                };
                xs.push({
                    let x = e.push_scope_local(&b.name, t, None, binder_info(b.kind));
                    e.m.set_mult(&x, crate::elab::mult_of(b.mult));
                    x
                });
            }
            match spec.ty {
                Some(t) => Ok(Some(e.elab_type(t)?)),
                None => Ok(None),
            }
        })();
        match r {
            Ok(t) => {
                e.auto_bound = false;
                // An automatic argument with an unknown type lives in a sort.
                for x in xs.iter().take(autos.len()) {
                    let ty = e.m.instantiate(&e.m.decl(x).ty.clone());
                    if crate::meta::is_flex(&ty) {
                        let l = e.m.new_level_mvar();
                        e.defeq(&ty, &Expr::sort(l), spec.pos)?;
                    }
                }
                return Ok((e, xs, t));
            }
            Err(ElabError { auto: Some(n), .. }) if !autos.contains(&n) => {
                autos.push(n);
            }
            Err(er) => return Err(ElabError { auto: None, ..er }),
        }
    }
}

/// Turns the level holes left in `es` into new universe parameters.
fn generalize_levels(e: &mut Elab, es: &[Expr]) {
    let mut ids = Vec::new();
    for x in es {
        let x = e.m.instantiate(x);
        e.m.level_mvars(&x, &mut ids);
    }
    let mut k = 1;
    for id in ids {
        let mut n = format!("u_{k}");
        while e.lparams.iter().any(|p| **p == *n) {
            k += 1;
            n = format!("u_{k}");
        }
        k += 1;
        e.lparams.push(n.as_str().into());
        e.m.set_level(id, Level::param(&n));
    }
}

fn zero_levels(e: &mut Elab, x: &Expr) {
    let mut ids = Vec::new();
    e.m.level_mvars(&e.m.instantiate(x), &mut ids);
    for id in ids {
        e.m.set_level(id, Level::Zero);
    }
}

/// Reports the first unsolved hole in `v`.
fn check_solved(e: &mut Elab, v: &Expr, pos: Pos) -> EResult<()> {
    let Some(id) = e.m.first_unassigned(v) else {
        return Ok(());
    };
    let d = e.m.mvars[id as usize].clone();
    // The hole's type in its own context.
    let mut t = d.ty.clone();
    for x in &d.ctx {
        if let Kind::Pi(_, _, b) = t.kind() {
            t = b.instantiate1(&Expr::fvar(*x));
        }
    }
    let p = Pos {
        line: d.pos.0,
        col: d.pos.1,
    };
    let p = if p.line == 0 { pos } else { p };
    let goal = e.show(&t);
    let mut ctx = String::new();
    for x in &d.ctx {
        let ld = e.m.locals[x].clone();
        if ld.name.ends_with('✝') || ld.name.starts_with('_') {
            continue;
        }
        ctx.push_str(&format!("\n  {} : {}", ld.name, e.show(&ld.ty)));
    }
    let msg = match &d.origin {
        MOrigin::Named(n) => format!("unsolved goal ?{n}:{ctx}\n  ⊢ {goal}"),
        MOrigin::Hole => format!("don't know how to fill this hole `_`:{ctx}\n  ⊢ {goal}"),
        MOrigin::Instance => format!("failed to synthesize instance `{goal}`"),
        MOrigin::Natural => {
            format!("could not infer an implicit argument of type `{goal}` (add annotations)")
        }
    };
    err(p, msg)
}

/// Universe parameters the declaration uses, in order.
fn used_lparams(e: &Elab, spec: &DefSpec, es: &[&Expr]) -> Vec<Name> {
    let mut used = Vec::new();
    for x in es {
        x.level_params(&mut used);
    }
    e.lparams
        .iter()
        .filter(|p| spec.lparams.iter().any(|q| **q == ***p) || used.contains(p))
        .cloned()
        .collect()
}

fn elab_defn(st: &State, spec: &DefSpec, mode: Mode) -> EResult<(Vec<Name>, Expr, Expr)> {
    let unfold: Vec<Name> = spec
        .unfold
        .iter()
        .map(|u| st.resolve_global(u).unwrap_or_else(|| u.as_str().into()))
        .collect();
    let (mut e, xs, ty) = header(st, spec, unfold)?;
    let pos = spec.pos;
    if mode == Mode::Header {
        let ty = ty.unwrap();
        e.synthesize(true)?;
        let t = e.m.mk_pi(&xs, ty);
        let t = e.m.instantiate(&t);
        generalize_levels(&mut e, std::slice::from_ref(&t));
        let t = e.m.instantiate(&t);
        check_solved(&mut e, &t, pos)?;
        let lps = used_lparams(&e, spec, &[&t]);
        return Ok((lps, t.clone(), t));
    }
    let body = spec.body.unwrap();
    let mut r_ty = match &ty {
        Some(t) => t.clone(),
        None => e.m.new_type_mvar(),
    };
    // Arms: introduce the matched arguments.
    let mut intro = Vec::new();
    if let DefBody::Arms(arms) = body {
        if ty.is_none() {
            return err(pos, "a definition by pattern matching needs a type");
        }
        let k = arms[0].pats.len();
        for i in 0..k {
            let w = e.whnf(&r_ty, pos)?;
            let Kind::Pi(b, d, bd) = w.kind() else {
                return err(
                    pos,
                    format!("{k} patterns, but the type takes {i} more arguments"),
                );
            };
            let x =
                e.m.push_local_m(&format!("{}✝", b.name), d.clone(), None, b.info, b.mult);
            r_ty = bd.instantiate1(&x);
            intro.push(x);
        }
    }
    let mut all = xs.clone();
    all.extend(intro.iter().cloned());
    if ty.is_some() {
        e.synthesize(true)?;
        let hdr = e.m.mk_pi(&all, r_ty.clone());
        generalize_levels(&mut e, &[hdr]);
    }
    let elab_body = |e: &mut Elab, discrs: Vec<Expr>, goal: &Expr| -> EResult<Expr> {
        match body {
            DefBody::Expr(b) => e.check(b, goal),
            DefBody::Arms(arms) => e.elab_match_on(discrs, arms, goal, pos),
        }
    };
    let full_ty = e.m.mk_pi(&all, r_ty.clone());
    let lps_now: Vec<Name> = e.lparams.clone();
    let value = match mode {
        Mode::Header => unreachable!(),
        Mode::Plain => {
            let b = elab_body(&mut e, intro.clone(), &r_ty)?;
            e.m.mk_lam(&all, b)
        }
        Mode::Runtime => {
            let frec =
                e.m.push_local(&spec.short, full_ty.clone(), None, BinderInfo::Default);
            let fid = Meta::fvar_id(&frec);
            e.runtime = true;
            e.rec = Some(RecCtx {
                fixed_vars: all.iter().take(e.st.var_prefix).cloned().collect(),
                frec: fid,
                full: spec.full.as_str().into(),
                short: spec.short.clone(),
                lparams: lps_now,
                kernel: None,
                wf: None,
            });
            let b = elab_body(&mut e, intro.clone(), &r_ty)?;
            e.m.mk_lam(&all, b)
        }
        Mode::Partial => {
            let inh = Expr::app(
                Expr::cnst("Inhabited".into(), vec![merr(pos, e.m.sort_level(&r_ty))?]),
                r_ty.clone(),
            );
            let Some(inst) = e.synth(&inh, &e.m.live.clone(), 0, pos)? else {
                return err(
                    pos,
                    format!(
                        "`partial def` needs `Inhabited ({})` to stay sound",
                        e.show(&r_ty)
                    ),
                );
            };
            let l = merr(pos, e.m.sort_level(&r_ty))?;
            let d = Expr::apps(
                Expr::cnst("Inhabited.default".into(), vec![l]),
                [r_ty.clone(), inst],
            );
            e.m.mk_lam(&all, d)
        }
        Mode::Wf => wf_rec(&mut e, spec, &all, &r_ty, &full_ty, lps_now)?,
        Mode::Struct(p, ref vary) => struct_rec(
            &mut e, spec, &all, &xs, &intro, &r_ty, p, vary, &full_ty, lps_now, &elab_body,
        )?,
    };
    e.synthesize(true)?;
    let mut value = e.m.instantiate(&value);
    if let (Mode::Runtime, Some(r)) = (&mode, &e.rec) {
        let c = Expr::cnst(
            r.full.clone(),
            r.lparams.iter().map(|p| Level::param(p)).collect(),
        );
        value = value.abstract_fvars(&[r.frec]).instantiate1(&c);
    }
    let full_ty = e.m.instantiate(&full_ty);
    if ty.is_none() {
        generalize_levels(&mut e, std::slice::from_ref(&full_ty));
    }
    zero_levels(&mut e, &value);
    let value = e.m.instantiate(&value);
    let full_ty = e.m.instantiate(&full_ty);
    check_solved(&mut e, &full_ty, pos)?;
    check_solved(&mut e, &value, pos)?;
    let full_ty = crate::meta::clean(&full_ty);
    let value = crate::meta::clean(&value);
    // The arguments matched by arms are `n✝` inside the arms, but in the
    // type they keep the names written there, for `f (n := 3)` (leemath #21).
    let full_ty = if matches!(body, DefBody::Arms(_)) {
        fn unmark(t: &Expr) -> Expr {
            match t.kind() {
                Kind::Pi(b, d, bd) => {
                    let mut b = b.clone();
                    if let Some(n) = b.name.strip_suffix('✝') {
                        if !n.is_empty() {
                            b.name = n.into();
                        }
                    }
                    Expr::pi(b, d.clone(), unmark(bd))
                }
                _ => t.clone(),
            }
        }
        unmark(&full_ty)
    } else {
        full_ty
    };
    let lps = used_lparams(&e, spec, &[&full_ty, &value]);
    Ok((lps, full_ty, value))
}

/// `f.eq_def : ∀ xs, f xs = body`, proved from `WellFounded.fix_eq`. Added
/// when the kernel accepts it: when the body is a term rather than arms,
/// whose `match` sees the measure equation and so differs from the
/// run-time body.
fn wf_eq_def(st: &mut State, fname: &Name, lps: &[Name], kval: &Expr, rt: &Expr) {
    use lee_core::expr::Binder;
    let Some(d) = st.env.get(fname) else {
        return;
    };
    let kty = d.ty.clone();
    let mut tc = lee_core::tc::TypeChecker::new(&st.env, lps.to_vec(), vec![fname.clone()]);
    let (mut t, mut v, mut r) = (kty, kval.clone(), rt.clone());
    let mut xs = Vec::new();
    while let (Kind::Pi(b, dom, tb), Kind::Lam(_, _, vb), Kind::Lam(_, _, rb)) =
        (t.kind(), v.kind(), r.kind())
    {
        let x = tc.push_local(b.clone(), dom.clone(), None);
        let (tb, vb, rb) = (
            tb.instantiate1(&x),
            vb.instantiate1(&x),
            rb.instantiate1(&x),
        );
        t = tb;
        v = vb;
        r = rb;
        xs.push(x);
    }
    let (h, args) = v.unfold_apps();
    let Kind::Const(hn, fls) = h.kind() else {
        return;
    };
    if &**hn != "WellFounded.fix" || args.len() < 6 {
        return;
    }
    let fix_x = Expr::apps(h.clone(), args[..6].iter().cloned());
    let fix_eq = Expr::apps(
        Expr::cnst("WellFounded.fix_eq".into(), fls.to_vec()),
        args[..6].iter().cloned(),
    );
    let build = |tc: &mut lee_core::tc::TypeChecker| -> lee_core::tc::Result<(Expr, Expr)> {
        let cx = tc.infer(&fix_x)?;
        let lc = tc.ensure_sort_of(&cx)?;
        let lr = tc.ensure_sort_of(&t)?;
        let eqty = tc.infer(&fix_eq)?;
        let (_, eargs) = eqty.unfold_apps();
        let a2 = eargs[2].clone();
        let g = tc.push_local(Binder::new("g"), cx.clone(), None);
        let rest = &args[6..];
        let app_g = Expr::apps(g.clone(), rest.iter().cloned());
        let fun_g = tc.mk_lam(std::slice::from_ref(&g), app_g);
        let proof = Expr::apps(
            Expr::cnst("congrArg".into(), vec![lc, lr.clone()]),
            [cx, t.clone(), fix_x.clone(), a2, fun_g, fix_eq.clone()],
        );
        let params: Vec<Level> = lps.iter().map(|p| Level::param(p)).collect();
        let lhs = Expr::apps(Expr::cnst(fname.clone(), params), xs.iter().cloned());
        let stmt = Expr::apps(
            Expr::cnst("Eq".into(), vec![lr]),
            [t.clone(), lhs, r.clone()],
        );
        Ok((tc.mk_pi(&xs, stmt), tc.mk_lam(&xs, proof)))
    };
    let Ok((ty, value)) = build(&mut tc) else {
        return;
    };
    let cmd = Command::Theorem {
        name: format!("{fname}.eq_def").into(),
        lparams: lps.to_vec(),
        ty,
        value,
        unfold: vec![fname.clone()],
    };
    if lee_core::check::check_command(&st.env, &cmd).is_ok() {
        let _ = lee_core::add_command(&mut st.env, &cmd);
    }
}

/// `f xs := WellFounded.fix Nat.lt_wf C F (m xs) xs rfl` with
/// `C k := ∀ xs, m xs = k → R xs`; the body sees the equation as `h✝wf`.
fn wf_rec(
    e: &mut Elab,
    spec: &DefSpec,
    all: &[Expr],
    r_ty: &Expr,
    full_ty: &Expr,
    lps_now: Vec<Name>,
) -> EResult<Expr> {
    let pos = spec.pos;
    let (names, mast) = spec.termination.unwrap();
    if names.len() > all.len() {
        return err(
            pos,
            "`termination_by` names more arguments than the definition has",
        );
    }
    let nat = Expr::cnst("Nat".into(), vec![]);
    let saved = e.scope.clone();
    for (n, x) in names.iter().zip(&all[all.len() - names.len()..]) {
        if n != "_" {
            e.scope.push((n.clone(), x.clone()));
        }
    }
    let m = e.check(mast, &nat);
    e.scope = saved;
    let m = m?;
    e.synthesize(true)?;
    let m = e.m.instantiate(&m);
    let mlam = e.m.mk_lam(all, m.clone());
    let eq = |a: &Expr, b: &Expr| {
        Expr::apps(
            Expr::cnst("Eq".into(), vec![Level::succ(Level::Zero)]),
            [nat.clone(), a.clone(), b.clone()],
        )
    };
    let lt = |a: &Expr, b: &Expr| {
        Expr::apps(
            Expr::cnst("LT.lt".into(), vec![Level::Zero]),
            [
                nat.clone(),
                Expr::cnst("instLTNat".into(), vec![]),
                a.clone(),
                b.clone(),
            ],
        )
    };
    let kv = e.m.push_local("k✝", nat.clone(), None, BinderInfo::Default);
    let h0 =
        e.m.push_local("h✝wf", eq(&m, &kv), None, BinderInfo::Default);
    let mut tel = all.to_vec();
    tel.push(h0.clone());
    let cbody = e.m.mk_pi(&tel, r_ty.clone());
    let goal = e.m.mk_pi(std::slice::from_ref(&h0), r_ty.clone());
    e.m.pop_locals(1);
    let cfun = e.m.mk_lam(std::slice::from_ref(&kv), cbody.clone());
    let j = e.m.push_local("j✝", nat.clone(), None, BinderInfo::Default);
    let hj =
        e.m.push_local("hj✝", lt(&j, &kv), None, BinderInfo::Default);
    let cj = crate::meta::beta(&cfun, std::slice::from_ref(&j));
    let ih_ty = e.m.mk_pi(&[j.clone(), hj.clone()], cj);
    e.m.pop_locals(2);
    let ih = e.m.push_local("ih✝", ih_ty, None, BinderInfo::Default);
    let frec =
        e.m.push_local(&spec.short, full_ty.clone(), None, BinderInfo::Default);
    let fid = Meta::fvar_id(&frec);
    e.rec = Some(RecCtx {
        fixed_vars: all.iter().take(e.st.var_prefix).cloned().collect(),
        frec: fid,
        full: spec.full.as_str().into(),
        short: spec.short.clone(),
        lparams: lps_now,
        kernel: None,
        wf: Some(crate::elab::WfRec {
            ih: ih.clone(),
            mlam,
            nargs: all.len(),
            decreasing: spec.decreasing.cloned(),
        }),
    });
    // The body, under `fun h✝wf => …` (in each arm, so the match refines it).
    let hb = |b: &ast::Expr| ast::Expr {
        pos: b.pos,
        kind: ast::ExprKind::Lam(
            vec![ast::Binder {
                name: "h✝wf".into(),
                ty: None,
                kind: ast::BinderKind::Explicit,
                mult: ast::Mult::Many,
                pos: b.pos,
            }],
            Box::new(b.clone()),
        ),
    };
    let n_intro = match spec.body.unwrap() {
        DefBody::Arms(arms) => arms[0].pats.len(),
        DefBody::Expr(_) => 0,
    };
    let discrs: Vec<Expr> = all[all.len() - n_intro..].to_vec();
    let body = match spec.body.unwrap() {
        DefBody::Expr(b) => e.check(&hb(b), &goal)?,
        DefBody::Arms(arms) => {
            let arms: Vec<ast::Arm> = arms
                .iter()
                .map(|a| ast::Arm {
                    pats: a.pats.clone(),
                    rhs: hb(&a.rhs),
                    pos: a.pos,
                })
                .collect();
            e.elab_match_on(discrs, &arms, &goal, pos)?
        }
    };
    e.synthesize(true)?;
    let body = e.m.instantiate(&body);
    e.prove_wf_goals(&body)?;
    let body = e.m.instantiate(&body);
    if body.mentions_fvar(fid) {
        if std::env::var("LEE_DEBUG").is_ok() {
            eprintln!("wf body: {}", e.m.show(&body));
        }
        return err(
            pos,
            format!(
                "`{}` must be applied to all its arguments in a well-founded definition",
                spec.short
            ),
        );
    }
    let mut fargs = vec![kv.clone(), ih.clone()];
    fargs.extend(all.iter().cloned());
    let fun = e.m.mk_lam(&fargs, body);
    let a = e.m.push_local("a✝", nat.clone(), None, BinderInfo::Default);
    let b = e.m.push_local("b✝", nat.clone(), None, BinderInfo::Default);
    let rel = e.m.mk_lam(&[a.clone(), b.clone()], lt(&a, &b));
    e.m.pop_locals(2);
    let (fix, fty) = e.const_term(&"WellFounded.fix".into(), None, pos)?;
    let wf = Expr::cnst("Nat.lt_wf".into(), vec![]);
    let (v, _) = e.app_infer(fix, fty, &[nat.clone(), cfun, rel, wf, fun, m.clone()], pos)?;
    let refl = Expr::apps(
        Expr::cnst("Eq.refl".into(), vec![Level::succ(Level::Zero)]),
        [nat, m],
    );
    let mut v = Expr::apps(v, all.iter().cloned());
    v = Expr::app(v, refl);
    Ok(e.m.mk_lam(all, v))
}

#[allow(clippy::too_many_arguments)]
fn struct_rec(
    e: &mut Elab,
    spec: &DefSpec,
    all: &[Expr],
    _named: &[Expr],
    intro: &[Expr],
    r_ty: &Expr,
    p: usize,
    vary: &[usize],
    full_ty: &Expr,
    lps_now: Vec<Name>,
    elab_body: &BodyFn<'_>,
) -> EResult<Expr> {
    let pos = spec.pos;
    if p >= all.len() {
        return err(pos, NO_MORE_ARGS);
    }
    let x = all[p].clone();
    if std::env::var("LEE_DEBUG").is_ok() {
        let names: Vec<String> = all.iter().map(|a| e.m.decl(a).name.to_string()).collect();
        eprintln!(
            "struct_rec p={p} all={names:?} xty={}",
            e.show(&e.m.decl(&x).ty.clone())
        );
    }
    let xid = Meta::fvar_id(&x);
    let xty = e.m.instantiate(&e.m.decl(&x).ty.clone());
    let w = e.whnf(&xty, pos)?;
    let (h, args) = w.unfold_apps();
    let Kind::Const(ind, ind_ls) = h.kind() else {
        return err(
            pos,
            format!(
                "structural recursion: argument #{} is not of an inductive type",
                p + 1
            ),
        );
    };
    let (ind, ind_ls) = (ind.clone(), ind_ls.to_vec());
    let Some(DeclKind::Inductive { nparams, .. }) = e.st.env.get(&ind).map(|d| d.kind.clone())
    else {
        return err(
            pos,
            format!(
                "structural recursion: argument #{} is not of an inductive type",
                p + 1
            ),
        );
    };
    let brec: Name = format!("{ind}.brecOn").into();
    if e.st.env.get(&brec).is_none() {
        return err(
            pos,
            format!("structural recursion on `{ind}` is not available (no `{brec}`)"),
        );
    }
    let ps: Vec<Expr> = args[..nparams].to_vec();
    let is: Vec<Expr> = args[nparams..].to_vec();
    let mut idx_pos = Vec::new();
    for i in &is {
        match all[..p].iter().position(|a| a == i) {
            Some(k) if !idx_pos.contains(&k) => idx_pos.push(k),
            _ => {
                return err(
                    pos,
                    format!(
                        "structural recursion: the index `{}` is not an earlier argument",
                        e.show(i)
                    ),
                )
            }
        }
    }
    let is_ids: Vec<u64> = idx_pos.iter().map(|k| Meta::fvar_id(&all[*k])).collect();
    let mut fixed = Vec::new();
    let vary_ids: Vec<u64> = vary.iter().map(|k| Meta::fvar_id(&all[*k])).collect();
    if vary.iter().any(|k| idx_pos.contains(k)) {
        return err(
            pos,
            "structural recursion: an index changes in a recursive call",
        );
    }
    for (k, a) in all[..p].iter().enumerate() {
        if idx_pos.contains(&k) || vary.contains(&k) {
            continue;
        }
        let t = e.m.instantiate(&e.m.decl(a).ty.clone());
        if vary_ids.iter().any(|i| t.mentions_fvar(*i)) {
            return err(
                pos,
                "structural recursion: a fixed argument depends on one that changes",
            );
        }
        let t = e.m.instantiate(&e.m.decl(a).ty.clone());
        if is_ids.iter().any(|i| t.mentions_fvar(*i)) {
            return err(
                pos,
                "structural recursion: a fixed argument depends on an index",
            );
        }
        fixed.push((k, a.clone()));
    }
    for q in &ps {
        if is_ids.iter().any(|i| q.mentions_fvar(*i)) {
            return err(pos, "structural recursion: a parameter depends on an index");
        }
    }
    for i in &is_ids {
        let t = e.m.instantiate(&e.m.locals[i].ty.clone());
        if vary_ids.iter().any(|v| t.mentions_fvar(*v)) {
            return err(
                pos,
                "structural recursion: an index depends on an argument that changes",
            );
        }
    }
    if vary_ids.iter().any(|v| xty.mentions_fvar(*v)) {
        return err(
            pos,
            "structural recursion: the recursion argument depends on one that changes",
        );
    }
    let vary_args: Vec<Expr> = vary.iter().map(|k| all[*k].clone()).collect();
    // The motive takes the changing arguments, then the ones after.
    let after: Vec<Expr> = vary_args.iter().chain(&all[p + 1..]).cloned().collect();
    let after_ids: Vec<u64> = after.iter().map(Meta::fvar_id).collect();
    let mot_body = e.m.mk_pi(&after, r_ty.clone());
    let level = merr(pos, e.m.sort_level(&mot_body))?;
    let mut mxs: Vec<Expr> = is_ids.iter().map(|i| Expr::fvar(*i)).collect();
    mxs.push(x.clone());
    let motive_val = e.m.mk_motive(&mxs, mot_body);
    let motive_ty = e.infer(&motive_val, pos)?;
    // The frec local is not live.
    let frec =
        e.m.push_local(&spec.short, full_ty.clone(), None, BinderInfo::Default);
    let fid = Meta::fvar_id(&frec);
    e.m.live.retain(|y| *y != fid);
    // New context for F.
    let saved_live = e.m.live.clone();
    let saved_scope = e.scope.clone();
    let mut gone: Vec<u64> = is_ids.clone();
    gone.push(xid);
    gone.extend(after_ids.iter().copied());
    e.m.live.retain(|y| !gone.contains(y));
    let motive = e.m.push_local(
        "motive",
        motive_ty,
        Some(motive_val.clone()),
        BinderInfo::Default,
    );
    let mid = Meta::fvar_id(&motive);
    let mut ids: Vec<u64> = Vec::new();
    let mut vals: Vec<Expr> = Vec::new();
    let sub = |t: &Expr, ids: &[u64], vals: &[Expr]| t.abstract_fvars(ids).instantiate(vals);
    let mut new_is = Vec::new();
    for i in &is_ids {
        let d = e.m.locals[i].clone();
        let t = sub(&e.m.instantiate(&d.ty), &ids, &vals);
        let ni = e.m.push_local(&d.name, t, None, BinderInfo::Default);
        ids.push(*i);
        vals.push(ni.clone());
        new_is.push(ni);
    }
    let nx_ty = sub(&xty, &ids, &vals);
    let xname = e.m.locals[&xid].name.clone();
    let nx = e.m.push_local(&xname, nx_ty, None, BinderInfo::Default);
    ids.push(xid);
    vals.push(nx.clone());
    let mut below_lv = vec![level.clone()];
    below_lv.extend(ind_ls.iter().cloned());
    let below_ty = {
        let mut t = Expr::apps(
            Expr::cnst(format!("{ind}.below").into(), below_lv.clone()),
            ps.iter().cloned(),
        );
        t = Expr::app(t, motive.clone());
        t = Expr::apps(t, new_is.iter().cloned());
        Expr::app(t, nx.clone())
    };
    let below =
        e.m.push_local("_below", below_ty, None, BinderInfo::Default);
    let mut new_after = Vec::new();
    for a in &after_ids {
        let d = e.m.locals[a].clone();
        let t = sub(&e.m.instantiate(&d.ty), &ids, &vals);
        let na = e.m.push_local_m(&d.name, t, None, d.info, d.mult);
        ids.push(*a);
        vals.push(na.clone());
        new_after.push(na);
    }
    for (_, v) in e.scope.iter_mut() {
        *v = v.abstract_fvars(&ids).instantiate(&vals);
    }
    let goal = sub(&e.m.instantiate(r_ty), &ids, &vals);
    let discrs: Vec<Expr> = intro.iter().map(|d| sub(d, &ids, &vals)).collect();
    e.rec = Some(RecCtx {
        fixed_vars: all.iter().take(e.st.var_prefix).cloned().collect(),
        frec: fid,
        full: spec.full.as_str().into(),
        short: spec.short.clone(),
        lparams: lps_now,
        kernel: Some(StructRec {
            motive: mid,
            fixed,
            idx_pos: idx_pos.clone(),
            rec_pos: p,
            vary: vary.to_vec(),
        }),
        wf: None,
    });
    let r = elab_body(e, discrs, &goal);
    let r = r.and_then(|b| {
        e.synthesize(false)?;
        Ok(b)
    });
    let r = r.map(|b| {
        let mut fxs = new_is.clone();
        fxs.push(nx.clone());
        fxs.push(below.clone());
        fxs.extend(new_after.iter().cloned());
        e.m.mk_lam(&fxs, b)
    });
    e.m.live = saved_live;
    e.scope = saved_scope;
    e.rec = None;
    let f = r?;
    let f = e.m.instantiate(&f);
    if f.mentions_fvar(fid) {
        return err(
            pos,
            "structural recursion: a recursive call was not translated",
        );
    }
    let f = f.abstract_fvars(&[mid]).instantiate1(&motive_val);
    let mut app = Expr::apps(Expr::cnst(brec, below_lv), ps);
    app = Expr::app(app, motive_val);
    app = Expr::apps(app, is_ids.iter().map(|i| Expr::fvar(*i)));
    app = Expr::app(app, x);
    app = Expr::app(app, f);
    app = Expr::apps(app, after);
    Ok(e.m.mk_lam(all, app))
}

// ---- inductive types ----------------------------------------------------------------

fn elab_inductives(st: &mut State, ds: &[ast::Decl]) -> EResult<()> {
    let pos = ds[0].pos();
    let (block, names, ctor_names) = {
        let st_ref: &State = st;
        build_inductives(st_ref, ds, pos)?
    };
    for n in &names {
        check_fresh(st, n, pos)?;
    }
    for c in &ctor_names {
        check_fresh(st, c, pos)?;
    }
    add(st, &Command::Inductive(block), pos)?;
    gen_aux(st, &names[0].as_str().into(), pos)?;
    for d in ds {
        if let ast::Decl::Inductive { deriving, mods, .. } = d {
            if !deriving.is_empty() {
                if let ast::Decl::Inductive { name, binders, .. } = d {
                    crate::derive::derive(st, name, binders, None, deriving, pos)?;
                }
            }
            if mods.attrs.iter().any(|a| a == "class") {
                if let ast::Decl::Inductive { name, .. } = d {
                    let full: Name = st.full_name(name).into();
                    st.classes.insert(full);
                }
            }
        }
    }
    Ok(())
}

type IndResult = (IndBlock, Vec<String>, Vec<String>);

fn build_inductives(st: &State, ds: &[ast::Decl], pos: Pos) -> EResult<IndResult> {
    let mut autos: Vec<String> = Vec::new();
    loop {
        match build_inductives_try(st, ds, pos, &autos) {
            Err(ElabError { auto: Some(n), .. }) if !autos.contains(&n) => autos.push(n),
            Err(e) => return Err(ElabError { auto: None, ..e }),
            Ok(r) => return Ok(r),
        }
    }
}

fn build_inductives_try(
    st: &State,
    ds: &[ast::Decl],
    pos: Pos,
    autos: &[String],
) -> EResult<IndResult> {
    let mut e = Elab::new(st, vec![], pos);
    let first_lparams = match &ds[0] {
        ast::Decl::Inductive { lparams, .. } => lparams.clone(),
        _ => vec![],
    };
    e.lparams = first_lparams.iter().map(|s| s.as_str().into()).collect();
    for u in &st.universes {
        if !e.lparams.iter().any(|p| **p == **u) {
            e.lparams.push(u.as_str().into());
        }
    }
    e.auto_univ = true;
    e.auto_bound = true;
    let mut types = Vec::new();
    let mut params_ast: Option<&[ast::Binder]> = None;
    for d in ds {
        let ast::Decl::Inductive {
            name,
            binders,
            ty,
            ctors,
            ..
        } = d
        else {
            unreachable!()
        };
        match params_ast {
            None => params_ast = Some(binders),
            Some(p) => {
                if p.len() != binders.len() {
                    return err(
                        d.pos(),
                        "the types of a mutual block must have the same parameters",
                    );
                }
            }
        }
        types.push((name.clone(), ty.as_ref(), ctors.as_slice()));
    }
    let mut ps = Vec::new();
    for a in autos {
        let t = e.m.new_type_mvar();
        ps.push(e.push_scope_local(a, t, None, BinderInfo::Implicit));
    }
    for b in params_ast.unwrap() {
        let t = match &b.ty {
            Some(t) => e.elab_type(t)?,
            None => e.m.new_type_mvar(),
        };
        ps.push({
            let x = e.push_scope_local(&b.name, t, None, binder_info(b.kind));
            e.m.set_mult(&x, crate::elab::mult_of(b.mult));
            x
        });
    }
    let mut tys = Vec::new();
    for (name, ty, ctors) in &types {
        let (t, sm) = match ty {
            Some(t) => (e.elab_type(t)?, None),
            None => {
                let l = e.m.new_level_mvar();
                let Level::MVar(id) = l else { unreachable!() };
                (Expr::sort(l), Some(id))
            }
        };
        tys.push((name.clone(), e.m.mk_pi(&ps, t), *ctors, sm));
    }
    // The type locals: put them before the parameters in `live`.
    let saved_live = e.m.live.clone();
    e.m.live.clear();
    let mut tinfo: Vec<(String, Expr, Expr, Option<u64>)> = Vec::new();
    let mut ctor_lists: Vec<&[ast::Ctor]> = Vec::new();
    for (name, ty, ctors, sm) in tys {
        let full = st.full_name(&name);
        let fv = e.m.push_local(&name, ty.clone(), None, BinderInfo::Default);
        e.scope.push((name.clone(), fv.clone()));
        e.scope.push((full.clone(), fv.clone()));
        tinfo.push((full, ty, fv, sm));
        ctor_lists.push(ctors);
    }
    e.m.live.extend(saved_live.iter().copied());
    let type_ids: Vec<u64> = tinfo
        .iter()
        .map(|(_, _, fv, _)| Meta::fvar_id(fv))
        .collect();
    let nparams = ps.len();
    let mut out_types = Vec::new();
    let mut ctor_names = Vec::new();
    let mut field_levels: Vec<Vec<Level>> = vec![vec![]; tinfo.len()];
    let mut raw_ctors: Vec<Vec<(String, Expr)>> = vec![];
    for (k, (full, _, fv, _)) in tinfo.iter().enumerate() {
        let mut cs = Vec::new();
        for c in ctor_lists[k].iter() {
            let cfull = format!("{full}.{}", c.name);
            // Constructor-level automatic implicits.
            let mut cautos: Vec<String> = Vec::new();
            let cty = loop {
                let live0 = e.m.live.len();
                let scope0 = e.scope.len();
                let mut fs = Vec::new();
                for a in &cautos {
                    let t = e.m.new_type_mvar();
                    fs.push(e.push_scope_local(a, t, None, BinderInfo::Implicit));
                }
                let r = (|| -> EResult<Expr> {
                    for b in &c.binders {
                        let t = match &b.ty {
                            Some(t) => e.elab_type(t)?,
                            None => e.m.new_type_mvar(),
                        };
                        fs.push({
                            let x = e.push_scope_local(&b.name, t, None, binder_info(b.kind));
                            e.m.set_mult(&x, crate::elab::mult_of(b.mult));
                            x
                        });
                    }
                    let res = match &c.ty {
                        Some(t) => e.elab_type(t)?,
                        None => Expr::apps(fv.clone(), ps.iter().cloned()),
                    };
                    e.synthesize(false)?;
                    Ok(res)
                })();
                match r {
                    Ok(res) => {
                        // Universe levels of the fields that are not recursive.
                        for f in &fs {
                            let ft = e.m.instantiate(&e.m.decl(f).ty.clone());
                            if type_ids.iter().any(|i| ft.mentions_fvar(*i)) {
                                continue;
                            }
                            if let Ok(l) = e.m.sort_level(&ft) {
                                field_levels[k].push(l);
                            }
                        }
                        let t = e.m.mk_pi(&fs, res);
                        e.m.live.truncate(live0);
                        e.scope.truncate(scope0);
                        break t;
                    }
                    Err(ElabError { auto: Some(n), .. })
                        if !cautos.contains(&n) && !e.scope.iter().any(|(s, _)| *s == n) =>
                    {
                        e.m.live.truncate(live0);
                        e.scope.truncate(scope0);
                        cautos.push(n);
                    }
                    Err(er) => return Err(er),
                }
            };
            cs.push((cfull.clone(), cty));
            ctor_names.push(cfull);
        }
        raw_ctors.push(cs);
    }
    // Inferred sorts: max 1 (field levels).
    for (k, (_, _, _, sm)) in tinfo.iter().enumerate() {
        if let Some(id) = sm {
            if e.m.lmvars[*id as usize].is_none() {
                let mut l = Level::of_nat(1);
                for fl in &field_levels[k] {
                    let fl = e.m.inst_level(fl);
                    if fl.leq(&l) && !fl.has_mvar() {
                        continue;
                    }
                    l = Level::max(l, fl);
                }
                e.m.set_level(*id, crate::meta::simp_level(&l));
            }
        }
    }
    e.synthesize(true)?;
    // An inferred sort that still has holes (`Type ?v`, from a recursive
    // field like `List T`) is `Type`, as in Lean, not a new parameter.
    for (_, _, _, sm) in &tinfo {
        if let Some(id) = sm {
            let l = e.m.inst_level(&Level::MVar(*id));
            let mut ms = Vec::new();
            e.m.level_mvars(&Expr::sort(l), &mut ms);
            for m in ms {
                if e.m.lmvars[m as usize].is_none() {
                    e.m.set_level(m, Level::Zero);
                }
            }
        }
    }
    // Universe holes become parameters.
    let mut to_gen: Vec<Expr> = tinfo.iter().map(|(_, ty, _, _)| ty.clone()).collect();
    for cs in &raw_ctors {
        for (_, t) in cs {
            to_gen.push(e.m.mk_pi(&ps, t.clone()));
        }
    }
    generalize_levels(&mut e, &to_gen);
    let mut used = Vec::new();
    for t in &to_gen {
        e.m.instantiate(t).level_params(&mut used);
    }
    let lparams: Vec<Name> = e
        .lparams
        .iter()
        .filter(|p| first_lparams.iter().any(|q| **q == ***p) || used.contains(p))
        .cloned()
        .collect();
    let lv: Vec<Level> = lparams.iter().map(|p| Level::param(p)).collect();
    let consts: Vec<Expr> = tinfo
        .iter()
        .map(|(full, _, _, _)| Expr::cnst(full.as_str().into(), lv.clone()))
        .collect();
    let fix = |e: &Elab, t: &Expr| -> Expr {
        e.m.instantiate(t)
            .abstract_fvars(&type_ids)
            .instantiate(&consts)
    };
    // Constructors take the parameters implicitly.
    let param_infos: Vec<BinderInfo> = ps.iter().map(|x| e.m.decl(x).info).collect();
    for (k, (full, ty, _, _)) in tinfo.iter().enumerate() {
        let mut ctors = Vec::new();
        for (cn, ct) in &raw_ctors[k] {
            // As Lean: instance parameters stay instance-implicit, so a
            // constructor application finds them (leemath #30).
            for x in &ps {
                let id = Meta::fvar_id(x);
                let l = e.m.locals.get_mut(&id).unwrap();
                if l.info != BinderInfo::Instance {
                    l.info = BinderInfo::Implicit;
                }
            }
            let full_ct = e.m.mk_pi(&ps, ct.clone());
            for (x, i) in ps.iter().zip(&param_infos) {
                let id = Meta::fvar_id(x);
                e.m.locals.get_mut(&id).unwrap().info = *i;
            }
            let full_ct = fix(&e, &full_ct);
            if full_ct.has_mvar() {
                let mut tmp = full_ct.clone();
                tmp = e.m.instantiate(&tmp);
                check_solved(&mut e, &tmp, pos)?;
            }
            ctors.push((cn.as_str().into(), full_ct));
        }
        let ty = fix(&e, ty);
        check_solved(&mut e, &ty, pos)?;
        out_types.push(IndType {
            name: full.as_str().into(),
            ty,
            ctors,
        });
    }
    let names = tinfo.iter().map(|(f, _, _, _)| f.clone()).collect();
    Ok((
        IndBlock {
            lparams,
            nparams,
            types: out_types,
        },
        names,
        ctor_names,
    ))
}

// ---- structures and classes -----------------------------------------------------------

fn elab_structure(st: &mut State, d: &ast::Decl) -> EResult<()> {
    let ast::Decl::Structure {
        is_class,
        name,
        lparams,
        binders,
        extends,
        ty,
        ctor,
        fields,
        deriving,
        pos,
        ..
    } = d
    else {
        unreachable!()
    };
    let pos = *pos;
    let full = st.full_name(name);
    check_fresh(st, &full, pos)?;
    // `extends P args`: a first field `toP : P args` per parent.
    let mut parents: Vec<(Name, Name)> = Vec::new();
    let mut all_fields: Vec<ast::Field> = Vec::new();
    for pe in extends {
        let head = {
            let mut h = pe;
            while let ast::ExprKind::App(f, _) = &h.kind {
                h = f;
            }
            h
        };
        let ast::ExprKind::Ident(pn, _) = &head.kind else {
            return err(pe.pos, "`extends` needs a structure name");
        };
        let Some(pfull) = st.resolve_global(pn) else {
            return err(pe.pos, format!("unknown structure `{pn}`"));
        };
        if !st.structs.contains_key(&pfull) {
            return err(pe.pos, format!("`{pfull}` is not a structure"));
        }
        let short = pfull.rsplit('.').next().unwrap_or(&pfull).to_string();
        let fname = format!("to{short}");
        for f in st.flat_fields(&pfull) {
            if fields.iter().any(|g| *g.name == *f) {
                return err(
                    pe.pos,
                    format!("field `{f}` is already a field of the parent `{pfull}`"),
                );
            }
        }
        parents.push((fname.as_str().into(), pfull));
        all_fields.push(ast::Field {
            name: fname,
            binders: vec![],
            ty: pe.clone(),
            default: None,
            pos: pe.pos,
        });
    }
    all_fields.extend(fields.iter().cloned());
    let fields = &all_fields;
    let ctor_short = ctor.clone().unwrap_or_else(|| "mk".into());
    // Build the inductive by hand: one constructor with the fields.
    let (block, field_names, defaults) = {
        let mut autos: Vec<String> = Vec::new();
        loop {
            match build_structure(
                st,
                &full,
                &ctor_short,
                lparams,
                binders,
                ty.as_ref(),
                fields,
                pos,
                &autos,
            ) {
                Err(ElabError { auto: Some(n), .. }) if !autos.contains(&n) => autos.push(n),
                Err(e) => return Err(ElabError { auto: None, ..e }),
                Ok(r) => break r,
            }
        }
    };
    let nparams = block.nparams;
    let lps = block.lparams.clone();
    add(st, &Command::Inductive(block), pos)?;
    let fname: Name = full.as_str().into();
    gen_aux(st, &fname, pos)?;
    if *is_class {
        st.classes.insert(fname.clone());
        let mut outs = Vec::new();
        let mut t = st.env.get(&fname).unwrap().ty.clone();
        let mut i = 0;
        while let Kind::Pi(_, d, b) = t.kind() {
            if d.head().const_name().map(|n| &**n) == Some("outParam") {
                outs.push(i);
            }
            i += 1;
            t = b.clone();
        }
        if !outs.is_empty() {
            st.out_params.insert(fname.clone(), outs);
        }
    }
    // Projections.
    for (i, f) in field_names.iter().enumerate() {
        let cmd = {
            let st_ref: &State = st;
            projection(st_ref, &fname, &lps, nparams, i, f, *is_class, pos)?
        };
        add(st, &cmd, pos)?;
    }
    st.structs.insert(
        fname.clone(),
        StructInfo {
            ctor: format!("{full}.{ctor_short}").into(),
            fields: field_names.iter().map(|f| f.as_str().into()).collect(),
            nparams,
            defaults,
            parents: parents.clone(),
        },
    );
    inherited_accessors(st, &fname, &lps, nparams, &parents, *is_class, pos)?;
    if !deriving.is_empty() {
        crate::derive::derive(st, name, binders, Some(field_names.clone()), deriving, pos)?;
    }
    Ok(())
}

/// For `S extends P`: `S.g := fun ps self => P.g args (S.toP self)` for each
/// field `g` of `P`, reducible, so `s.g` works and computes; for a class,
/// `S.toP` is an instance of `P`.
fn inherited_accessors(
    st: &mut State,
    s: &Name,
    lps: &[Name],
    nparams: usize,
    parents: &[(Name, Name)],
    is_class: bool,
    pos: Pos,
) -> EResult<()> {
    for (pf, p) in parents {
        let to_p: Name = format!("{s}.{pf}").into();
        if is_class {
            st.instances
                .entry(p.clone())
                .or_default()
                .push(to_p.clone());
        }
        for g in st.flat_fields(p) {
            let acc: Name = format!("{s}.{g}").into();
            if st.env.get(&acc).is_some() {
                continue;
            }
            let cmd = {
                let mut m = Meta::new(&st.env, vec![]);
                let lv: Vec<Level> = lps.iter().map(|l| Level::param(l)).collect();
                let tp = st.env.get(&to_p).unwrap();
                let mut t = tp.ty.instantiate_levels(&tp.lparams, &lv);
                let mut xs = Vec::new();
                for _ in 0..=nparams {
                    let Kind::Pi(b, d, body) = t.kind() else {
                        unreachable!()
                    };
                    let x = m.push_local_m(&b.name, d.clone(), None, b.info, b.mult);
                    t = body.instantiate1(&x);
                    xs.push(x);
                }
                let selfv = xs[nparams].clone();
                let pty = m.whnf(&t).map_err(|e| ElabError {
                    pos,
                    msg: e,
                    auto: None,
                })?;
                let (ph, pargs) = pty.unfold_apps();
                let Kind::Const(_, pls) = ph.kind() else {
                    unreachable!()
                };
                let parent_val = Expr::app(
                    Expr::apps(
                        Expr::cnst(to_p.clone(), lv.clone()),
                        xs[..nparams].iter().cloned(),
                    ),
                    selfv,
                );
                let pg: Name = format!("{p}.{g}").into();
                let v = Expr::app(
                    Expr::apps(Expr::cnst(pg, pls.to_vec()), pargs.iter().cloned()),
                    parent_val,
                );
                let vty = m.infer(&v).map_err(|e| ElabError {
                    pos,
                    msg: e,
                    auto: None,
                })?;
                let ty = m.mk_pi(&xs, vty);
                let value = m.mk_lam(&xs, v);
                Command::Def {
                    name: acc.clone(),
                    lparams: lps.to_vec(),
                    ty,
                    value,
                    transparency: Transparency::Abbrev,
                    unfold: vec![],
                }
            };
            add(st, &cmd, pos)?;
            st.inherited_acc.insert(acc);
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn build_structure(
    st: &State,
    full: &str,
    ctor_short: &str,
    lparams: &[String],
    binders: &[ast::Binder],
    ty: Option<&ast::Expr>,
    fields: &[ast::Field],
    pos: Pos,
    autos: &[String],
) -> EResult<(IndBlock, Vec<String>, HashMap<String, ast::Expr>)> {
    let mut e = Elab::new(st, vec![], pos);
    e.lparams = lparams.iter().map(|s| s.as_str().into()).collect();
    for u in &st.universes {
        if !e.lparams.iter().any(|p| **p == **u) {
            e.lparams.push(u.as_str().into());
        }
    }
    e.auto_univ = true;
    e.auto_bound = true;
    let mut ps = Vec::new();
    for a in autos {
        let t = e.m.new_type_mvar();
        ps.push(e.push_scope_local(a, t, None, BinderInfo::Implicit));
    }
    for b in binders {
        let t = match &b.ty {
            Some(t) => e.elab_type(t)?,
            None => e.m.new_type_mvar(),
        };
        ps.push({
            let x = e.push_scope_local(&b.name, t, None, binder_info(b.kind));
            e.m.set_mult(&x, crate::elab::mult_of(b.mult));
            x
        });
    }
    let sort = match ty {
        Some(t) => Some(e.elab_type(t)?),
        None => None,
    };
    let mut fs = Vec::new();
    let mut names = Vec::new();
    let mut defaults = HashMap::new();
    let mut levels = Vec::new();
    for f in fields {
        let n0 = e.m.live.len();
        let mut bs = Vec::new();
        for b in &f.binders {
            let t = match &b.ty {
                Some(t) => e.elab_type(t)?,
                None => e.m.new_type_mvar(),
            };
            bs.push({
                let x = e.push_scope_local(&b.name, t, None, binder_info(b.kind));
                e.m.set_mult(&x, crate::elab::mult_of(b.mult));
                x
            });
        }
        let t = e.elab_type(&f.ty)?;
        let t = e.m.mk_pi(&bs, t);
        e.pop_scope_local(e.m.live.len() - n0);
        levels.push(merr(f.pos, e.m.sort_level(&t))?);
        fs.push(e.push_scope_local(&f.name, t, None, BinderInfo::Default));
        names.push(f.name.clone());
        if let Some(dv) = &f.default {
            defaults.insert(f.name.clone(), dv.clone());
        }
    }
    e.synthesize(true)?;
    let sort = match sort {
        Some(s) => s,
        None => {
            let mut l = Level::of_nat(1);
            for fl in &levels {
                let fl = e.m.inst_level(fl);
                if !fl.has_mvar() && fl.leq(&l) {
                    continue;
                }
                l = Level::max(l, fl);
            }
            Expr::sort(crate::meta::simp_level(&l))
        }
    };
    let ind_ty = e.m.mk_pi(&ps, sort);
    // The constructor's result mentions the structure itself: a placeholder
    // local, replaced by the constant below.
    let self_fv =
        e.m.push_local(full, ind_ty.clone(), None, BinderInfo::Default);
    let res = Expr::apps(self_fv.clone(), ps.iter().cloned());
    let ct = e.m.mk_pi(&fs, res);
    let infos: Vec<BinderInfo> = ps.iter().map(|x| e.m.decl(x).info).collect();
    for x in &ps {
        let l = e.m.locals.get_mut(&Meta::fvar_id(x)).unwrap();
        if l.info != BinderInfo::Instance {
            l.info = BinderInfo::Implicit;
        }
    }
    let ct = e.m.mk_pi(&ps, ct);
    for (x, i) in ps.iter().zip(&infos) {
        e.m.locals.get_mut(&Meta::fvar_id(x)).unwrap().info = *i;
    }
    generalize_levels(&mut e, &[ind_ty.clone(), ct.clone()]);
    let ind_ty = e.m.instantiate(&ind_ty);
    let ct = e.m.instantiate(&ct);
    let mut used = Vec::new();
    ind_ty.level_params(&mut used);
    ct.level_params(&mut used);
    let lps: Vec<Name> = e
        .lparams
        .iter()
        .filter(|p| lparams.iter().any(|q| **q == ***p) || used.contains(p))
        .cloned()
        .collect();
    let lv: Vec<Level> = lps.iter().map(|p| Level::param(p)).collect();
    let ct = ct
        .abstract_fvars(&[Meta::fvar_id(&self_fv)])
        .instantiate1(&Expr::cnst(full.into(), lv));
    check_solved(&mut e, &ind_ty, pos)?;
    check_solved(&mut e, &ct, pos)?;
    let block = IndBlock {
        lparams: lps,
        nparams: ps.len(),
        types: vec![IndType {
            name: full.into(),
            ty: ind_ty,
            ctors: vec![(format!("{full}.{ctor_short}").into(), ct)],
        }],
    };
    Ok((block, names, defaults))
}

#[allow(clippy::too_many_arguments)]
fn projection(
    st: &State,
    s: &Name,
    lps: &[Name],
    nparams: usize,
    i: usize,
    f: &str,
    is_class: bool,
    pos: Pos,
) -> EResult<Command> {
    let mut m = Meta::new(&st.env, vec![]);
    let lv: Vec<Level> = lps.iter().map(|p| Level::param(p)).collect();
    let sd = st.env.get(s).unwrap();
    let mut t = sd.ty.instantiate_levels(&sd.lparams, &lv);
    let mut ps = Vec::new();
    for _ in 0..nparams {
        let Kind::Pi(b, d, body) = t.kind() else {
            unreachable!()
        };
        let x = m.push_local(&b.name, d.clone(), None, BinderInfo::Implicit);
        t = body.instantiate1(&x);
        ps.push(x);
    }
    let s_app = Expr::apps(Expr::cnst(s.clone(), lv.clone()), ps.iter().cloned());
    let selfv = m.push_local(
        "self",
        s_app.clone(),
        None,
        if is_class {
            BinderInfo::Instance
        } else {
            BinderInfo::Default
        },
    );
    // The field's type, with earlier fields as projections of `self`.
    let ctor: Name = match &sd.kind {
        DeclKind::Inductive { ctors, .. } => ctors[0].clone(),
        _ => unreachable!(),
    };
    let cd = st.env.get(&ctor).unwrap();
    let mut ct = cd.ty.instantiate_levels(&cd.lparams, &lv);
    for p in &ps {
        let Kind::Pi(_, _, b) = ct.kind() else {
            unreachable!()
        };
        ct = b.instantiate1(p);
    }
    let mut fty = None;
    let fields_n = match cd.kind {
        DeclKind::Ctor { nfields, .. } => nfields,
        _ => unreachable!(),
    };
    let names: Vec<String> = {
        let mut v = Vec::new();
        let mut c = ct.clone();
        for _ in 0..fields_n {
            let Kind::Pi(b, _, body) = c.kind() else {
                unreachable!()
            };
            v.push(b.name.to_string());
            c = body.clone();
        }
        v
    };
    let mut c = ct.clone();
    for (j, n) in names.iter().enumerate() {
        let Kind::Pi(_, d, body) = c.kind() else {
            unreachable!()
        };
        if j == i {
            fty = Some(d.clone());
            break;
        }
        let pj = Expr::app(
            Expr::apps(
                Expr::cnst(format!("{s}.{n}").into(), lv.clone()),
                ps.iter().cloned(),
            ),
            selfv.clone(),
        );
        c = body.instantiate1(&pj);
    }
    let fty = fty.unwrap();
    // value: λ ps self, S.casesOn ps (λ s, fty[self := s]) self (λ fields, field_i)
    let level = m.sort_level(&fty).map_err(|e| ElabError {
        pos,
        msg: e,
        auto: None,
    })?;
    let cases: Name = format!("{s}.casesOn").into();
    let cd2 = st.env.get(&cases).unwrap();
    let large = cd2.lparams.len() > lps.len();
    let mut cl = Vec::new();
    if large {
        cl.push(level);
    } else if !level.is_zero() {
        return err(
            pos,
            format!("cannot project field `{f}` of a proposition `{s}` out of `Prop`"),
        );
    }
    cl.extend(lv.iter().cloned());
    let sid = Meta::fvar_id(&selfv);
    let y = m.push_local("s", s_app.clone(), None, BinderInfo::Default);
    let motive = m.mk_lam(
        std::slice::from_ref(&y),
        fty.abstract_fvars(&[sid]).instantiate1(&y),
    );
    m.pop_locals(1);
    let mut xs = Vec::new();
    let mut c = ct.clone();
    for _ in 0..fields_n {
        let Kind::Pi(b, d, body) = c.kind() else {
            unreachable!()
        };
        let x = m.push_local(&b.name, d.clone(), None, BinderInfo::Default);
        c = body.instantiate1(&x);
        xs.push(x);
    }
    let minor = m.mk_lam(&xs, xs[i].clone());
    m.pop_locals(fields_n);
    let mut v = Expr::apps(Expr::cnst(cases, cl), ps.iter().cloned());
    v = Expr::app(v, motive);
    v = Expr::app(v, selfv.clone());
    v = Expr::app(v, minor);
    let mut binders = ps.clone();
    binders.push(selfv);
    let ty = m.mk_pi(&binders, fty);
    let val = m.mk_lam(&binders, v);
    Ok(Command::Def {
        name: format!("{s}.{f}").into(),
        lparams: lps.to_vec(),
        ty,
        value: val,
        transparency: Transparency::Abbrev,
        unfold: vec![],
    })
}

#[allow(dead_code)]
fn _mo(_: MOrigin) {}

fn fix_self_levels(e: &Expr, name: &Name, ls: &[Level]) -> Expr {
    match e.kind() {
        Kind::Const(n, _) if n == name => Expr::cnst(n.clone(), ls.to_vec()),
        Kind::App(f, a) => Expr::app(fix_self_levels(f, name, ls), fix_self_levels(a, name, ls)),
        Kind::Lam(b, t, x) => Expr::lam(
            b.clone(),
            fix_self_levels(t, name, ls),
            fix_self_levels(x, name, ls),
        ),
        Kind::Pi(b, t, x) => Expr::pi(
            b.clone(),
            fix_self_levels(t, name, ls),
            fix_self_levels(x, name, ls),
        ),
        Kind::Let(n, t, v, x) => Expr::let_(
            n.clone(),
            fix_self_levels(t, name, ls),
            fix_self_levels(v, name, ls),
            fix_self_levels(x, name, ls),
        ),
        Kind::Proj(s, i, x) => Expr::proj(s.clone(), *i, fix_self_levels(x, name, ls)),
        _ => e.clone(),
    }
}
