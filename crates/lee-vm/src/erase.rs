//! Erasure: core terms to an untyped IR. Types, type formers and proofs
//! become `Erased`; `T.casesOn` becomes `Case`; constructors become `Ctor`.

use lee_core::bignum::BigNat;
use lee_core::env::{DeclKind, Environment};
use lee_core::expr::{Binder, Kind};
use lee_core::{Expr, Name, TypeChecker};
use std::collections::HashSet;

/// Local variables are numbered; the numbers are unique within one global.
pub type Var = u64;

#[derive(Clone, Debug)]
pub enum Ir {
    Var(Var),
    Global(Name),
    Lit(BigNat),
    Erased,
    Lam(Vec<Var>, Box<Ir>),
    App(Box<Ir>, Vec<Ir>),
    Let(Var, Box<Ir>, Box<Ir>),
    /// A constructor with its fields (parameters dropped).
    Ctor(u32, Vec<Ir>),
    /// Arms in constructor order, each binding its fields.
    Case(Box<Ir>, Vec<(Vec<Var>, Ir)>),
    Panic(String),
    /// A string literal: `String.mk` of a closed list of characters.
    Str(String),
}

pub type EResult<T> = Result<T, String>;

/// Which fields of a constructor exist at run time: not types, type
/// formers or proofs (`Decidable.isTrue h` is a tag, `Fin.mk v h` is `v`).
pub fn relevant_fields(env: &Environment, ctor: &str) -> Vec<bool> {
    thread_local! {
        static CACHE: std::cell::RefCell<std::collections::HashMap<(usize, Name), Vec<bool>>> =
            Default::default();
    }
    let key = (env as *const Environment as usize, Name::from(ctor));
    if let Some(m) = CACHE.with(|c| c.borrow().get(&key).cloned()) {
        return m;
    }
    let Some(decl) = env.get(ctor) else {
        return vec![];
    };
    let DeclKind::Ctor {
        nparams, nfields, ..
    } = decl.kind
    else {
        return vec![];
    };
    let mut tc = TypeChecker::new(env, decl.lparams.clone(), vec![]);
    tc.set_fuel(u64::MAX / 2);
    let mut ty = decl.ty.clone();
    let mut mask = Vec::new();
    for i in 0..nparams + nfields {
        let Ok(t) = tc.whnf(&ty) else {
            return vec![true; nfields];
        };
        let Kind::Pi(b, d, body) = t.kind() else {
            return vec![true; nfields];
        };
        if i >= nparams {
            let irrelevant = type_like(&mut tc, d) || tc.is_prop(d).unwrap_or(false);
            mask.push(!irrelevant);
        }
        let fv = tc.push_local(b.clone(), d.clone(), None);
        ty = body.instantiate1(&fv);
    }
    CACHE.with(|c| c.borrow_mut().insert(key, mask.clone()));
    mask
}

fn type_like(tc: &mut TypeChecker, ty: &Expr) -> bool {
    let Ok(mut t) = tc.whnf(ty) else {
        return false;
    };
    loop {
        match t.kind() {
            Kind::Sort(_) => return true,
            Kind::Pi(b, d, body) => {
                let fv = tc.push_local(b.clone(), d.clone(), None);
                let next = body.instantiate1(&fv);
                match tc.whnf(&next) {
                    Ok(n) => t = n,
                    Err(_) => return false,
                }
            }
            _ => return false,
        }
    }
}

/// A type whose values are their one relevant field at run time: a
/// non-recursive inductive type with one constructor, one relevant field
/// and no indices (`Char`, `UInt8`…`UInt64`, `Float`, `Fin n`, `Subtype`,
/// newtypes). Its constructor is the identity and a `case` on it a `let`.
/// `String`, `Array` and `FloatArray` have their own run-time form.
pub fn unboxed(env: &Environment, ind: &str) -> bool {
    if matches!(ind, "String" | "Array" | "FloatArray") {
        return false;
    }
    match env.get(ind).map(|d| &d.kind) {
        Some(DeclKind::Inductive {
            nindices: 0,
            ctors,
            is_rec: false,
            ..
        }) if ctors.len() == 1 => {
            relevant_fields(env, &ctors[0])
                .iter()
                .filter(|r| **r)
                .count()
                == 1
        }
        _ => false,
    }
}

/// The conversions of a float array from and to its `Array Float`.
const FA_OF: &str = "FloatArray.ofArray";
const FA_TO: &str = "FloatArray.toArray";

/// Binds the variables of dropped fields to `Erased` where `body` uses them.
fn bind_erased(ids: &[Var], mask: &[bool], body: Ir) -> Ir {
    let mut b = body;
    for (id, keep) in ids.iter().zip(mask) {
        if !keep && mentions(&b, *id) {
            b = Ir::Let(*id, Box::new(Ir::Erased), Box::new(b));
        }
    }
    b
}

fn mentions(ir: &Ir, v: Var) -> bool {
    match ir {
        Ir::Var(w) => *w == v,
        Ir::Lam(_, b) => mentions(b, v),
        Ir::App(f, a) => mentions(f, v) || a.iter().any(|x| mentions(x, v)),
        Ir::Let(_, x, b) => mentions(x, v) || mentions(b, v),
        Ir::Ctor(_, fs) => fs.iter().any(|x| mentions(x, v)),
        Ir::Case(s, arms) => mentions(s, v) || arms.iter().any(|(_, b)| mentions(b, v)),
        _ => false,
    }
}

fn keep_relevant<T>(xs: Vec<T>, mask: &[bool]) -> Vec<T> {
    xs.into_iter()
        .zip(mask.iter().chain(std::iter::repeat(&true)))
        .filter(|(_, k)| **k)
        .map(|(x, _)| x)
        .collect()
}

pub struct Eraser<'a> {
    env: &'a Environment,
    tc: TypeChecker<'a>,
    /// Fresh variables not known to the type checker.
    fresh: Var,
    inline: &'a HashSet<Name>,
}

fn fvar_id(e: &Expr) -> Var {
    match e.kind() {
        Kind::FVar(id) => *id,
        _ => unreachable!("not a free variable"),
    }
}

impl<'a> Eraser<'a> {
    pub fn new(env: &'a Environment, lparams: Vec<Name>, inline: &'a HashSet<Name>) -> Self {
        let mut tc = TypeChecker::new(env, lparams, vec![]);
        tc.set_fuel(u64::MAX / 2);
        Eraser {
            env,
            tc,
            fresh: 1 << 48,
            inline,
        }
    }

    pub fn set_unfold(&mut self, unfold: Vec<Name>) {
        self.tc.set_unfold(unfold);
    }

    pub fn fresh(&mut self) -> Var {
        self.fresh += 1;
        self.fresh
    }

    fn kerr<T>(&self, r: Result<T, lee_core::KernelError>) -> EResult<T> {
        r.map_err(|e| format!("erasure: {}", e.msg))
    }

    fn infer(&mut self, e: &Expr) -> EResult<Expr> {
        let r = self.tc.infer(e);
        self.kerr(r)
    }

    fn whnf(&mut self, e: &Expr) -> EResult<Expr> {
        let r = self.tc.whnf(e);
        self.kerr(r)
    }

    fn push(&mut self, b: &Binder, ty: &Expr, val: Option<Expr>) -> Expr {
        self.tc.push_local(b.clone(), ty.clone(), val)
    }

    /// Values of this type are types or type formers.
    fn is_type_like(&mut self, ty: &Expr) -> EResult<bool> {
        let mut t = self.whnf(ty)?;
        loop {
            match t.kind() {
                Kind::Sort(_) => return Ok(true),
                Kind::Pi(b, d, body) => {
                    let fv = self.push(b, d, None);
                    let next = body.instantiate1(&fv);
                    t = self.whnf(&next)?;
                }
                _ => return Ok(false),
            }
        }
    }

    /// A type, a type former or a proof: nothing to compute.
    pub fn irrelevant(&mut self, e: &Expr) -> EResult<bool> {
        let ty = self.infer(e)?;
        if self.is_type_like(&ty)? {
            return Ok(true);
        }
        let r = self.tc.is_prop(&ty);
        self.kerr(r)
    }

    pub fn erase_arg(&mut self, e: &Expr) -> EResult<Ir> {
        if self.irrelevant(e)? {
            Ok(Ir::Erased)
        } else {
            self.erase(e)
        }
    }

    /// Erases a term already known to be relevant.
    pub fn erase(&mut self, e: &Expr) -> EResult<Ir> {
        match e.kind() {
            Kind::FVar(id) => Ok(Ir::Var(*id)),
            Kind::Sort(_) | Kind::Pi(..) => Ok(Ir::Erased),
            Kind::Nat(n) => Ok(Ir::Lit((**n).clone())),
            Kind::Lam(..) => {
                let mut ids = Vec::new();
                let mut cur = e.clone();
                while let Kind::Lam(b, t, body) = cur.kind() {
                    let fv = self.push(b, t, None);
                    ids.push(fvar_id(&fv));
                    cur = body.instantiate1(&fv);
                }
                let body = self.erase(&cur)?;
                Ok(Ir::Lam(ids, Box::new(body)))
            }
            Kind::Let(n, t, v, body) => {
                let vi = self.erase_arg(v)?;
                let fv = self.push(&Binder::named(n.clone()), t, Some(v.clone()));
                let b = self.erase(&body.instantiate1(&fv))?;
                Ok(Ir::Let(fvar_id(&fv), Box::new(vi), Box::new(b)))
            }
            Kind::App(..) | Kind::Const(..) => self.erase_app(e),
            Kind::BVar(_) => Err("erasure: a loose bound variable".into()),
            Kind::MVar(_) => Err("erasure: a metavariable".into()),
            Kind::Proj(s, i, _) => Err(format!(
                "erasure: the projection `{s}.{i}` (from imported Lean code) cannot run yet"
            )),
        }
    }

    fn args(&mut self, args: &[Expr]) -> EResult<Vec<Ir>> {
        args.iter().map(|a| self.erase_arg(a)).collect()
    }

    /// `fun xs => e xs` with `k` more arguments, then erased.
    fn eta(&mut self, e: &Expr, k: usize) -> EResult<Ir> {
        let (ids, body) = self.open(e, k, false)?;
        let b = self.erase(&body)?;
        Ok(Ir::Lam(ids, Box::new(b)))
    }

    /// Applies `e` to `k` new locals, entering lambdas when `e` is one.
    fn open(&mut self, e: &Expr, k: usize, enter: bool) -> EResult<(Vec<Var>, Expr)> {
        let mut ids = Vec::new();
        let mut cur = e.clone();
        for _ in 0..k {
            if enter {
                if let Kind::Lam(b, t, body) = cur.kind() {
                    let fv = self.push(b, t, None);
                    ids.push(fvar_id(&fv));
                    cur = body.instantiate1(&fv);
                    continue;
                }
            }
            let ty = self.infer(&cur)?;
            let ty = self.whnf(&ty)?;
            let Kind::Pi(b, d, _) = ty.kind() else {
                return Err("erasure: expected a function".into());
            };
            let fv = self.push(b, d, None);
            ids.push(fvar_id(&fv));
            cur = Expr::app(cur, fv);
        }
        Ok((ids, cur))
    }

    fn erase_app(&mut self, e: &Expr) -> EResult<Ir> {
        let (h, args) = e.unfold_apps();
        let Kind::Const(c, _) = h.kind() else {
            let f = self.erase(&h)?;
            let a = self.args(&args)?;
            return Ok(if a.is_empty() {
                f
            } else {
                Ir::App(Box::new(f), a)
            });
        };
        if &**c == "String.mk" && args.len() == 1 {
            if let Some(s) = lit_string(&args[0]) {
                return Ok(Ir::Str(s));
            }
            // Strings are not constructor values at run time: the native
            // runtime's string primitives need the primitive's result.
            if self.env.get("String.ofList").is_some() {
                let a = self.args(&args)?;
                return Ok(Ir::App(Box::new(Ir::Global("String.ofList".into())), a));
            }
        }
        // A float array is not a constructor value at run time (native
        // code stores doubles): its constructor and its cases convert.
        if &**c == "FloatArray.mk" && args.len() == 1 && self.env.get(FA_OF).is_some() {
            let a = self.args(&args)?;
            return Ok(Ir::App(Box::new(Ir::Global(FA_OF.into())), a));
        }
        let Some(decl) = self.env.get(c) else {
            return Err(format!("erasure: unknown constant `{c}`"));
        };
        // `@[macro_inline]`: substitute the arguments into the body.
        if self.inline.contains(c) {
            if let (DeclKind::Def { value, .. }, Kind::Const(_, ls)) = (&decl.kind, h.kind()) {
                let mut nlams = 0;
                let mut v = value.clone();
                while let Kind::Lam(_, _, b) = v.kind() {
                    nlams += 1;
                    v = b.clone();
                }
                if args.len() >= nlams {
                    let body = value.instantiate_levels(&decl.lparams, ls);
                    let mut cur = body;
                    let mut i = 0;
                    while let Kind::Lam(_, _, b) = cur.kind() {
                        cur = b.instantiate1(&args[i]);
                        i += 1;
                    }
                    let e2 = Expr::apps(cur, args[nlams..].iter().cloned());
                    return self.erase(&e2);
                }
            }
        }
        match &decl.kind {
            DeclKind::Ctor {
                induct,
                idx,
                nparams,
                nfields,
            } => {
                let need = nparams + nfields;
                if args.len() < need {
                    return self.eta(e, need - args.len());
                }
                let fields = self.args(&args[*nparams..])?;
                if &**c == "Nat.zero" {
                    return Ok(Ir::Lit(BigNat::zero()));
                }
                if &**c == "Nat.succ" {
                    return Ok(Ir::App(Box::new(Ir::Global(c.clone())), fields));
                }
                let mask = relevant_fields(self.env, c);
                let mut fields = keep_relevant(fields, &mask);
                if unboxed(self.env, induct) {
                    return Ok(fields.pop().unwrap());
                }
                Ok(Ir::Ctor(*idx as u32, fields))
            }
            DeclKind::Inductive { .. } | DeclKind::Theorem { .. } => Ok(Ir::Erased),
            DeclKind::Def { .. } if c.ends_with(".casesOn") => {
                let ind = &c[..c.len() - ".casesOn".len()];
                match self.env.get(ind).map(|d| d.kind.clone()) {
                    Some(DeclKind::Inductive {
                        nparams,
                        nindices,
                        ctors,
                        ..
                    }) => {
                        let unbox = unboxed(self.env, ind);
                        self.erase_cases(e, &args, nparams, nindices, &ctors, unbox)
                    }
                    _ => self.plain_app(c, &args),
                }
            }
            _ => self.plain_app(c, &args),
        }
    }

    fn plain_app(&mut self, c: &Name, args: &[Expr]) -> EResult<Ir> {
        let a = self.args(args)?;
        let g = Ir::Global(c.clone());
        Ok(if a.is_empty() {
            g
        } else {
            Ir::App(Box::new(g), a)
        })
    }

    fn erase_cases(
        &mut self,
        e: &Expr,
        args: &[Expr],
        nparams: usize,
        nindices: usize,
        ctors: &[Name],
        unbox: bool,
    ) -> EResult<Ir> {
        let n = nparams + 1 + nindices + 1 + ctors.len();
        if args.len() < n {
            return self.eta(e, n - args.len());
        }
        let mut major = self.erase_arg(&args[nparams + 1 + nindices])?;
        let mut unbox = unbox;
        if ctors.len() == 1 && &*ctors[0] == "FloatArray.mk" && self.env.get(FA_TO).is_some() {
            major = Ir::App(Box::new(Ir::Global(FA_TO.into())), vec![major]);
            unbox = true;
        }
        let mut arms = Vec::new();
        for (k, ctor) in ctors.iter().enumerate() {
            let nf = match self.env.get(ctor).map(|d| &d.kind) {
                Some(DeclKind::Ctor { nfields, .. }) => *nfields,
                _ => return Err(format!("erasure: `{ctor}` is not a constructor")),
            };
            let minor = &args[nparams + 2 + nindices + k];
            let (ids, body) = self.open(minor, nf, true)?;
            let mask = relevant_fields(self.env, ctor);
            let b = bind_erased(&ids, &mask, self.erase(&body)?);
            arms.push((keep_relevant(ids, &mask), b));
        }
        let case = if unbox {
            let (mut ids, body) = arms.pop().unwrap();
            Ir::Let(ids.pop().unwrap(), Box::new(major), Box::new(body))
        } else {
            Ir::Case(Box::new(major), arms)
        };
        let extra = self.args(&args[n..])?;
        Ok(if extra.is_empty() {
            case
        } else {
            Ir::App(Box::new(case), extra)
        })
    }

    /// The runtime form of `T.rec`: a case on the major premise whose arms
    /// apply the recursor's rules.
    pub fn erase_rec(&mut self, rec: &Name) -> EResult<Ir> {
        let decl = self.env.get(rec).ok_or("erasure: unknown recursor")?;
        let DeclKind::Rec {
            all,
            nparams,
            nmotives,
            nminors,
            nindices,
            rules,
            ..
        } = &decl.kind
        else {
            return Err(format!("erasure: `{rec}` is not a recursor"));
        };
        // One arm per rule; the rules are in constructor order, also for
        // the recursor of a nested occurrence (`T.rec_1`).
        let nleading = nparams + nmotives + nminors;
        let params: Vec<Var> = (0..nleading + nindices + 1).map(|_| self.fresh()).collect();
        let major = *params.last().unwrap();
        let mut arms = Vec::new();
        for rule in rules.iter() {
            let fields: Vec<Var> = (0..rule.nfields).map(|_| self.fresh()).collect();
            let rhs = self.erase(&rule.rhs)?;
            let mask = relevant_fields(self.env, &rule.ctor);
            let mut a: Vec<Ir> = params[..nleading].iter().map(|v| Ir::Var(*v)).collect();
            a.extend(
                fields
                    .iter()
                    .zip(mask.iter().chain(std::iter::repeat(&true)))
                    .map(|(v, keep)| if *keep { Ir::Var(*v) } else { Ir::Erased }),
            );
            arms.push((keep_relevant(fields, &mask), Ir::App(Box::new(rhs), a)));
        }
        let body = match all.first() {
            Some(ind)
                if &**ind == "FloatArray" && arms.len() == 1 && self.env.get(FA_TO).is_some() =>
            {
                let (mut fields, rhs) = arms.pop().unwrap();
                Ir::Let(
                    fields.pop().unwrap(),
                    Box::new(Ir::App(
                        Box::new(Ir::Global(FA_TO.into())),
                        vec![Ir::Var(major)],
                    )),
                    Box::new(rhs),
                )
            }
            Some(ind) if unboxed(self.env, ind) && arms.len() == 1 => {
                let (mut fields, rhs) = arms.pop().unwrap();
                Ir::Let(
                    fields.pop().unwrap(),
                    Box::new(Ir::Var(major)),
                    Box::new(rhs),
                )
            }
            _ => Ir::Case(Box::new(Ir::Var(major)), arms),
        };
        Ok(Ir::Lam(params, Box::new(body)))
    }
}

/// The characters of a closed `List Char` literal.
fn lit_string(e: &Expr) -> Option<String> {
    let mut out = String::new();
    let mut cur = e.clone();
    loop {
        let (h, args) = cur.unfold_apps();
        match h.const_name().map(|n| &**n) {
            Some("List.nil") if args.len() == 1 => return Some(out),
            Some("List.cons") if args.len() == 3 => {
                let (ch, cargs) = args[1].unfold_apps();
                if ch.const_name().map(|n| &**n) != Some("Char.mk") || cargs.len() != 1 {
                    return None;
                }
                let Kind::Nat(n) = cargs[0].kind() else {
                    return None;
                };
                out.push(char::from_u32(u32::try_from(n.to_u64()?).ok()?)?);
                cur = args[2].clone();
            }
            _ => return None,
        }
    }
}
