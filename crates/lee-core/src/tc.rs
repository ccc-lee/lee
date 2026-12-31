//! The type checker: inference, weak head normal form, definitional equality.

use crate::bignum::BigNat;
use crate::env::{DeclKind, Environment, Transparency};
use crate::expr::{Binder, Expr, Kind, Mult};
use crate::level::{Level, Name};
use std::collections::HashMap;
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// The input is ill-typed or malformed.
    Refused,
    /// A limit on steps was met.
    Limit,
}

#[derive(Clone, Debug)]
pub struct KernelError {
    pub kind: ErrorKind,
    pub msg: String,
}

impl fmt::Display for KernelError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.msg)
    }
}

pub type Result<T> = std::result::Result<T, KernelError>;

pub fn refuse<T>(msg: impl Into<String>) -> Result<T> {
    Err(KernelError {
        kind: ErrorKind::Refused,
        msg: msg.into(),
    })
}

#[derive(Clone)]
pub struct Local {
    pub binder: Binder,
    pub ty: Expr,
    pub val: Option<Expr>,
}

/// Names of the prelude that the kernel knows.
pub mod names {
    pub const NAT: &str = "Nat";
    pub const NAT_ZERO: &str = "Nat.zero";
    pub const NAT_SUCC: &str = "Nat.succ";
    pub const BOOL: &str = "Bool";
    pub const BOOL_TRUE: &str = "Bool.true";
    pub const BOOL_FALSE: &str = "Bool.false";
    /// Binary operations on `Nat` that the kernel computes on literals.
    pub const NAT_BINOPS: [&str; 13] = [
        "Nat.add",
        "Nat.sub",
        "Nat.mul",
        "Nat.div",
        "Nat.mod",
        "Nat.pow",
        "Nat.beq",
        "Nat.ble",
        "Nat.land",
        "Nat.lor",
        "Nat.xor",
        "Nat.shiftLeft",
        "Nat.shiftRight",
    ];
}

/// A built-in binary operation (`names::NAT_BINOPS`) on literals, as the
/// kernel computes it; `None` when the result would be too large.
pub fn nat_binop(op: &str, a: &BigNat, b: &BigNat) -> Option<Expr> {
    let bool_ = |v: bool| {
        Expr::cnst(
            if v {
                names::BOOL_TRUE
            } else {
                names::BOOL_FALSE
            }
            .into(),
            vec![],
        )
    };
    Some(match op {
        "Nat.add" => Expr::nat(a.add(b)),
        "Nat.sub" => Expr::nat(a.sub(b)),
        "Nat.mul" => Expr::nat(a.mul(b)),
        "Nat.div" => Expr::nat(a.divmod(b).0),
        "Nat.mod" => Expr::nat(a.divmod(b).1),
        "Nat.pow" => Expr::nat(a.pow(b, POW_MAX_BITS)?),
        "Nat.beq" => bool_(a == b),
        "Nat.ble" => bool_(a <= b),
        "Nat.land" => Expr::nat(a.and(b)),
        "Nat.lor" => Expr::nat(a.or(b)),
        "Nat.xor" => Expr::nat(a.xor(b)),
        "Nat.shiftLeft" => {
            let k = b
                .to_u64()
                .filter(|k| a.is_zero() || a.bits() + k <= POW_MAX_BITS)?;
            Expr::nat(a.shl(k))
        }
        "Nat.shiftRight" => match b.to_u64() {
            Some(k) => Expr::nat(a.shr(k)),
            None => Expr::nat(BigNat::zero()),
        },
        _ => return None,
    })
}

/// The result of lazy delta reduction: decided, or both sides with no more
/// definitions to unfold at the head.
enum LazyDelta {
    Done(bool),
    Pair(Expr, Expr),
}

/// The largest literal `Nat.pow` computes natively, in bits.
const POW_MAX_BITS: u64 = 1 << 24;

pub struct TypeChecker<'a> {
    pub env: &'a Environment,
    lctx: crate::fxhash::FxHashMap<u64, Local>,
    next_fvar: u64,
    /// Level parameters in scope.
    lparams: Vec<Name>,
    /// Opaque definitions that may unfold here.
    unfold: Vec<Name>,
    /// Remaining steps before the check stops with a limit.
    fuel: u64,
    /// Compute `Nat` operations on literals natively.
    pub native_nat: bool,
    infer_cache: crate::fxhash::FxHashMap<Expr, Expr>,
    /// Weak head normal forms of terms without loose bound variables. A
    /// free variable's id is never reused in one checker (`push_local`
    /// counts up and nothing leaves `lctx`), so its type and value are fixed
    /// and the form does not depend on when it was computed. Cleared when it
    /// grows large.
    whnf_cache: crate::fxhash::FxHashMap<Expr, Expr>,
    /// Values of constants instantiated at their universe arguments, keyed
    /// by the constant node (environment and unfold set are fixed for the
    /// checker's life).
    delta_cache: std::cell::RefCell<crate::fxhash::FxHashMap<Expr, Expr>>,
    /// Pairs found definitionally equal (local ids are never reused, the
    /// environment is fixed, `set_unfold` clears it): only successes, so a
    /// remembered answer is one this checker derived.
    eq_cache: std::collections::HashSet<(Expr, Expr), crate::fxhash::FxBuild>,
}

impl<'a> TypeChecker<'a> {
    pub fn new(env: &'a Environment, lparams: Vec<Name>, unfold: Vec<Name>) -> Self {
        TypeChecker {
            env,
            lctx: Default::default(),
            next_fvar: 0,
            lparams,
            unfold,
            fuel: 50_000_000,
            native_nat: true,
            infer_cache: Default::default(),
            whnf_cache: Default::default(),
            delta_cache: Default::default(),
            eq_cache: Default::default(),
        }
    }

    /// Definitions that unfold besides abbreviations.
    pub fn set_unfold(&mut self, unfold: Vec<Name>) {
        self.unfold = unfold;
        self.whnf_cache.clear();
        self.delta_cache.borrow_mut().clear();
        self.eq_cache.clear();
    }

    pub fn set_fuel(&mut self, fuel: u64) {
        self.fuel = fuel;
    }

    fn tick(&mut self) -> Result<()> {
        if self.fuel == 0 {
            return Err(KernelError {
                kind: ErrorKind::Limit,
                msg: "the step limit was met".into(),
            });
        }
        self.fuel -= 1;
        Ok(())
    }

    // ---- local context -------------------------------------------------

    pub fn push_local(&mut self, binder: Binder, ty: Expr, val: Option<Expr>) -> Expr {
        let id = self.next_fvar;
        self.next_fvar += 1;
        self.lctx.insert(id, Local { binder, ty, val });
        Expr::fvar(id)
    }

    pub fn local(&self, fv: &Expr) -> &Local {
        match fv.kind() {
            Kind::FVar(id) => &self.lctx[id],
            _ => panic!("not a free variable"),
        }
    }

    fn fvar_id(e: &Expr) -> u64 {
        match e.kind() {
            Kind::FVar(id) => *id,
            _ => panic!("not a free variable"),
        }
    }

    /// `Π fvars, body`, abstracting the free variables.
    pub fn mk_pi(&self, fvars: &[Expr], body: Expr) -> Expr {
        self.mk_binding(fvars, body, true)
    }

    /// `λ fvars, body`.
    pub fn mk_lam(&self, fvars: &[Expr], body: Expr) -> Expr {
        self.mk_binding(fvars, body, false)
    }

    fn mk_binding(&self, fvars: &[Expr], body: Expr, pi: bool) -> Expr {
        let ids: Vec<u64> = fvars.iter().map(Self::fvar_id).collect();
        let mut r = body.abstract_fvars(&ids);
        for i in (0..fvars.len()).rev() {
            let l = &self.lctx[&ids[i]];
            let ty = l.ty.abstract_fvars(&ids[..i]);
            r = if pi {
                Expr::pi(l.binder.clone(), ty, r)
            } else {
                Expr::lam(l.binder.clone(), ty, r)
            };
        }
        r
    }

    // ---- inference ----------------------------------------------------

    fn check_level(&self, l: &Level) -> Result<()> {
        if l.has_mvar() {
            return refuse("a universe metavariable reached the kernel");
        }
        let mut ps = Vec::new();
        l.params(&mut ps);
        for p in ps {
            if !self.lparams.contains(&p) {
                return refuse(format!("unknown universe parameter `{p}`"));
            }
        }
        Ok(())
    }

    /// Infers the type of a well-formed term, checking it.
    pub fn infer(&mut self, e: &Expr) -> Result<Expr> {
        if let Some(t) = self.infer_cache.get(e) {
            return Ok(t.clone());
        }
        self.tick()?;
        let t = match e.kind() {
            Kind::BVar(i) => return refuse(format!("loose bound variable #{i}")),
            Kind::MVar(_) => return refuse("a metavariable reached the kernel"),
            Kind::FVar(id) => match self.lctx.get(id) {
                Some(l) => l.ty.clone(),
                None => return refuse("unknown free variable"),
            },
            Kind::Sort(l) => {
                self.check_level(l)?;
                Expr::sort(Level::succ(l.clone()))
            }
            Kind::Const(n, ls) => {
                let Some(d) = self.env.get(n) else {
                    return refuse(format!("unknown constant `{n}`"));
                };
                if d.lparams.len() != ls.len() {
                    return refuse(format!(
                        "`{n}` takes {} universe arguments, given {}",
                        d.lparams.len(),
                        ls.len()
                    ));
                }
                for l in ls.iter() {
                    self.check_level(l)?;
                }
                d.ty.instantiate_levels(&d.lparams, ls)
            }
            Kind::App(..) => {
                let (f, args) = e.unfold_apps();
                let mut fty = self.infer(&f)?;
                let mut done = 0usize;
                for (i, a) in args.iter().enumerate() {
                    if !matches!(fty.kind(), Kind::Pi(..)) {
                        let inst = fty.instantiate(&args[done..i]);
                        fty = self.ensure_pi(&inst)?;
                        done = i;
                    }
                    let Kind::Pi(_, dom, _) = fty.kind() else {
                        unreachable!()
                    };
                    let dom = dom.instantiate(&args[done..i]);
                    let aty = self.infer(a)?;
                    if !self.is_def_eq(&aty, &dom)? {
                        return refuse(format!(
                            "argument type mismatch in application of {}:\n  argument {} has type\n    {}\n  but is expected to have type\n    {}",
                            self.show(&f),
                            self.show(a),
                            self.show(&aty),
                            self.show(&dom)
                        ));
                    }
                    let Kind::Pi(_, _, body) = fty.kind() else {
                        unreachable!()
                    };
                    fty = body.clone();
                }
                fty.instantiate(&args[done..])
            }
            Kind::Lam(..) => {
                let mut fvars = Vec::new();
                let mut cur = e.clone();
                while let Kind::Lam(b, t, body) = cur.kind() {
                    let t = t.instantiate(&fvars);
                    self.ensure_sort_of(&t)?;
                    let fv = self.push_local(b.clone(), t, None);
                    fvars.push(fv);
                    cur = body.clone();
                }
                let body = cur.instantiate(&fvars);
                let bt = self.infer(&body)?;
                self.mk_pi(&fvars, bt)
            }
            Kind::Pi(..) => {
                let mut fvars = Vec::new();
                let mut levels = Vec::new();
                let mut cur = e.clone();
                while let Kind::Pi(b, t, body) = cur.kind() {
                    let t = t.instantiate(&fvars);
                    levels.push(self.ensure_sort_of(&t)?);
                    let fv = self.push_local(b.clone(), t, None);
                    fvars.push(fv);
                    cur = body.clone();
                }
                let body = cur.instantiate(&fvars);
                let mut l = self.ensure_sort_of(&body)?;
                for dl in levels.into_iter().rev() {
                    l = Level::imax(dl, l);
                }
                Expr::sort(l)
            }
            Kind::Let(x, t, v, body) => {
                self.ensure_sort_of(t)?;
                let vt = self.infer(v)?;
                if !self.is_def_eq(&vt, t)? {
                    return refuse(format!(
                        "let `{x}`: value has type {} but is declared {}",
                        self.show(&vt),
                        self.show(t)
                    ));
                }
                let fv = self.push_local(Binder::named(x.clone()), t.clone(), Some(v.clone()));
                let bt = self.infer(&body.instantiate1(&fv))?;
                bt.abstract_fvars(&[Self::fvar_id(&fv)]).instantiate1(v)
            }
            Kind::Proj(sn, i, x) => self.infer_proj(sn, *i, x)?,
            Kind::Nat(_) => {
                if !self.env.get(names::NAT).is_some_and(|d| d.builtin) {
                    return refuse("a Nat literal needs the built-in `Nat`");
                }
                Expr::cnst(names::NAT.into(), vec![])
            }
        };
        self.infer_cache.insert(e.clone(), t.clone());
        Ok(t)
    }

    /// Checks that `t` is a type, returning its universe level.
    pub fn ensure_sort_of(&mut self, t: &Expr) -> Result<Level> {
        let s = self.infer(t)?;
        match self.whnf(&s)?.kind() {
            Kind::Sort(l) => Ok(l.clone()),
            _ => refuse(format!(
                "{} is not a type: its type is {}",
                self.show(t),
                self.show(&s)
            )),
        }
    }

    pub fn ensure_pi(&mut self, t: &Expr) -> Result<Expr> {
        let w = self.whnf(t)?;
        if matches!(w.kind(), Kind::Pi(..)) {
            Ok(w)
        } else {
            refuse(format!("expected a function type, got {}", self.show(t)))
        }
    }

    pub fn is_prop(&mut self, ty: &Expr) -> Result<bool> {
        let s = self.infer(ty)?;
        Ok(matches!(self.whnf(&s)?.kind(), Kind::Sort(l) if l.is_zero()))
    }

    // ---- reduction ------------------------------------------------------

    fn can_unfold(&self, n: &Name) -> Option<(Vec<Name>, Expr)> {
        let d = self.env.get(n)?;
        match &d.kind {
            DeclKind::Def {
                value,
                transparency,
                ..
            } if *transparency == Transparency::Abbrev
                || (*transparency == Transparency::Opaque && self.unfold.contains(n)) =>
            {
                Some((d.lparams.clone(), value.clone()))
            }
            _ => None,
        }
    }

    fn delta(&self, e: &Expr) -> Option<Expr> {
        let (head, args) = e.unfold_apps();
        let Kind::Const(n, ls) = head.kind() else {
            return None;
        };
        let (ps, v) = self.can_unfold(n)?;
        if ps.is_empty() {
            return Some(Expr::apps(v, args));
        }
        let cached = self.delta_cache.borrow().get(&head).cloned();
        let v = match cached {
            Some(v) => v,
            None => {
                let v = v.instantiate_levels(&ps, ls);
                self.delta_cache
                    .borrow_mut()
                    .insert(head.clone(), v.clone());
                v
            }
        };
        Some(Expr::apps(v, args))
    }

    /// Weak head normal form without unfolding definitions.
    pub fn whnf_core(&mut self, e: &Expr) -> Result<Expr> {
        let mut cur = e.clone();
        loop {
            self.tick()?;
            match cur.kind() {
                Kind::FVar(id) => match &self.lctx.get(id).and_then(|l| l.val.clone()) {
                    Some(v) => cur = v.clone(),
                    None => return Ok(cur),
                },
                Kind::Let(_, _, v, body) => cur = body.instantiate1(v),
                Kind::Proj(sn, i, x) => match self.reduce_proj(sn, *i, x)? {
                    Some(r) => cur = r,
                    None => return Ok(cur),
                },
                Kind::App(..) => {
                    let (head, args) = cur.unfold_apps();
                    let head_w = self.whnf_core(&head)?;
                    if let Kind::Lam(..) = head_w.kind() {
                        // Beta-reduce as many arguments as the lambdas take.
                        let mut body = head_w.clone();
                        let mut i = 0;
                        while i < args.len() {
                            if let Kind::Lam(_, _, b) = body.kind() {
                                body = b.clone();
                                i += 1;
                            } else {
                                break;
                            }
                        }
                        let vals: Vec<Expr> = args[..i].to_vec();
                        cur = Expr::apps(body.instantiate(&vals), args[i..].iter().cloned());
                        continue;
                    }
                    let app = if head_w.ptr_eq(&head) {
                        cur.clone()
                    } else {
                        Expr::apps(head_w, args)
                    };
                    match self.reduce_rec(&app)? {
                        Some(r) => cur = r,
                        None => match self.reduce_quot(&app)? {
                            Some(r) => cur = r,
                            None => return Ok(app),
                        },
                    }
                }
                _ => return Ok(cur),
            }
        }
    }

    /// Weak head normal form.
    pub fn whnf(&mut self, e: &Expr) -> Result<Expr> {
        let closed = e.bvar_range() == 0;
        if closed {
            if let Some(r) = self.whnf_cache.get(e) {
                return Ok(r.clone());
            }
        }
        let r = self.whnf_go(e)?;
        if closed {
            if self.whnf_cache.len() >= 50_000 {
                self.whnf_cache.clear();
            }
            self.whnf_cache.insert(e.clone(), r.clone());
        }
        Ok(r)
    }

    fn whnf_go(&mut self, e: &Expr) -> Result<Expr> {
        let mut cur = e.clone();
        loop {
            cur = self.whnf_core(&cur)?;
            if let Some(r) = self.reduce_nat(&cur)? {
                cur = r;
                continue;
            }
            if self.big_nat_test(&cur) {
                return Ok(cur);
            }
            match self.delta(&cur) {
                Some(r) => cur = r,
                None => return Ok(cur),
            }
        }
    }

    /// A builtin comparison, division or remainder of Nat, not on literals
    /// alone, with a literal over 2^24 in its arguments
    /// (`Nat.ble (A + 2147483648) B`): unfolding it would step through the
    /// literal one `succ` at a time, past any step limit, so whnf leaves it
    /// folded and conversion compares its arguments instead. This only
    /// makes the check give up sooner; it accepts nothing new.
    fn big_nat_test(&self, e: &Expr) -> bool {
        let (head, args) = e.unfold_apps();
        let Kind::Const(n, _) = head.kind() else {
            return false;
        };
        if !matches!(&**n, "Nat.ble" | "Nat.beq" | "Nat.mod" | "Nat.div")
            || !self.env.get(n).is_some_and(|d| d.builtin)
        {
            return false;
        }
        fn big(e: &Expr) -> bool {
            match e.kind() {
                Kind::Nat(z) => z.bits() > 24,
                Kind::App(..) => {
                    let (h, args) = e.unfold_apps();
                    big(&h) || args.iter().any(big)
                }
                _ => false,
            }
        }
        !args.iter().all(|a| matches!(a.kind(), Kind::Nat(_))) && args.iter().any(big)
    }

    /// `Nat.zero` as `0` and `Nat.succ n` as `n + 1` when `n` is a literal.
    /// `e` as a literal, through `succ` and offsets `x + k` (a loop: `x + k`
    /// unfolds to `k` nested `succ`s).
    fn as_nat_lit(&mut self, e: &Expr) -> Result<Option<BigNat>> {
        let (b, k) = self.peel(e)?;
        Ok(match b.kind() {
            Kind::Nat(n) if n.is_zero() => Some(k),
            _ => None,
        })
    }

    fn reduce_nat(&mut self, e: &Expr) -> Result<Option<Expr>> {
        if !self.native_nat {
            return Ok(None);
        }
        let (head, args) = e.unfold_apps();
        let Kind::Const(n, _) = head.kind() else {
            return Ok(None);
        };
        if args.len() != 2 || !names::NAT_BINOPS.contains(&&**n) {
            return Ok(None);
        }
        if !self.env.get(n).is_some_and(|d| d.builtin) {
            return Ok(None);
        }
        // Arithmetic arguments last: if the other is no literal, they need
        // not be normalized (`x * k + a` would evaluate `x * k` one
        // addition at a time, as deep as `k`).
        let arith = |e: &Expr| {
            e.head()
                .const_name()
                .is_some_and(|n| names::NAT_BINOPS.contains(&&**n) || &**n == "Nat.rec")
        };
        let order = if arith(&args[0]) && !arith(&args[1]) {
            [1, 0]
        } else {
            [0, 1]
        };
        let mut lits = [BigNat::zero(), BigNat::zero()];
        for i in order {
            let Some(v) = self.as_nat_lit(&args[i])? else {
                return Ok(None);
            };
            lits[i] = v;
        }
        let [a, b] = lits;
        Ok(nat_binop(n, &a, &b))
    }

    /// One step of a recursor applied to a constructor.
    /// `Quot.lift f h (Quot.mk r a) ↦ f a` and `Quot.ind p (Quot.mk r a) ↦ p a`.
    fn reduce_quot(&mut self, e: &Expr) -> Result<Option<Expr>> {
        let (head, args) = e.unfold_apps();
        let Kind::Const(n, _) = head.kind() else {
            return Ok(None);
        };
        let (major, fun) = match &**n {
            "Quot.lift" => (5, 3),
            "Quot.ind" => (4, 3),
            _ => return Ok(None),
        };
        if args.len() <= major || !matches!(self.env.get(n).map(|d| &d.kind), Some(DeclKind::Quot))
        {
            return Ok(None);
        }
        let q = self.whnf(&args[major])?;
        let (qh, qargs) = q.unfold_apps();
        if qh.const_name().map(|c| &**c) != Some("Quot.mk") || qargs.len() != 3 {
            return Ok(None);
        }
        let r = Expr::app(args[fun].clone(), qargs[2].clone());
        Ok(Some(Expr::apps(r, args[major + 1..].iter().cloned())))
    }

    fn reduce_rec(&mut self, e: &Expr) -> Result<Option<Expr>> {
        let (head, args) = e.unfold_apps();
        let Kind::Const(rn, ls) = head.kind() else {
            return Ok(None);
        };
        let Some(d) = self.env.get(rn) else {
            return Ok(None);
        };
        let DeclKind::Rec {
            nparams,
            nindices,
            nmotives,
            nminors,
            rules,
            ..
        } = &d.kind
        else {
            return Ok(None);
        };
        let major_idx = nparams + nmotives + nminors + nindices;
        if args.len() <= major_idx {
            return Ok(None);
        }
        let lparams = d.lparams.clone();
        let rules = rules.clone();
        let nprefix = nparams + nmotives + nminors;
        let mut major = self.whnf(&args[major_idx])?;
        // A literal is a constructor in disguise.
        if let Kind::Nat(n) = major.kind() {
            major = if n.is_zero() {
                Expr::cnst(names::NAT_ZERO.into(), vec![])
            } else {
                Expr::app(
                    Expr::cnst(names::NAT_SUCC.into(), vec![]),
                    Expr::nat(n.sub(&BigNat::from_u64(1))),
                )
            };
        }
        if let DeclKind::Rec { all, .. } = &d.kind {
            if is_k_like(self.env, all, &rules, *nmotives)
                && major.head().const_name() != Some(&rules[0].ctor)
            {
                if let Some(c) = self.k_ctor(&major, &all[0], &rules[0].ctor, *nparams)? {
                    major = c;
                }
            }
        }
        // Structure eta: a value of a structure type that is not a
        // constructor application is `S.mk ps (proj 0 x) … (proj n x)`, so
        // `S.rec` reduces on it (as in Lean; not for propositions, where
        // the projections may not exist).
        if let DeclKind::Rec { all, .. } = &d.kind {
            if all.len() == 1
                && rules.len() == 1
                && major.head().const_name() != Some(&rules[0].ctor)
            {
                if let Some(c) = self.eta_expand_struct(&major, &all[0])? {
                    major = c;
                }
            }
        }
        let (mhead, margs) = major.unfold_apps();
        let Kind::Const(cn, _) = mhead.kind() else {
            return Ok(None);
        };
        let Some(rule) = rules.iter().find(|r| &r.ctor == cn) else {
            return Ok(None);
        };
        let nparams = rule.ctor_nparams;
        if margs.len() != nparams + rule.nfields {
            return Ok(None);
        }
        let rhs = rule.rhs.instantiate_levels(&lparams, ls);
        let r = Expr::apps(
            Expr::apps(
                Expr::apps(rhs, args[..nprefix].iter().cloned()),
                margs[nparams..].iter().cloned(),
            ),
            args[major_idx + 1..].iter().cloned(),
        );
        Ok(Some(r))
    }

    /// K-like reduction: the major premise of a recursor of a `Prop`
    /// inductive with one constructor without fields (such as `Eq`) is
    /// replaced by that constructor when the types agree, so `Eq.rec`
    /// reduces on any proof of `a = a`.
    fn k_ctor(
        &mut self,
        major: &Expr,
        ind: &Name,
        ctor: &Name,
        nparams: usize,
    ) -> Result<Option<Expr>> {
        let mty = self.infer(major)?;
        let mty = self.whnf(&mty)?;
        let (th, targs) = mty.unfold_apps();
        let Kind::Const(tn, tls) = th.kind() else {
            return Ok(None);
        };
        if tn != ind || targs.len() < nparams {
            return Ok(None);
        }
        let c = Expr::apps(
            Expr::cnst(ctor.clone(), tls.to_vec()),
            targs[..nparams].iter().cloned(),
        );
        let cty = self.infer(&c)?;
        if self.is_def_eq(&cty, &mty)? {
            Ok(Some(c))
        } else {
            Ok(None)
        }
    }

    // ---- definitional equality -------------------------------------------

    pub fn is_def_eq(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        self.tick()?;
        if a == b {
            return Ok(true);
        }
        let key = (a.clone(), b.clone());
        if self.eq_cache.contains(&key) {
            return Ok(true);
        }
        let r = self.is_def_eq_impl(a, b)?;
        if r {
            self.eq_cache.insert(key);
        }
        Ok(r)
    }

    fn is_def_eq_impl(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        // Before `whnf_core` turns `x + k` into `succ (x + (k - 1))`.
        if let Some(r) = self.offset_def_eq(a, b)? {
            return Ok(r);
        }
        // `Nat.rec m z s k` on both sides with the same literal `k` (as in
        // `x * k` unfolded): equal arguments make them equal, without the
        // `k` iota steps.
        if self.same_nat_rec(a, b)? {
            return Ok(true);
        }
        // Proof irrelevance: two proofs of the same proposition are equal.
        let ta = self.infer(a)?;
        if self.is_prop(&ta)? {
            let tb = self.infer(b)?;
            return self.is_def_eq(&ta, &tb);
        }
        let a = self.whnf_core(a)?;
        let b = self.whnf_core(b)?;
        if a == b {
            return Ok(true);
        }
        if let Some(r) = self.quick_def_eq(&a, &b)? {
            return Ok(r);
        }
        // Lazy delta: compare applications of the same constant first, then
        // unfold and try again.
        let (a, b) = match self.lazy_delta(a, b)? {
            LazyDelta::Done(r) => return Ok(r),
            LazyDelta::Pair(a, b) => (a, b),
        };
        if let Some(r) = self.quick_def_eq(&a, &b)? {
            return Ok(r);
        }
        self.def_eq_whnf(&a, &b)
    }

    fn nat_offset(&self, e: &Expr) -> Option<(Expr, BigNat)> {
        nat_offset(e, self.has_nat_add())
    }

    /// The kernel's own `Nat.add` is there, so `Nat.add x k` is `x + k`.
    fn has_nat_add(&self) -> bool {
        self.native_nat && self.env.get("Nat.add").is_some_and(|d| d.builtin)
    }

    /// `e` as `base + k` with every offset peeled off, iteratively, and
    /// `base` in weak head normal form (a literal base is folded into `k`, so
    /// it becomes `0`).
    fn peel(&mut self, e: &Expr) -> Result<(Expr, BigNat)> {
        let mut acc = BigNat::zero();
        let mut e = e.clone();
        loop {
            self.tick()?;
            if let Some((b, k)) = self.nat_offset(&e) {
                acc = acc.add(&k);
                e = b;
                continue;
            }
            let w = self.whnf(&e)?;
            if let Some((b, k)) = self.nat_offset(&w) {
                acc = acc.add(&k);
                e = b;
                continue;
            }
            return Ok(match w.kind() {
                Kind::Nat(n) => (Expr::nat(BigNat::zero()), acc.add(n)),
                Kind::Const(n, _) if &**n == names::NAT_ZERO => (Expr::nat(BigNat::zero()), acc),
                _ => (w, acc),
            });
        }
    }

    /// `a ≡ b` when either is an offset (see `nat_offset`): peel both and
    /// cancel. `x + j ≡ y` with `j ≥ 1` and `y` a normal form that is no
    /// `succ` (zero or stuck) is false: `x + j` reduces to a `succ`.
    fn offset_def_eq(&mut self, a: &Expr, b: &Expr) -> Result<Option<bool>> {
        if self.nat_offset(a).is_none() && self.nat_offset(b).is_none() {
            return Ok(None);
        }
        let (x, j) = self.peel(a)?;
        let (y, k) = self.peel(b)?;
        if j != k {
            return Ok(Some(false));
        }
        Ok(Some(self.is_def_eq(&x, &y)?))
    }

    fn lazy_delta(&mut self, mut a: Expr, mut b: Expr) -> Result<LazyDelta> {
        loop {
            self.tick()?;
            if let Some(r) = self.reduce_nat(&a)? {
                a = self.whnf_core(&r)?;
                continue;
            }
            if let Some(r) = self.reduce_nat(&b)? {
                b = self.whnf_core(&r)?;
                continue;
            }
            if let Some(r) = self.offset_def_eq(&a, &b)? {
                return Ok(LazyDelta::Done(r));
            }
            let (ha, hb) = (
                a.head().const_name().cloned(),
                b.head().const_name().cloned(),
            );
            let ua = ha.as_ref().is_some_and(|n| self.can_unfold(n).is_some());
            let ub = hb.as_ref().is_some_and(|n| self.can_unfold(n).is_some());
            if ua && ub && ha == hb && self.same_head_args(&a, &b)? {
                return Ok(LazyDelta::Done(true));
            }
            // Keep an offset `x + k` folded while the other side unfolds
            // towards one.
            let (oa, ob) = (self.nat_offset(&a).is_some(), self.nat_offset(&b).is_some());
            let (ua, ub) = match (oa, ob) {
                (true, false) if ub => (false, true),
                (false, true) if ua => (true, false),
                _ => (ua, ub),
            };
            match (ua, ub) {
                (false, false) => return Ok(LazyDelta::Pair(a, b)),
                (true, false) => a = self.whnf_core(&self.delta(&a).unwrap())?,
                (false, true) => b = self.whnf_core(&self.delta(&b).unwrap())?,
                (true, true) => {
                    a = self.whnf_core(&self.delta(&a).unwrap())?;
                    b = self.whnf_core(&self.delta(&b).unwrap())?;
                }
            }
            if a == b {
                return Ok(LazyDelta::Done(true));
            }
        }
    }

    /// Both are `Nat.rec` applications with the same literal major premise
    /// and pairwise equal arguments.
    fn same_nat_rec(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        let (fa, xs) = a.unfold_apps();
        let (fb, ys) = b.unfold_apps();
        let is_rec = |f: &Expr| f.const_name().is_some_and(|n| &**n == "Nat.rec");
        if !is_rec(&fa) || !is_rec(&fb) || xs.len() != 4 || ys.len() != 4 {
            return Ok(false);
        }
        match (xs[3].kind(), ys[3].kind()) {
            (Kind::Nat(j), Kind::Nat(k)) if j == k => {}
            _ => return Ok(false),
        }
        self.same_head_args(a, b)
    }

    /// `f us as` and `f vs bs` with equal levels and equal arguments.
    fn same_head_args(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        let (fa, xs) = a.unfold_apps();
        let (fb, ys) = b.unfold_apps();
        let (Kind::Const(_, la), Kind::Const(_, lb)) = (fa.kind(), fb.kind()) else {
            return Ok(false);
        };
        if xs.len() != ys.len()
            || la.len() != lb.len()
            || !la.iter().zip(lb.iter()).all(|(x, y)| x.equiv(y))
        {
            return Ok(false);
        }
        // two different literals: no need to compare the costly arguments
        if xs
            .iter()
            .zip(&ys)
            .any(|(x, y)| matches!((x.kind(), y.kind()), (Kind::Nat(a), Kind::Nat(b)) if a != b))
        {
            return Ok(false);
        }
        for (x, y) in xs.iter().zip(&ys) {
            if !self.is_def_eq(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn quick_def_eq(&mut self, a: &Expr, b: &Expr) -> Result<Option<bool>> {
        match (a.kind(), b.kind()) {
            (Kind::Sort(l1), Kind::Sort(l2)) => Ok(Some(l1.equiv(l2))),
            (Kind::Lam(..), Kind::Lam(..)) | (Kind::Pi(..), Kind::Pi(..)) => {
                Ok(Some(self.def_eq_binding(a, b)?))
            }
            (Kind::Nat(x), Kind::Nat(y)) => Ok(Some(x == y)),
            _ => Ok(None),
        }
    }

    fn def_eq_binding(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        let mut fvars: Vec<Expr> = Vec::new();
        let (mut a, mut b) = (a.clone(), b.clone());
        loop {
            let rev: Vec<Expr> = fvars.to_vec();
            match (a.kind(), b.kind()) {
                (Kind::Lam(b1, t1, x), Kind::Lam(_, t2, y))
                | (Kind::Pi(b1, t1, x), Kind::Pi(_, t2, y))
                    if std::mem::discriminant(a.kind()) == std::mem::discriminant(b.kind()) =>
                {
                    if let (Kind::Pi(m1, ..), Kind::Pi(m2, ..)) = (a.kind(), b.kind()) {
                        if m1.mult != m2.mult {
                            return Ok(false);
                        }
                    }
                    let t1 = t1.instantiate(&rev);
                    let t2 = t2.instantiate(&rev);
                    if !self.is_def_eq(&t1, &t2)? {
                        return Ok(false);
                    }
                    let fv = self.push_local(b1.clone(), t1, None);
                    fvars.push(fv);
                    let (x, y) = (x.clone(), y.clone());
                    a = x;
                    b = y;
                }
                _ => {
                    let rev: Vec<Expr> = fvars.to_vec();
                    return self.is_def_eq(&a.instantiate(&rev), &b.instantiate(&rev));
                }
            }
        }
    }

    fn nat_to_ctor(e: &Expr) -> Option<Expr> {
        match e.kind() {
            Kind::Nat(n) if n.is_zero() => Some(Expr::cnst(names::NAT_ZERO.into(), vec![])),
            Kind::Nat(n) => Some(Expr::app(
                Expr::cnst(names::NAT_SUCC.into(), vec![]),
                Expr::nat(n.sub(&BigNat::from_u64(1))),
            )),
            _ => None,
        }
    }

    fn def_eq_whnf(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        // Literals against constructor forms.
        if let (Kind::Nat(_), false) = (a.kind(), matches!(b.kind(), Kind::Nat(_))) {
            if let Some(a2) = Self::nat_to_ctor(a) {
                return self.is_def_eq(&a2, b);
            }
        }
        if let (false, Kind::Nat(_)) = (matches!(a.kind(), Kind::Nat(_)), b.kind()) {
            if let Some(b2) = Self::nat_to_ctor(b) {
                return self.is_def_eq(a, &b2);
            }
        }
        match (a.kind(), b.kind()) {
            (Kind::FVar(x), Kind::FVar(y)) if x == y => return Ok(true),
            (Kind::Const(m, us), Kind::Const(n, vs)) => {
                if m == n
                    && us.len() == vs.len()
                    && us.iter().zip(vs.iter()).all(|(u, v)| u.equiv(v))
                {
                    return Ok(true);
                }
            }
            (Kind::Proj(s1, i1, x), Kind::Proj(s2, i2, y)) if s1 == s2 && i1 == i2 => {
                if self.is_def_eq(x, y)? {
                    return Ok(true);
                }
            }
            (Kind::App(..), Kind::App(..)) => {
                let (fa, xs) = a.unfold_apps();
                let (fb, ys) = b.unfold_apps();
                if xs.len() == ys.len() && self.is_def_eq(&fa, &fb)? {
                    let mut all = true;
                    for (x, y) in xs.iter().zip(&ys) {
                        if !self.is_def_eq(x, y)? {
                            all = false;
                            break;
                        }
                    }
                    if all {
                        return Ok(true);
                    }
                }
            }
            _ => {}
        }
        // Eta for structures: e = S.mk ps (proj 0 e) … (proj n e)
        if self.def_eq_eta_struct(a, b)? || self.def_eq_eta_struct(b, a)? {
            return Ok(true);
        }
        // Unit-like types: all values of a structure without fields are equal.
        if self.def_eq_unit_like(a, b)? {
            return Ok(true);
        }
        // Eta: (λ x, f x) = f
        if let (Kind::Lam(..), false) = (a.kind(), matches!(b.kind(), Kind::Lam(..))) {
            return self.def_eq_eta(a, b);
        }
        if let (false, Kind::Lam(..)) = (matches!(a.kind(), Kind::Lam(..)), b.kind()) {
            return self.def_eq_eta(b, a);
        }
        Ok(false)
    }

    /// The structure-like inductive type `s`: one constructor, no indices,
    /// not recursive, alone in its block. Returns (parameters, constructor).
    pub fn structure_like(&self, s: &str) -> Option<(usize, Name)> {
        match &self.env.get(s)?.kind {
            DeclKind::Inductive {
                all,
                nparams,
                nindices,
                ctors,
                is_rec,
            } if all.len() == 1 && *nindices == 0 && ctors.len() == 1 && !*is_rec => {
                Some((*nparams, ctors[0].clone()))
            }
            _ => None,
        }
    }

    /// The type of `proj s i x`: field `i` of the constructor's type, at
    /// the parameters of `x`'s type, with the earlier fields replaced by
    /// their projections from `x`.
    fn infer_proj(&mut self, s: &Name, i: u32, x: &Expr) -> Result<Expr> {
        let Some((nparams, ctor)) = self.structure_like(s) else {
            return refuse(format!(
                "projection from `{s}`, which is not a structure (one constructor, no indices, not recursive)"
            ));
        };
        let xt = self.infer(x)?;
        let xt = self.whnf(&xt)?;
        let (h, params) = xt.unfold_apps();
        let ls = match h.kind() {
            Kind::Const(n, ls) if n == s && params.len() == nparams => ls.clone(),
            _ => {
                return refuse(format!(
                    "projection `{s}.{i}` of a term of type {}",
                    self.show(&xt)
                ))
            }
        };
        let cd = self
            .env
            .get(&ctor)
            .expect("the constructor of a declared type");
        let mut ty = cd.ty.instantiate_levels(&cd.lparams, &ls);
        for p in &params {
            ty = self.whnf(&ty)?;
            let Kind::Pi(_, _, body) = ty.kind() else {
                return refuse("constructor type has too few parameters");
            };
            ty = body.instantiate1(p);
        }
        for j in 0..i {
            ty = self.whnf(&ty)?;
            let Kind::Pi(_, _, body) = ty.kind() else {
                return refuse(format!("`{s}` has no field {i}"));
            };
            ty = body.instantiate1(&Expr::proj(s.clone(), j, x.clone()));
        }
        ty = self.whnf(&ty)?;
        let Kind::Pi(_, field, _) = ty.kind() else {
            return refuse(format!("`{s}` has no field {i}"));
        };
        let field = field.clone();
        // A proof of a proposition yields only proofs: data cannot be
        // taken out of a proof.
        if self.is_prop(&xt)? && !self.is_prop(&field)? {
            return refuse(format!("projection `{s}.{i}` takes data out of a proof"));
        }
        Ok(field)
    }

    /// `proj s i (S.mk ps fs) ↦ fs[i]`.
    fn reduce_proj(&mut self, s: &Name, i: u32, x: &Expr) -> Result<Option<Expr>> {
        let Some((nparams, ctor)) = self.structure_like(s) else {
            return Ok(None);
        };
        let xw = self.whnf(x)?;
        let (h, args) = xw.unfold_apps();
        match h.kind() {
            Kind::Const(n, _) if *n == ctor && args.len() > nparams + i as usize => {
                Ok(Some(args[nparams + i as usize].clone()))
            }
            _ => Ok(None),
        }
    }

    /// `S.mk ps (proj S 0 x) … (proj S (n-1) x)` for `x` of the structure
    /// type `S ps`, when `S` is not a proposition.
    fn eta_expand_struct(&mut self, x: &Expr, s: &Name) -> Result<Option<Expr>> {
        let Some((nparams, ctor)) = self.structure_like(s) else {
            return Ok(None);
        };
        let Some(DeclKind::Ctor { nfields, .. }) = self.env.get(&ctor).map(|d| &d.kind) else {
            return Ok(None);
        };
        let nfields = *nfields;
        let xt = self.infer(x)?;
        let xt = self.whnf(&xt)?;
        let (h, params) = xt.unfold_apps();
        let Kind::Const(n, ls) = h.kind() else {
            return Ok(None);
        };
        if n != s || params.len() != nparams || self.is_prop(&xt)? {
            return Ok(None);
        }
        let mut args = params.clone();
        for k in 0..nfields {
            args.push(Expr::proj(s.clone(), k as u32, x.clone()));
        }
        Ok(Some(Expr::apps(Expr::cnst(ctor, ls.to_vec()), args)))
    }

    /// `e` against a constructor application `c` of a structure: equal
    /// when their types are and each field of `c` equals the projection of
    /// `e`.
    fn def_eq_eta_struct(&mut self, e: &Expr, c: &Expr) -> Result<bool> {
        let (h, args) = c.unfold_apps();
        let Kind::Const(cn, _) = h.kind() else {
            return Ok(false);
        };
        let Some(DeclKind::Ctor {
            induct,
            nparams,
            nfields,
            ..
        }) = self.env.get(cn).map(|d| &d.kind)
        else {
            return Ok(false);
        };
        let (induct, nparams, nfields) = (induct.clone(), *nparams, *nfields);
        if self.structure_like(&induct).is_none() || args.len() != nparams + nfields {
            return Ok(false);
        }
        let (te, tc) = (self.infer(e)?, self.infer(c)?);
        if !self.is_def_eq(&te, &tc)? {
            return Ok(false);
        }
        for k in 0..nfields {
            let p = Expr::proj(induct.clone(), k as u32, e.clone());
            if !self.is_def_eq(&p, &args[nparams + k])? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `a` and `b` of the same type `S ps`, where `S` is structure-like and
    /// its constructor has no fields (`Unit`, `PUnit`, `True`): equal, as
    /// in Lean's kernel. Structure eta gives the same for a variable against
    /// the constructor; this covers two variables.
    fn def_eq_unit_like(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        let ta = self.infer(a)?;
        let ta = self.whnf(&ta)?;
        let Kind::Const(s, _) = ta.head().kind() else {
            return Ok(false);
        };
        let Some((_, ctor)) = self.structure_like(s) else {
            return Ok(false);
        };
        match self.env.get(&ctor).map(|d| &d.kind) {
            Some(DeclKind::Ctor { nfields: 0, .. }) => {}
            _ => return Ok(false),
        }
        let tb = self.infer(b)?;
        self.is_def_eq(&ta, &tb)
    }

    /// `lam` against `other`, by expanding `other` to `λ x, other x`.
    fn def_eq_eta(&mut self, lam: &Expr, other: &Expr) -> Result<bool> {
        let ot = self.infer(other)?;
        let ot = self.whnf(&ot)?;
        let Kind::Pi(b, t, _) = ot.kind() else {
            return Ok(false);
        };
        let expanded = Expr::lam(
            b.clone(),
            t.clone(),
            Expr::app(other.clone(), Expr::bvar(0)),
        );
        // `other` is closed in bound variables here (we only compare opened terms).
        if !other.is_closed() {
            return Ok(false);
        }
        self.is_def_eq(lam, &expanded)
    }

    // ---- printing ---------------------------------------------------------

    pub fn show(&self, e: &Expr) -> String {
        let names: HashMap<u64, Name> = self
            .lctx
            .iter()
            .map(|(k, v)| (*k, v.binder.name.clone()))
            .collect();
        crate::print::expr_to_string_with(e, &[], &names)
    }

    pub fn lparams(&self) -> &[Name] {
        &self.lparams
    }

    /// Multiplicity is ignored by the kernel until M7.
    pub fn _mult_unused(_: Mult) {}
}

/// A recursor whose inductive is a single `Prop` type with one constructor
/// without fields.
pub fn is_k_like(
    env: &Environment,
    all: &[Name],
    rules: &[crate::env::RecRule],
    nmotives: usize,
) -> bool {
    if nmotives != 1 || all.len() != 1 || rules.len() != 1 || rules[0].nfields != 0 {
        return false;
    }
    let Some(d) = env.get(&all[0]) else {
        return false;
    };
    let mut t = d.ty.clone();
    while let Kind::Pi(_, _, b) = t.kind() {
        t = b.clone();
    }
    matches!(t.kind(), Kind::Sort(l) if l.is_zero())
}

/// `e` as `base + k` for a literal `k ≥ 1`: `Nat.succ base` (k = 1),
/// `Nat.add base k` (when `nat_add`: `Nat.add` is the builtin) or
/// `Nat.add`'s unfolded body, where `k` may also be an offset itself.
/// Comparing offsets subtracts literals instead of unfolding `Nat.add` one
/// `succ` at a time, which takes as many steps (and stack frames) as the
/// literal is large.
pub fn nat_offset(e: &Expr, nat_add: bool) -> Option<(Expr, BigNat)> {
    let (f, args) = e.unfold_apps();
    // `x + (y + n)` is `(x + y) + n`: `n` iota steps either way.
    let major = |m: &Expr, rebuild: &dyn Fn(Expr) -> Expr| match m.kind() {
        Kind::Nat(k) if !k.is_zero() => Some((rebuild(Expr::nat(BigNat::zero())), (**k).clone())),
        Kind::Nat(_) => None,
        _ => nat_offset(m, nat_add).map(|(y, n)| (rebuild(y), n)),
    };
    // `Nat.add`'s body: `Nat.rec m x (fun _ ih => Nat.succ ih) k` is
    // `x + k` (by `k` iota steps, whatever the motive).
    if f.const_name().is_some_and(|n| &**n == "Nat.rec") && args.len() == 4 {
        if let Kind::Lam(_, _, body) = args[2].kind() {
            if let Kind::Lam(_, _, body) = body.kind() {
                if let Kind::App(g, v) = body.kind() {
                    if g.const_name().is_some_and(|n| &**n == names::NAT_SUCC)
                        && matches!(v.kind(), Kind::BVar(0))
                    {
                        let rebuild = |y: Expr| {
                            if matches!(y.kind(), Kind::Nat(z) if z.is_zero()) {
                                args[1].clone()
                            } else {
                                Expr::apps(
                                    f.clone(),
                                    [args[0].clone(), args[1].clone(), args[2].clone(), y],
                                )
                            }
                        };
                        return major(&args[3], &rebuild);
                    }
                }
            }
        }
    }
    match (f.const_name().map(|n| &**n), args.len()) {
        (Some(names::NAT_SUCC), 1) => Some((args[0].clone(), BigNat::from_u64(1))),
        // only the builtin `Nat.add` (as `reduce_nat` requires)
        (Some("Nat.add"), 2) if nat_add => {
            let rebuild = |y: Expr| {
                if matches!(y.kind(), Kind::Nat(z) if z.is_zero()) {
                    args[0].clone()
                } else {
                    Expr::apps(f.clone(), [args[0].clone(), y])
                }
            };
            major(&args[1], &rebuild)
        }
        _ => None,
    }
}
