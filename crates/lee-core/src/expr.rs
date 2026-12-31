//! Core terms.
//!
//! Bound variables are de Bruijn indices (`BVar`). While checking, the kernel
//! opens binders by replacing the bound variable with a fresh free variable
//! (`FVar`), whose type it keeps in a local context: the locally nameless
//! style of Lean's kernel.

use crate::bignum::BigNat;
use crate::level::{Level, Name};
use std::fmt;
use std::rc::Rc;

/// How many times a bound value may be used at run time (QTT).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Mult {
    /// Erased: exists only at compile time.
    Zero,
    /// Linear: used exactly once.
    One,
    /// Unrestricted.
    Many,
}

/// How the elaborator fills in an argument. The kernel ignores it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BinderInfo {
    Default,
    Implicit,
    Instance,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Binder {
    pub name: Name,
    pub mult: Mult,
    pub info: BinderInfo,
}

impl Binder {
    pub fn new(name: &str) -> Binder {
        Binder {
            name: name.into(),
            mult: Mult::Many,
            info: BinderInfo::Default,
        }
    }
    pub fn named(name: Name) -> Binder {
        Binder {
            name,
            mult: Mult::Many,
            info: BinderInfo::Default,
        }
    }
}

#[derive(PartialEq, Eq)]
pub enum Kind {
    BVar(u32),
    FVar(u64),
    Sort(Level),
    Const(Name, Rc<[Level]>),
    App(Expr, Expr),
    Lam(Binder, Expr, Expr),
    Pi(Binder, Expr, Expr),
    Let(Name, Expr, Expr, Expr),
    Nat(Rc<BigNat>),
    /// `proj S i e`: field `i` (from 0) of `e`, a value of the
    /// structure-like inductive type `S` (one constructor, no indices, not
    /// recursive). Lean's kernel has it; Lee's elaborator does not make it.
    Proj(Name, u32, Expr),
    /// A metavariable: only the elaborator makes these, and the kernel refuses them.
    MVar(u64),
}

struct Node {
    kind: Kind,
    /// One more than the largest loose bound variable; 0 if closed.
    bvar_range: u32,
    has_fvar: bool,
    has_level_param: bool,
    /// Contains a term or level metavariable.
    has_mvar: bool,
    /// A structural hash, computed once from the children's: hashing a
    /// term with much sharing must not walk it as a tree.
    hash: u64,
}

#[derive(Clone)]
pub struct Expr(Rc<Node>);

impl PartialEq for Expr {
    fn eq(&self, o: &Expr) -> bool {
        Rc::ptr_eq(&self.0, &o.0) || (self.0.hash == o.0.hash && self.0.kind == o.0.kind)
    }
}
impl Eq for Expr {}

impl std::hash::Hash for Expr {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(self.0.hash)
    }
}

fn kind_hash(kind: &Kind) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = crate::fxhash::FxHasher::default();
    match kind {
        Kind::BVar(i) => (0u8, i).hash(&mut h),
        Kind::FVar(i) => (1u8, i).hash(&mut h),
        Kind::Sort(l) => (2u8, l).hash(&mut h),
        Kind::Const(n, ls) => (3u8, n, ls).hash(&mut h),
        Kind::App(f, a) => (4u8, f.0.hash, a.0.hash).hash(&mut h),
        Kind::Lam(b, t, e) => (5u8, b, t.0.hash, e.0.hash).hash(&mut h),
        Kind::Pi(b, t, e) => (6u8, b, t.0.hash, e.0.hash).hash(&mut h),
        Kind::Let(n, t, v, e) => (7u8, n, t.0.hash, v.0.hash, e.0.hash).hash(&mut h),
        Kind::Nat(n) => (8u8, n).hash(&mut h),
        Kind::Proj(s, i, e) => (10u8, s, i, e.0.hash).hash(&mut h),
        Kind::MVar(i) => (9u8, i).hash(&mut h),
    }
    h.finish()
}

fn level_has_param(l: &Level) -> bool {
    match l {
        Level::Zero => false,
        Level::Param(_) => true,
        Level::Succ(a) => level_has_param(a),
        Level::Max(a, b) | Level::IMax(a, b) => level_has_param(a) || level_has_param(b),
        Level::MVar(_) => false,
    }
}

impl Expr {
    fn mk(kind: Kind) -> Expr {
        let (bvar_range, has_fvar, has_level_param, has_mvar) = match &kind {
            Kind::BVar(i) => (
                i.checked_add(1).expect("de Bruijn index overflow"),
                false,
                false,
                false,
            ),
            Kind::FVar(_) => (0, true, false, false),
            Kind::MVar(_) => (0, false, false, true),
            Kind::Sort(l) => (0, false, level_has_param(l), l.has_mvar()),
            Kind::Const(_, ls) => (
                0,
                false,
                ls.iter().any(level_has_param),
                ls.iter().any(Level::has_mvar),
            ),
            Kind::App(f, a) => (
                f.bvar_range().max(a.bvar_range()),
                f.has_fvar() || a.has_fvar(),
                f.0.has_level_param || a.0.has_level_param,
                f.0.has_mvar || a.0.has_mvar,
            ),
            Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => (
                t.bvar_range().max(b.bvar_range().saturating_sub(1)),
                t.has_fvar() || b.has_fvar(),
                t.0.has_level_param || b.0.has_level_param,
                t.0.has_mvar || b.0.has_mvar,
            ),
            Kind::Let(_, t, v, b) => (
                t.bvar_range()
                    .max(v.bvar_range())
                    .max(b.bvar_range().saturating_sub(1)),
                t.has_fvar() || v.has_fvar() || b.has_fvar(),
                t.0.has_level_param || v.0.has_level_param || b.0.has_level_param,
                t.0.has_mvar || v.0.has_mvar || b.0.has_mvar,
            ),
            Kind::Nat(_) => (0, false, false, false),
            Kind::Proj(_, _, e) => (
                e.bvar_range(),
                e.has_fvar(),
                e.0.has_level_param,
                e.0.has_mvar,
            ),
        };
        let hash = kind_hash(&kind);
        Expr(Rc::new(Node {
            kind,
            bvar_range,
            has_fvar,
            has_level_param,
            has_mvar,
            hash,
        }))
    }

    pub fn has_mvar(&self) -> bool {
        self.0.has_mvar
    }
    pub fn mvar(id: u64) -> Expr {
        Expr::mk(Kind::MVar(id))
    }

    pub fn kind(&self) -> &Kind {
        &self.0.kind
    }
    pub fn bvar_range(&self) -> u32 {
        self.0.bvar_range
    }
    pub fn has_fvar(&self) -> bool {
        self.0.has_fvar
    }
    pub fn is_closed(&self) -> bool {
        self.0.bvar_range == 0
    }
    pub fn ptr_eq(&self, o: &Expr) -> bool {
        Rc::ptr_eq(&self.0, &o.0)
    }

    pub fn bvar(i: u32) -> Expr {
        Expr::mk(Kind::BVar(i))
    }
    pub fn fvar(id: u64) -> Expr {
        Expr::mk(Kind::FVar(id))
    }
    pub fn sort(l: Level) -> Expr {
        Expr::mk(Kind::Sort(l))
    }
    pub fn prop() -> Expr {
        Expr::sort(Level::Zero)
    }
    pub fn cnst(n: Name, ls: Vec<Level>) -> Expr {
        Expr::mk(Kind::Const(n, ls.into()))
    }
    pub fn app(f: Expr, a: Expr) -> Expr {
        Expr::mk(Kind::App(f, a))
    }
    pub fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
        args.into_iter().fold(f, Expr::app)
    }
    pub fn lam(b: Binder, t: Expr, body: Expr) -> Expr {
        Expr::mk(Kind::Lam(b, t, body))
    }
    pub fn pi(b: Binder, t: Expr, body: Expr) -> Expr {
        Expr::mk(Kind::Pi(b, t, body))
    }
    pub fn let_(n: Name, t: Expr, v: Expr, body: Expr) -> Expr {
        Expr::mk(Kind::Let(n, t, v, body))
    }
    pub fn proj(s: Name, i: u32, e: Expr) -> Expr {
        Expr::mk(Kind::Proj(s, i, e))
    }
    pub fn nat(n: BigNat) -> Expr {
        Expr::mk(Kind::Nat(Rc::new(n)))
    }
    pub fn nat_u64(n: u64) -> Expr {
        Expr::nat(BigNat::from_u64(n))
    }

    /// Splits `f a1 ... an` into `f` and `[a1, ..., an]`.
    pub fn unfold_apps(&self) -> (Expr, Vec<Expr>) {
        let mut args = Vec::new();
        let mut cur = self.clone();
        while let Kind::App(f, a) = cur.kind() {
            args.push(a.clone());
            let f = f.clone();
            cur = f;
        }
        args.reverse();
        (cur, args)
    }

    pub fn head(&self) -> &Expr {
        let mut cur = self;
        while let Kind::App(f, _) = cur.kind() {
            cur = f;
        }
        cur
    }

    pub fn const_name(&self) -> Option<&Name> {
        match self.kind() {
            Kind::Const(n, _) => Some(n),
            _ => None,
        }
    }

    /// Replaces loose bound variable `i + k` (for `i < vals.len()`) under `k`
    /// binders with `vals[vals.len() - 1 - i]`, and lowers the loose variables
    /// above them. `vals` must be closed (no loose bound variables).
    pub fn instantiate(&self, vals: &[Expr]) -> Expr {
        if vals.is_empty() || self.is_closed() {
            return self.clone();
        }
        debug_assert!(vals.iter().all(Expr::is_closed));
        self.inst_at(0, vals)
    }

    fn inst_at(&self, k: u32, vals: &[Expr]) -> Expr {
        if self.bvar_range() <= k {
            return self.clone();
        }
        let n = vals.len() as u32;
        match self.kind() {
            Kind::BVar(i) => {
                let i = *i;
                if i < k {
                    self.clone()
                } else if i - k < n {
                    vals[(n - 1 - (i - k)) as usize].clone()
                } else {
                    Expr::bvar(i - n)
                }
            }
            Kind::App(f, a) => Expr::app(f.inst_at(k, vals), a.inst_at(k, vals)),
            Kind::Lam(b, t, body) => {
                Expr::lam(b.clone(), t.inst_at(k, vals), body.inst_at(k + 1, vals))
            }
            Kind::Pi(b, t, body) => {
                Expr::pi(b.clone(), t.inst_at(k, vals), body.inst_at(k + 1, vals))
            }
            Kind::Let(x, t, v, body) => Expr::let_(
                x.clone(),
                t.inst_at(k, vals),
                v.inst_at(k, vals),
                body.inst_at(k + 1, vals),
            ),
            Kind::Proj(s, i, e) => Expr::proj(s.clone(), *i, e.inst_at(k, vals)),
            Kind::FVar(_) | Kind::MVar(_) | Kind::Sort(_) | Kind::Const(..) | Kind::Nat(_) => {
                self.clone()
            }
        }
    }

    /// Instantiates the body of a binder with one closed value.
    pub fn instantiate1(&self, v: &Expr) -> Expr {
        self.instantiate(std::slice::from_ref(v))
    }

    /// Replaces the free variables `fvars[i]` with bound variables, so that
    /// the last of them becomes `BVar(0)`: the inverse of instantiating with
    /// `fvars` as values.
    pub fn abstract_fvars(&self, fvars: &[u64]) -> Expr {
        if fvars.is_empty() || !self.has_fvar() {
            return self.clone();
        }
        self.abs_at(0, fvars)
    }

    fn abs_at(&self, k: u32, fvars: &[u64]) -> Expr {
        if !self.has_fvar() {
            return self.clone();
        }
        match self.kind() {
            Kind::FVar(id) => match fvars.iter().rposition(|f| f == id) {
                Some(pos) => Expr::bvar(k + (fvars.len() - 1 - pos) as u32),
                None => self.clone(),
            },
            Kind::App(f, a) => Expr::app(f.abs_at(k, fvars), a.abs_at(k, fvars)),
            Kind::Lam(b, t, body) => {
                Expr::lam(b.clone(), t.abs_at(k, fvars), body.abs_at(k + 1, fvars))
            }
            Kind::Pi(b, t, body) => {
                Expr::pi(b.clone(), t.abs_at(k, fvars), body.abs_at(k + 1, fvars))
            }
            Kind::Let(x, t, v, body) => Expr::let_(
                x.clone(),
                t.abs_at(k, fvars),
                v.abs_at(k, fvars),
                body.abs_at(k + 1, fvars),
            ),
            Kind::Proj(s, i, e) => Expr::proj(s.clone(), *i, e.abs_at(k, fvars)),
            _ => self.clone(),
        }
    }

    pub fn instantiate_levels(&self, ps: &[Name], ls: &[Level]) -> Expr {
        if ps.is_empty() || !self.0.has_level_param {
            return self.clone();
        }
        // `f.{u, v}` inside `f`'s own value: nothing changes.
        if ps.len() == ls.len()
            && ps
                .iter()
                .zip(ls)
                .all(|(p, l)| matches!(l, Level::Param(q) if q == p))
        {
            return self.clone();
        }
        self.inst_levels(ps, ls)
    }

    fn inst_levels(&self, ps: &[Name], ls: &[Level]) -> Expr {
        if !self.0.has_level_param {
            return self.clone();
        }
        match self.kind() {
            Kind::Sort(l) => Expr::sort(l.instantiate(ps, ls)),
            Kind::Const(n, us) => Expr::cnst(
                n.clone(),
                us.iter().map(|u| u.instantiate(ps, ls)).collect(),
            ),
            Kind::App(f, a) => Expr::app(f.inst_levels(ps, ls), a.inst_levels(ps, ls)),
            Kind::Lam(b, t, body) => {
                Expr::lam(b.clone(), t.inst_levels(ps, ls), body.inst_levels(ps, ls))
            }
            Kind::Pi(b, t, body) => {
                Expr::pi(b.clone(), t.inst_levels(ps, ls), body.inst_levels(ps, ls))
            }
            Kind::Let(x, t, v, body) => Expr::let_(
                x.clone(),
                t.inst_levels(ps, ls),
                v.inst_levels(ps, ls),
                body.inst_levels(ps, ls),
            ),
            Kind::Proj(s, i, e) => Expr::proj(s.clone(), *i, e.inst_levels(ps, ls)),
            _ => self.clone(),
        }
    }

    /// Does the constant `n` occur in the term?
    pub fn mentions_const(&self, n: &Name) -> bool {
        match self.kind() {
            Kind::Const(m, _) => m == n,
            Kind::Proj(s, _, e) => s == n || e.mentions_const(n),
            Kind::App(f, a) => f.mentions_const(n) || a.mentions_const(n),
            Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => t.mentions_const(n) || b.mentions_const(n),
            Kind::Let(_, t, v, b) => {
                t.mentions_const(n) || v.mentions_const(n) || b.mentions_const(n)
            }
            _ => false,
        }
    }

    /// Does any of the constants occur in the term?
    pub fn mentions_any(&self, ns: &[Name]) -> bool {
        ns.iter().any(|n| self.mentions_const(n))
    }

    /// Calls `f` on each constant name in the term.
    pub fn for_each_const(&self, f: &mut dyn FnMut(&Name)) {
        match self.kind() {
            Kind::Const(m, _) => f(m),
            Kind::Proj(s, _, e) => {
                f(s);
                e.for_each_const(f)
            }
            Kind::App(a, b) => {
                a.for_each_const(f);
                b.for_each_const(f)
            }
            Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => {
                t.for_each_const(f);
                b.for_each_const(f)
            }
            Kind::Let(_, t, v, b) => {
                t.for_each_const(f);
                v.for_each_const(f);
                b.for_each_const(f)
            }
            _ => {}
        }
    }

    /// Does the free variable occur in the term?
    pub fn mentions_fvar(&self, id: u64) -> bool {
        if !self.has_fvar() {
            return false;
        }
        match self.kind() {
            Kind::FVar(i) => *i == id,
            Kind::Proj(_, _, e) => e.mentions_fvar(id),
            Kind::App(f, a) => f.mentions_fvar(id) || a.mentions_fvar(id),
            Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => t.mentions_fvar(id) || b.mentions_fvar(id),
            Kind::Let(_, t, v, b) => {
                t.mentions_fvar(id) || v.mentions_fvar(id) || b.mentions_fvar(id)
            }
            _ => false,
        }
    }

    /// Level parameters that occur in the term.
    pub fn level_params(&self, out: &mut Vec<Name>) {
        if !self.0.has_level_param {
            return;
        }
        match self.kind() {
            Kind::Sort(l) => l.params(out),
            Kind::Const(_, ls) => ls.iter().for_each(|l| l.params(out)),
            Kind::Proj(_, _, e) => e.level_params(out),
            Kind::App(f, a) => {
                f.level_params(out);
                a.level_params(out)
            }
            Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => {
                t.level_params(out);
                b.level_params(out)
            }
            Kind::Let(_, t, v, b) => {
                t.level_params(out);
                v.level_params(out);
                b.level_params(out)
            }
            _ => {}
        }
    }

    /// Number of nodes, counting shared subterms once per occurrence.
    pub fn size(&self) -> u64 {
        match self.kind() {
            Kind::App(f, a) => 1 + f.size() + a.size(),
            Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => 1 + t.size() + b.size(),
            Kind::Let(_, t, v, b) => 1 + t.size() + v.size() + b.size(),
            Kind::Proj(_, _, e) => 1 + e.size(),
            _ => 1,
        }
    }
}

impl fmt::Debug for Expr {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", crate::print::expr_to_string(self, &[]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn instantiate_and_abstract() {
        // λ x. f x y  where y = BVar(1) loose
        let body = Expr::app(
            Expr::app(Expr::cnst("f".into(), vec![]), Expr::bvar(0)),
            Expr::bvar(1),
        );
        assert_eq!(body.bvar_range(), 2);
        let lam = Expr::lam(Binder::new("x"), Expr::prop(), body.clone());
        assert_eq!(lam.bvar_range(), 1);
        let c = Expr::cnst("c".into(), vec![]);
        let inst = lam.instantiate1(&c);
        // λ x. f x c
        let want = Expr::lam(
            Binder::new("x"),
            Expr::prop(),
            Expr::app(
                Expr::app(Expr::cnst("f".into(), vec![]), Expr::bvar(0)),
                c.clone(),
            ),
        );
        assert_eq!(inst, want);
        // abstract an fvar back
        let opened = body.instantiate(&[Expr::fvar(7), Expr::fvar(8)]);
        assert_eq!(opened.abstract_fvars(&[7, 8]), body);
    }
}
