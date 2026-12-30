//! Multiplicity checking (QTT).
//!
//! A variable is *used* when it occurs in a position that survives erasure.
//! Erased positions are types, arguments to a binder of multiplicity 0,
//! arguments whose type is a type, a type family or a proposition, and the
//! parameters, motives and indices of eliminators. A variable bound with
//! multiplicity 0 must not be used; one bound with multiplicity 1 must be
//! used exactly once. An argument passed to an unrestricted binder counts
//! its variables as used many times. The branches of an eliminator (the
//! minor premises of `T.rec` and `T.casesOn`, the two arms of `ite`,
//! `dite` and `cond`) run one at a time, so their uses are joined, not
//! added.

use std::collections::HashMap;

use crate::env::DeclKind;
use crate::expr::{Binder, Expr, Kind, Mult};
use crate::level::Name;
use crate::tc::{refuse, Result, TypeChecker};

/// Uses of each local: 0, 1, or 2 for "more than once".
type Uses = HashMap<u64, u8>;

fn add(into: &mut Uses, from: Uses, many: bool) {
    for (k, v) in from {
        let v = if many && v > 0 { 2 } else { v };
        let e = into.entry(k).or_insert(0);
        *e = (*e + v).min(2);
    }
}

/// Branches: a local used the same number of times in every branch keeps
/// that count; otherwise it counts as used many times.
fn join(bs: Vec<Uses>) -> Uses {
    let mut out = Uses::new();
    let n = bs.len();
    for b in &bs {
        for k in b.keys() {
            if out.contains_key(k) {
                continue;
            }
            let counts: Vec<u8> = bs.iter().map(|x| *x.get(k).unwrap_or(&0)).collect();
            let c = if counts.iter().all(|c| *c == counts[0]) && counts.len() == n {
                counts[0]
            } else {
                2
            };
            out.insert(*k, c);
        }
    }
    out
}

/// Argument positions of an eliminator head: (erased, branches, major).
/// The major premise is consumed once, whatever its binder says.
fn positions(tc: &TypeChecker, head: &Name, nargs: usize) -> (Vec<bool>, Vec<bool>, Option<usize>) {
    let mut erased = vec![false; nargs];
    let mut branch = vec![false; nargs];
    let mark = |v: &mut Vec<bool>, from: usize, to: usize| {
        for x in v.iter_mut().take(to.min(nargs)).skip(from) {
            *x = true;
        }
    };
    if let Some(d) = tc.env.get(head) {
        if let DeclKind::Rec {
            nparams,
            nmotives,
            nminors,
            nindices,
            ..
        } = &d.kind
        {
            let (p, m, mi, ix) = (nparams, nmotives, nminors, nindices);
            mark(&mut erased, 0, p + m);
            mark(&mut branch, p + m, p + m + mi);
            mark(&mut erased, p + m + mi, p + m + mi + ix);
            return (erased, branch, Some(p + m + mi + ix));
        }
    }
    let rec_of = |suffix: &str| -> Option<(usize, usize, usize)> {
        let base = head.strip_suffix(suffix)?;
        let d = tc.env.get(&format!("{base}.rec"))?;
        match &d.kind {
            DeclKind::Rec {
                nparams,
                nmotives,
                nindices,
                ..
            } => Some((*nparams, *nmotives, *nindices)),
            _ => None,
        }
    };
    if let Some((p, _, ix)) = rec_of(".casesOn") {
        // params, motive, indices, major, minors
        mark(&mut erased, 0, p + 1 + ix);
        mark(&mut branch, p + 2 + ix, nargs);
        return (erased, branch, Some(p + 1 + ix));
    }
    for s in [".brecOn", ".below"] {
        if let Some((p, m, ix)) = rec_of(s) {
            mark(&mut erased, 0, p + m + ix);
            return (erased, branch, None);
        }
    }
    match &**head {
        // ite {α} c [h] t e, dite {α} c [h] t e, cond {α} b t e
        "ite" | "dite" | "cond" if nargs >= 2 => mark(&mut branch, nargs - 2, nargs),
        _ => {}
    }
    (erased, branch, None)
}

pub struct UsageChecker<'t, 'a> {
    tc: &'t mut TypeChecker<'a>,
    name: Name,
    erased_cache: crate::fxhash::FxHashMap<Expr, bool>,
}

impl<'t, 'a> UsageChecker<'t, 'a> {
    pub fn new(tc: &'t mut TypeChecker<'a>, name: Name) -> Self {
        UsageChecker {
            tc,
            name,
            erased_cache: Default::default(),
        }
    }

    /// Is a value of type `ty` erased: a type, a type family or a proof?
    pub fn erased_type(&mut self, ty: &Expr) -> Result<bool> {
        if let Some(b) = self.erased_cache.get(ty) {
            return Ok(*b);
        }
        let mut t = self.tc.whnf(ty)?;
        let r = loop {
            match t.kind() {
                Kind::Sort(_) => break true,
                Kind::Pi(b, d, body) => {
                    let fv = self.tc.push_local(b.clone(), d.clone(), None);
                    t = self.tc.whnf(&body.instantiate1(&fv))?;
                }
                _ => break self.tc.is_prop(ty)?,
            }
        };
        self.erased_cache.insert(ty.clone(), r);
        Ok(r)
    }

    fn verify(&self, b: &Binder, n: u8) -> Result<()> {
        match (b.mult, n) {
            (Mult::Zero, 0) | (Mult::One, 1) | (Mult::Many, _) => Ok(()),
            (Mult::Zero, _) => refuse(format!(
                "`{}`: `{}` has multiplicity 0 but is used at run time",
                self.name, b.name
            )),
            (Mult::One, 0) => refuse(format!(
                "`{}`: the linear `{}` is never used",
                self.name, b.name
            )),
            (Mult::One, _) => refuse(format!(
                "`{}`: the linear `{}` is used more than once, or passed to an unrestricted argument",
                self.name, b.name
            )),
        }
    }

    pub fn uses(&mut self, e: &Expr) -> Result<Uses> {
        match e.kind() {
            Kind::FVar(id) => Ok(Uses::from([(*id, 1)])),
            Kind::Lam(b, d, body) => {
                let fv = self.tc.push_local(b.clone(), d.clone(), None);
                let Kind::FVar(id) = fv.kind() else {
                    unreachable!()
                };
                let id = *id;
                let mut u = self.uses(&body.instantiate1(&fv))?;
                let n = u.remove(&id).unwrap_or(0);
                if !self.erased_type(d)? {
                    self.verify(b, n)?;
                }
                Ok(u)
            }
            Kind::Let(name, t, v, body) => {
                let fv =
                    self.tc
                        .push_local(Binder::named(name.clone()), t.clone(), Some(v.clone()));
                let Kind::FVar(id) = fv.kind() else {
                    unreachable!()
                };
                let id = *id;
                let mut u = self.uses(&body.instantiate1(&fv))?;
                let n = u.remove(&id).unwrap_or(0);
                if n > 0 && !self.erased_type(t)? {
                    let uv = self.uses(v)?;
                    add(&mut u, uv, n > 1);
                }
                Ok(u)
            }
            Kind::App(..) => self.app(e),
            // A projection uses the structure it reads.
            Kind::Proj(_, _, x) => self.uses(x),
            _ => Ok(Uses::new()),
        }
    }

    fn app(&mut self, e: &Expr) -> Result<Uses> {
        let (h, args) = e.unfold_apps();
        let mut u = match h.kind() {
            Kind::Const(..) => Uses::new(),
            _ => self.uses(&h)?,
        };
        let (erased, branch, major) = match h.kind() {
            Kind::Const(n, _) => positions(self.tc, n, args.len()),
            _ => (vec![false; args.len()], vec![false; args.len()], None),
        };
        let mut ft = self.tc.infer(&h)?;
        let mut branches = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let w = self.tc.whnf(&ft)?;
            let Kind::Pi(b, dom, body) = w.kind() else {
                return refuse(format!("`{}`: too many arguments", self.name));
            };
            let skip = erased[i] || b.mult == Mult::Zero || self.erased_type(dom)?;
            if !skip {
                let ua = self.uses(a)?;
                if branch[i] {
                    branches.push(ua);
                } else {
                    add(&mut u, ua, b.mult == Mult::Many && major != Some(i));
                }
            }
            ft = body.instantiate1(a);
        }
        if !branches.is_empty() {
            add(&mut u, join(branches), false);
        }
        Ok(u)
    }
}

/// Checks the multiplicities of the binders in `value`, a definition of
/// type `ty`. Types and proofs are erased entirely and not checked.
pub fn check_usage(tc: &mut TypeChecker, name: &Name, ty: &Expr, value: &Expr) -> Result<()> {
    let mut uc = UsageChecker::new(tc, name.clone());
    if uc.erased_type(ty)? {
        return Ok(());
    }
    uc.uses(value)?;
    Ok(())
}

/// Gives multiplicity 0 to the leading implicit binders of a definition that
/// its value never uses at run time, in both the type and the value. Other
/// binders, and values that do not check, are left as they are.
pub fn erase_unused_implicits(tc: &mut TypeChecker, ty: &Expr, value: &Expr) -> (Expr, Expr) {
    let mut t = ty.clone();
    let mut v = value.clone();
    let mut fvs = Vec::new();
    let mut cands = Vec::new();
    loop {
        match (t.kind(), v.kind()) {
            (Kind::Pi(pb, pd, pbody), Kind::Lam(lb, _, lbody)) => {
                let cand = lb.info != crate::expr::BinderInfo::Default
                    && lb.mult == Mult::Many
                    && pb.mult == Mult::Many;
                let fv = tc.push_local(lb.clone(), pd.clone(), None);
                let (pbody, lbody) = (pbody.instantiate1(&fv), lbody.instantiate1(&fv));
                cands.push(cand);
                fvs.push(fv);
                t = pbody;
                v = lbody;
            }
            _ => break,
        }
    }
    if !cands.iter().any(|c| *c) {
        return (ty.clone(), value.clone());
    }
    let mut uc = UsageChecker::new(tc, "".into());
    let Ok(u) = uc.uses(&v) else {
        return (ty.clone(), value.clone());
    };
    let mut zero = Vec::new();
    for (fv, c) in fvs.iter().zip(&cands) {
        let Kind::FVar(id) = fv.kind() else {
            unreachable!()
        };
        let d = uc.tc.local(fv).ty.clone();
        let erased = uc.erased_type(&d).unwrap_or(true);
        zero.push(*c && !erased && u.get(id).copied().unwrap_or(0) == 0);
    }
    if !zero.iter().any(|z| *z) {
        return (ty.clone(), value.clone());
    }
    (set_mults(ty, &zero, true), set_mults(value, &zero, false))
}

fn set_mults(e: &Expr, zero: &[bool], pi: bool) -> Expr {
    let Some((z, rest)) = zero.split_first() else {
        return e.clone();
    };
    match e.kind() {
        Kind::Pi(b, d, body) if pi => {
            let mut b = b.clone();
            if *z {
                b.mult = Mult::Zero;
            }
            Expr::pi(b, d.clone(), set_mults(body, rest, pi))
        }
        Kind::Lam(b, d, body) if !pi => {
            let mut b = b.clone();
            if *z {
                b.mult = Mult::Zero;
            }
            Expr::lam(b, d.clone(), set_mults(body, rest, pi))
        }
        _ => e.clone(),
    }
}
