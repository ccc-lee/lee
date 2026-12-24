//! Auxiliary definitions made for every inductive type, all abbrevs over the
//! kernel's recursor (so the kernel checks them like any definition):
//!
//! - `T.casesOn`: the recursor without induction hypotheses.
//! - `T.below`, `T.brecOn`: course-of-values recursion, for structural
//!   recursion (non-mutual types whose recursive fields are not functions).

use crate::meta::Meta;
use lee_core::env::{DeclKind, Environment, Transparency};
use lee_core::expr::{BinderInfo, Expr, Kind};
use lee_core::level::{Level, Name};
use lee_core::syntax::Command;

fn open_pi(
    m: &mut Meta,
    ty: &mut Expr,
    name_hint: Option<&str>,
    info: Option<BinderInfo>,
) -> Result<Expr, String> {
    let w = if matches!(ty.kind(), Kind::Pi(..)) {
        ty.clone()
    } else {
        m.whnf(ty)?
    };
    let Kind::Pi(b, d, body) = w.kind() else {
        return Err("internal: expected a Π".into());
    };
    let x = m.push_local(
        name_hint.unwrap_or(&b.name),
        d.clone(),
        None,
        info.unwrap_or(b.info),
    );
    *ty = body.instantiate1(&x);
    Ok(x)
}

fn def(name: Name, lparams: Vec<Name>, ty: Expr, value: Expr) -> Command {
    Command::Def {
        name,
        lparams,
        ty,
        value,
        transparency: Transparency::Abbrev,
        unfold: vec![],
    }
}

struct RecInfo {
    lparams: Vec<Name>,
    all: Vec<Name>,
    nparams: usize,
    nindices: usize,
    nmotives: usize,
    nminors: usize,
    ty: Expr,
}

fn rec_info(env: &Environment, ind: &Name) -> Option<RecInfo> {
    let d = env.get(&format!("{ind}.rec"))?;
    let DeclKind::Rec {
        all,
        nparams,
        nindices,
        nmotives,
        nminors,
        ..
    } = &d.kind
    else {
        return None;
    };
    Some(RecInfo {
        lparams: d.lparams.clone(),
        all: all.clone(),
        nparams: *nparams,
        nindices: *nindices,
        nmotives: *nmotives,
        nminors: *nminors,
        ty: d.ty.clone(),
    })
}

/// The recursor of motive `j`: `T.rec` for the block's types, then
/// `T₀.rec_k` for the auxiliary types of nested occurrences.
fn motive_rec(all: &[Name], j: usize) -> Name {
    if j < all.len() {
        format!("{}.rec", all[j]).into()
    } else {
        format!("{}.rec_{}", all[0], j - all.len() + 1).into()
    }
}

/// For each motive, its constructors and their field counts.
fn ctor_counts(env: &Environment, all: &[Name], nmotives: usize) -> Vec<Vec<(Name, usize)>> {
    (0..nmotives)
        .map(|j| match &env.get(&motive_rec(all, j)).unwrap().kind {
            DeclKind::Rec { rules, .. } => {
                rules.iter().map(|r| (r.ctor.clone(), r.nfields)).collect()
            }
            _ => unreachable!(),
        })
        .collect()
}

/// `T.casesOn` for each type of the block of `ind`.
pub fn cases_on(env: &Environment, ind: &Name) -> Result<Vec<Command>, String> {
    let Some(ri) = rec_info(env, ind) else {
        return Ok(vec![]);
    };
    let mut out = Vec::new();
    let counts = ctor_counts(env, &ri.all, ri.nmotives);
    let large = env
        .get(ind)
        .map(|d| ri.lparams.len() > d.lparams.len())
        .unwrap_or(false);
    let mutual = ri.nmotives > 1;
    if mutual && env.get("PUnit").is_none() {
        return Ok(vec![]);
    }
    for (k, tname) in ri.all.iter().enumerate() {
        let mut m = Meta::new(env, vec![]);
        let lv: Vec<Level> = ri.lparams.iter().map(|p| Level::param(p)).collect();
        let mut ty = ri.ty.instantiate_levels(&ri.lparams, &lv);
        // The recursor's own type has every type's motive and minors; open
        // them all, then keep this type's.
        let mut ps = Vec::new();
        for _ in 0..ri.nparams {
            ps.push(open_pi(&mut m, &mut ty, None, Some(BinderInfo::Implicit))?);
        }
        let mut motives = Vec::new();
        for _ in 0..ri.nmotives {
            motives.push(open_pi(
                &mut m,
                &mut ty,
                Some("motive"),
                Some(BinderInfo::Implicit),
            )?);
        }
        let mut minors = Vec::new();
        for _ in 0..ri.nminors {
            minors.push(open_pi(&mut m, &mut ty, None, Some(BinderInfo::Default))?);
        }
        // The recursor's indices and major belong to the type `all[0]`... no:
        // the recursor `T.rec` is per type, so open `tname.rec` instead.
        let rec_name: Name = format!("{tname}.rec").into();
        let rd = env.get(&rec_name).unwrap();
        let mut ty2 = rd.ty.instantiate_levels(&rd.lparams, &lv);
        // Instantiate params, motives, minors with the same locals.
        for x in ps.iter().chain(motives.iter()).chain(minors.iter()) {
            let Kind::Pi(_, _, b) = ty2.kind() else {
                return Err("internal: rec type".into());
            };
            ty2 = b.instantiate1(x);
        }
        let mut is = Vec::new();
        for _ in 0..ri.nindices_of(env, tname) {
            is.push(open_pi(&mut m, &mut ty2, None, Some(BinderInfo::Default))?);
        }
        let major = open_pi(&mut m, &mut ty2, Some("t"), Some(BinderInfo::Default))?;
        let codomain = ty2;
        // Elimination level and the constant motives for other types.
        let motive_k = motives[k].clone();
        let elim = if large { lv[0].clone() } else { Level::Zero };
        let mut motive_vals = Vec::new();
        for (j, mo) in motives.iter().enumerate() {
            if j == k {
                motive_vals.push(mo.clone());
            } else {
                let mut mt = m.decl(mo).ty.clone();
                let mut xs = Vec::new();
                while let Kind::Pi(..) = mt.kind() {
                    xs.push(open_pi(&mut m, &mut mt, None, None)?);
                }
                let v = m.mk_lam(&xs, Expr::cnst("PUnit".into(), vec![elim.clone()]));
                m.pop_locals(xs.len());
                motive_vals.push(v);
            }
        }
        // Minors: this type's ctors get new minors without hypotheses.
        let mut new_minors = Vec::new();
        let mut minor_vals = Vec::new();
        let mut mi = 0;
        for (j, cs) in counts.iter().enumerate() {
            for (cname, nfields) in cs {
                let minor = minors[mi].clone();
                mi += 1;
                let mut mt = m.decl(&minor).ty.clone();
                let mut xs = Vec::new();
                while let Kind::Pi(..) = mt.kind() {
                    xs.push(open_pi(&mut m, &mut mt, None, None)?);
                }
                if j == k {
                    let fields = xs[..*nfields].to_vec();
                    let short = cname.rsplit('.').next().unwrap_or(cname);
                    let nm_ty = m.mk_pi(&fields, mt.clone());
                    // The new minor is declared after the major.
                    let nm = m.push_local(short, nm_ty, None, BinderInfo::Default);
                    let v = m.mk_lam(&xs, Expr::apps(nm.clone(), fields.iter().cloned()));
                    // Pop the new minor from `live` but keep its decl: put it back after.
                    let nm_id = Meta::fvar_id(&nm);
                    m.live.retain(|id| *id != nm_id);
                    m.pop_locals(xs.len());
                    new_minors.push(nm);
                    minor_vals.push(v);
                } else {
                    let v = m.mk_lam(&xs, Expr::cnst("PUnit.unit".into(), vec![elim.clone()]));
                    m.pop_locals(xs.len());
                    minor_vals.push(v);
                }
            }
        }
        let mut binders = ps.clone();
        binders.push(motive_k.clone());
        binders.extend(is.iter().cloned());
        binders.push(major.clone());
        binders.extend(new_minors.iter().cloned());
        let cty = m.mk_pi(&binders, codomain);
        let mut val = Expr::apps(Expr::cnst(rec_name.clone(), lv.clone()), ps.iter().cloned());
        val = Expr::apps(val, motive_vals.iter().cloned());
        val = Expr::apps(val, minor_vals);
        // The minors' hypotheses mention the other types' motives: they
        // are the constant motives here.
        for (j, mo) in motives.iter().enumerate() {
            if j != k {
                val = val
                    .abstract_fvars(&[Meta::fvar_id(mo)])
                    .instantiate1(&motive_vals[j]);
            }
        }
        val = Expr::apps(val, is.iter().cloned());
        val = Expr::app(val, major.clone());
        let cval = m.mk_lam(&binders, val);
        out.push(def(
            format!("{tname}.casesOn").into(),
            ri.lparams.clone(),
            cty,
            cval,
        ));
    }
    Ok(out)
}

impl RecInfo {
    fn nindices_of(&self, env: &Environment, t: &Name) -> usize {
        match &env.get(t).unwrap().kind {
            DeclKind::Inductive { nindices, .. } => *nindices,
            _ => self.nindices,
        }
    }
}

/// `T.below` and `T.brecOn`.
pub fn brec_on(env: &Environment, ind: &Name) -> Result<Vec<Command>, String> {
    let Some(ri) = rec_info(env, ind) else {
        return Ok(vec![]);
    };
    let Some(idecl) = env.get(ind) else {
        return Ok(vec![]);
    };
    let DeclKind::Inductive { is_rec, .. } = idecl.kind else {
        return Ok(vec![]);
    };
    if ri.all.len() != 1 || ri.nmotives != 1 || !is_rec || ri.lparams.len() == idecl.lparams.len() {
        return Ok(vec![]);
    }
    if env.get("PProd").is_none() || env.get("PUnit").is_none() {
        return Ok(vec![]);
    }
    let rec_name: Name = format!("{ind}.rec").into();
    let u = Level::param(&ri.lparams[0]);
    let ind_lv: Vec<Level> = idecl.lparams.iter().map(|p| Level::param(p)).collect();
    let m1u = Level::max(Level::of_nat(1), u.clone());
    let mut lv_u = vec![u.clone()];
    lv_u.extend(ind_lv.iter().cloned());
    let pprod = |a: Level, b: Level, x: Expr, y: Expr| {
        Expr::apps(Expr::cnst("PProd".into(), vec![a, b]), [x, y])
    };

    let mut m = Meta::new(env, vec![]);
    // The recursor at level u: binders for below/brecOn.
    let mut ty = ri.ty.instantiate_levels(&ri.lparams, &lv_u);
    let mut ps = Vec::new();
    for _ in 0..ri.nparams {
        ps.push(open_pi(&mut m, &mut ty, None, Some(BinderInfo::Implicit))?);
    }
    let motive = open_pi(&mut m, &mut ty, Some("motive"), Some(BinderInfo::Default))?;
    let mut minors_u = Vec::new();
    for _ in 0..ri.nminors {
        minors_u.push(open_pi(&mut m, &mut ty, None, None)?);
    }
    let mut is = Vec::new();
    for _ in 0..ri.nindices {
        is.push(open_pi(&mut m, &mut ty, None, Some(BinderInfo::Default))?);
    }
    let major = open_pi(&mut m, &mut ty, Some("t"), Some(BinderInfo::Default))?;
    // Minor binders are not part of below/brecOn: drop them from `live`.
    let minor_ids: Vec<u64> = minors_u.iter().map(Meta::fvar_id).collect();
    m.live.retain(|id| !minor_ids.contains(id));

    // Functional recursive fields are not supported.
    for mn in &minors_u {
        let mut mt = m.decl(mn).ty.clone();
        while let Kind::Pi(_, d, b) = mt.kind() {
            let mut dd = d.clone();
            let mut has_pi = false;
            while let Kind::Pi(_, _, b2) = dd.kind() {
                has_pi = true;
                dd = b2.clone();
            }
            if has_pi && dd.head() == &motive {
                return Ok(vec![]);
            }
            mt = b.clone();
        }
    }

    let below_name: Name = format!("{ind}.below").into();
    // ---- below ----
    let mut below_ty_binders = ps.clone();
    below_ty_binders.push(motive.clone());
    below_ty_binders.extend(is.iter().cloned());
    below_ty_binders.push(major.clone());
    let below_ty = m.mk_pi(&below_ty_binders, Expr::sort(m1u.clone()));
    // motive_below = λ is x, Sort (max 1 u)
    let motive_below = {
        let mut mt = m.decl(&motive).ty.clone();
        let mut xs = Vec::new();
        while let Kind::Pi(..) = mt.kind() {
            xs.push(open_pi(&mut m, &mut mt, None, None)?);
        }
        let v = m.mk_lam(&xs, Expr::sort(m1u.clone()));
        m.pop_locals(xs.len());
        v
    };
    let lv_b: Vec<Level> = std::iter::once(Level::succ(m1u.clone()))
        .chain(ind_lv.iter().cloned())
        .collect();
    let mut rty_b = ri.ty.instantiate_levels(&ri.lparams, &lv_b);
    for p in &ps {
        let Kind::Pi(_, _, b) = rty_b.kind() else {
            unreachable!()
        };
        rty_b = b.instantiate1(p);
    }
    {
        let Kind::Pi(_, _, b) = rty_b.kind() else {
            unreachable!()
        };
        rty_b = b.instantiate1(&motive_below);
    }
    let mut below_minors = Vec::new();
    for (ci, mn_u) in minors_u.iter().enumerate() {
        let Kind::Pi(_, mt_b, rest) = rty_b.kind() else {
            unreachable!()
        };
        let mut mt_b = mt_b.clone();
        rty_b = rest.clone(); // minors don't depend on each other
        let mut mt_u = m.decl(mn_u).ty.clone();
        let mut xs = Vec::new();
        let mut entries = Vec::new();
        while let Kind::Pi(..) = mt_b.kind() {
            let x = open_pi(&mut m, &mut mt_b, None, None)?;
            // The same binder under the real motive.
            let Kind::Pi(_, du, bu) = mt_u.kind() else {
                unreachable!()
            };
            let du = du.clone();
            mt_u = bu.instantiate1(&x);
            if du.head() == &motive {
                entries.push(pprod(u.clone(), m1u.clone(), du, x.clone()));
            }
            xs.push(x);
        }
        let mut chain = Expr::cnst("PUnit".into(), vec![m1u.clone()]);
        for e in entries.into_iter().rev() {
            chain = pprod(m1u.clone(), m1u.clone(), e, chain);
        }
        below_minors.push(m.mk_lam(&xs, chain));
        m.pop_locals(xs.len());
        let _ = ci;
    }
    let mut bval = Expr::apps(
        Expr::cnst(rec_name.clone(), lv_b.clone()),
        ps.iter().cloned(),
    );
    bval = Expr::app(bval, motive_below);
    bval = Expr::apps(bval, below_minors);
    bval = Expr::apps(bval, is.iter().cloned());
    bval = Expr::app(bval, major.clone());
    let below_val = m.mk_lam(&below_ty_binders, bval);
    let below_cmd = def(below_name.clone(), ri.lparams.clone(), below_ty, below_val);

    // ---- brecOn ----
    let below_at = |ps: &[Expr], motive: &Expr, is: &[Expr], x: &Expr, lv: &[Level]| {
        let mut e = Expr::apps(
            Expr::cnst(below_name.clone(), lv.to_vec()),
            ps.iter().cloned(),
        );
        e = Expr::app(e, motive.clone());
        e = Expr::apps(e, is.iter().cloned());
        Expr::app(e, x.clone())
    };
    // F : Π is x, below motive is x → motive is x
    let f_ty = {
        let mut mt = m.decl(&motive).ty.clone();
        let mut xs = Vec::new();
        while let Kind::Pi(..) = mt.kind() {
            xs.push(open_pi(&mut m, &mut mt, None, None)?);
        }
        let (ixs, xx) = xs.split_at(xs.len() - 1);
        let bl = below_at(&ps, &motive, ixs, &xx[0], &lv_u);
        let ret = Expr::apps(motive.clone(), xs.iter().cloned());
        let arrow = Expr::pi(lee_core::expr::Binder::new("f"), bl, ret);
        let t = m.mk_pi(&xs, arrow);
        m.pop_locals(xs.len());
        t
    };
    let f = m.push_local("F", f_ty, None, BinderInfo::Default);
    let motive_pair = {
        let mut mt = m.decl(&motive).ty.clone();
        let mut xs = Vec::new();
        while let Kind::Pi(..) = mt.kind() {
            xs.push(open_pi(&mut m, &mut mt, None, None)?);
        }
        let (ixs, xx) = xs.split_at(xs.len() - 1);
        let bl = below_at(&ps, &motive, ixs, &xx[0], &lv_u);
        let ret = Expr::apps(motive.clone(), xs.iter().cloned());
        let v = m.mk_lam(&xs, pprod(u.clone(), m1u.clone(), ret, bl));
        m.pop_locals(xs.len());
        v
    };
    let lv_p: Vec<Level> = std::iter::once(m1u.clone())
        .chain(ind_lv.iter().cloned())
        .collect();
    let mut rty_p = ri.ty.instantiate_levels(&ri.lparams, &lv_p);
    for p in &ps {
        let Kind::Pi(_, _, b) = rty_p.kind() else {
            unreachable!()
        };
        rty_p = b.instantiate1(p);
    }
    {
        let Kind::Pi(_, _, b) = rty_p.kind() else {
            unreachable!()
        };
        rty_p = b.instantiate1(&motive_pair);
    }
    let mut pair_minors = Vec::new();
    for _ in 0..ri.nminors {
        let Kind::Pi(_, mt, rest) = rty_p.kind() else {
            unreachable!()
        };
        let mut mt = mt.clone();
        rty_p = rest.clone();
        let mut xs = Vec::new();
        let mut ihs = Vec::new();
        while let Kind::Pi(..) = mt.kind() {
            let x = open_pi(&mut m, &mut mt, None, None)?;
            let xt = m.decl(&x).ty.clone();
            let xt = m.whnf_core(&xt)?;
            if let Kind::App(..) = xt.kind() {
                if xt.head().const_name().map(|n| &**n) == Some("PProd") {
                    // An induction hypothesis: its type is the pair.
                    let (_, a) = xt.unfold_apps();
                    if a[0].head() == &motive {
                        ihs.push((x.clone(), xt.clone()));
                    }
                }
            }
            xs.push(x);
        }
        // mt = motive_pair c_is c
        let mtw = m.whnf_core(&mt)?;
        let (_, pargs) = mtw.unfold_apps();
        let (cmot, cbelow) = (pargs[0].clone(), pargs[1].clone());
        let (_, margs) = cmot.unfold_apps();
        let c_is: Vec<Expr> = margs[..margs.len() - 1].to_vec();
        let c_val = margs[margs.len() - 1].clone();
        // b = ⟨ih1, ⟨ih2, ..., unit⟩⟩
        let mut b = Expr::cnst("PUnit.unit".into(), vec![m1u.clone()]);
        let mut bty = Expr::cnst("PUnit".into(), vec![m1u.clone()]);
        for (ih, iht) in ihs.into_iter().rev() {
            let nb = Expr::apps(
                Expr::cnst("PProd.mk".into(), vec![m1u.clone(), m1u.clone()]),
                [iht.clone(), bty.clone(), ih, b],
            );
            bty = pprod(m1u.clone(), m1u.clone(), iht, bty);
            b = nb;
        }
        let fapp = Expr::app(
            Expr::apps(
                f.clone(),
                c_is.iter().cloned().chain(std::iter::once(c_val.clone())),
            ),
            b.clone(),
        );
        let pair = Expr::apps(
            Expr::cnst("PProd.mk".into(), vec![u.clone(), m1u.clone()]),
            [cmot, cbelow, fapp, b],
        );
        pair_minors.push(m.mk_lam(&xs, pair));
        m.pop_locals(xs.len());
    }
    let mut rec_app = Expr::apps(Expr::cnst(rec_name, lv_p), ps.iter().cloned());
    rec_app = Expr::app(rec_app, motive_pair);
    rec_app = Expr::apps(rec_app, pair_minors);
    rec_app = Expr::apps(rec_app, is.iter().cloned());
    rec_app = Expr::app(rec_app, major.clone());
    let mot_app = Expr::apps(
        motive.clone(),
        is.iter().cloned().chain(std::iter::once(major.clone())),
    );
    let bel_app = below_at(&ps, &motive, &is, &major, &lv_u);
    let val = Expr::apps(
        Expr::cnst("PProd.fst".into(), vec![u.clone(), m1u.clone()]),
        [mot_app.clone(), bel_app, rec_app],
    );
    let mut bbinders = ps.clone();
    bbinders.push(motive.clone());
    bbinders.extend(is.iter().cloned());
    bbinders.push(major.clone());
    bbinders.push(f);
    let brec_ty = m.mk_pi(&bbinders, mot_app);
    let brec_val = m.mk_lam(&bbinders, val);
    let brec_cmd = def(
        format!("{ind}.brecOn").into(),
        ri.lparams.clone(),
        brec_ty,
        brec_val,
    );
    Ok(vec![below_cmd, brec_cmd])
}
