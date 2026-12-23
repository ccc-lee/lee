//! Mutual inductive families: checking and recursor generation.

use crate::env::{Decl, DeclKind, Environment, RecRule};
use crate::expr::{Binder, BinderInfo, Expr, Kind, Mult};
use crate::level::{Level, Name};
use crate::tc::{refuse, Result, TypeChecker};

/// One type of a mutual block, with full types (parameters included).
#[derive(Clone, Debug)]
pub struct IndType {
    pub name: Name,
    pub ty: Expr,
    pub ctors: Vec<(Name, Expr)>,
}

#[derive(Clone, Debug)]
pub struct IndBlock {
    pub lparams: Vec<Name>,
    pub nparams: usize,
    pub types: Vec<IndType>,
}

/// Checks a block against `env` and returns its declarations: the types,
/// their constructors and their recursors.
pub fn check_block(env: &Environment, block: &IndBlock) -> Result<Vec<Decl>> {
    match crate::nested::eliminate(env, block)? {
        Some(n) => n.check(env),
        None => check_plain(env, block),
    }
}

/// A block without nested occurrences.
pub(crate) fn check_plain(env: &Environment, block: &IndBlock) -> Result<Vec<Decl>> {
    let IndBlock {
        lparams,
        nparams,
        types,
    } = block;
    let nparams = *nparams;
    if types.is_empty() {
        return refuse("an inductive block needs at least one type");
    }
    check_lparams(lparams)?;
    let mut names: Vec<Name> = Vec::new();
    for t in types {
        names.push(t.name.clone());
        for (c, _) in &t.ctors {
            names.push(c.clone());
        }
    }
    for n in &names {
        if env.contains(n) {
            return refuse(format!("`{n}` is already declared"));
        }
    }
    for (i, n) in names.iter().enumerate() {
        if names[..i].contains(n) {
            return refuse(format!("`{n}` is declared twice in the block"));
        }
        let r: Name = format!("{n}.rec").into();
        if env.contains(&r) {
            return refuse(format!("`{r}` is already declared"));
        }
    }
    let type_names: Vec<Name> = types.iter().map(|t| t.name.clone()).collect();
    let level_args: Vec<Level> = lparams.iter().map(|p| Level::Param(p.clone())).collect();

    // 1. The types themselves, in the outer environment.
    let mut tc = TypeChecker::new(env, lparams.clone(), vec![]);
    let mut params: Vec<Expr> = Vec::new();
    let mut nindices = Vec::new();
    let mut result_level: Option<Level> = None;
    for (ti, t) in types.iter().enumerate() {
        check_closed(&t.ty, &t.name)?;
        tc.ensure_sort_of(&t.ty)?;
        let mut ty = t.ty.clone();
        let mut my_params = Vec::new();
        for pi in 0..nparams {
            let w = tc.whnf(&ty)?;
            let Kind::Pi(b, dom, body) = w.kind() else {
                return refuse(format!("`{}` has fewer than {nparams} parameters", t.name));
            };
            let dom = dom.clone();
            if ti == 0 {
                let fv = tc.push_local(b.clone(), dom, None);
                my_params.push(fv);
            } else {
                let expected = tc.local(&params[pi]).ty.clone();
                if !tc.is_def_eq(&dom, &expected)? {
                    return refuse(format!(
                        "the parameters of `{}` differ from those of `{}`",
                        t.name, types[0].name
                    ));
                }
                my_params.push(params[pi].clone());
            }
            ty = body.instantiate1(&my_params[pi]);
        }
        if ti == 0 {
            params = my_params;
        }
        let mut ni = 0;
        loop {
            let w = tc.whnf(&ty)?;
            match w.kind() {
                Kind::Pi(b, dom, body) => {
                    if dom.mentions_any(&type_names) {
                        return refuse(format!(
                            "an index of `{}` mentions a type of its own block",
                            t.name
                        ));
                    }
                    let fv = tc.push_local(b.clone(), dom.clone(), None);
                    ty = body.instantiate1(&fv);
                    ni += 1;
                }
                Kind::Sort(l) => {
                    match &result_level {
                        None => result_level = Some(l.clone()),
                        Some(r) if r.equiv(l) => {}
                        Some(_) => {
                            return refuse(
                                "the types of a mutual block must live in the same universe",
                            )
                        }
                    }
                    break;
                }
                _ => return refuse(format!("the type of `{}` does not end in a sort", t.name)),
            }
        }
        nindices.push(ni);
    }
    let level = result_level.unwrap();

    // 2. An environment in which the types exist, to check the constructors.
    let mut env2 = env.clone();
    env2.insert_group(
        types
            .iter()
            .map(|t| Decl {
                name: t.name.clone(),
                lparams: lparams.clone(),
                ty: t.ty.clone(),
                kind: DeclKind::Axiom,
                builtin: false,
            })
            .collect(),
    );
    let mut tc = TypeChecker::new(&env2, lparams.clone(), vec![]);
    // Re-create the parameters in this checker.
    let mut params2 = Vec::new();
    {
        let mut ty = types[0].ty.clone();
        for _ in 0..nparams {
            let w = tc.whnf(&ty)?;
            let Kind::Pi(b, dom, body) = w.kind() else {
                unreachable!()
            };
            let fv = tc.push_local(b.clone(), dom.clone(), None);
            ty = body.instantiate1(&fv);
            params2.push(fv);
        }
    }
    let params = params2;

    let is_block_type = |e: &Expr| -> Option<usize> {
        match e.kind() {
            Kind::Const(n, _) => type_names.iter().position(|t| t == n),
            _ => None,
        }
    };

    struct CtorInfo {
        fields: Vec<Expr>,
        /// For each recursive field: (field index, binders ys as fvars, type index m, indices js)
        recs: Vec<(usize, Vec<Expr>, usize, Vec<Expr>)>,
        result_indices: Vec<Expr>,
    }
    let mut ctor_infos: Vec<Vec<CtorInfo>> = Vec::new();
    let mut any_rec = false;

    for (ti, t) in types.iter().enumerate() {
        let mut infos = Vec::new();
        for (cname, cty) in &t.ctors {
            check_closed(cty, cname)?;
            tc.ensure_sort_of(cty)?;
            let mut ty = cty.clone();
            for p in params.iter() {
                let w = tc.whnf(&ty)?;
                let Kind::Pi(_, dom, body) = w.kind() else {
                    return refuse(format!(
                        "constructor `{cname}` lacks the block's parameters"
                    ));
                };
                if !tc.is_def_eq(dom, &tc.local(p).ty.clone())? {
                    return refuse(format!(
                        "constructor `{cname}`: a parameter's type differs from the block's"
                    ));
                }
                ty = body.instantiate1(p);
            }
            let mut fields = Vec::new();
            let mut recs = Vec::new();
            loop {
                let w = tc.whnf(&ty)?;
                let Kind::Pi(b, dom, body) = w.kind() else {
                    break;
                };
                let dom = dom.clone();
                // Universe: a field must fit in the type's universe, unless the type is a Prop.
                if !level.is_zero() {
                    let fl = tc.ensure_sort_of(&dom)?;
                    if !fl.leq(&level) {
                        return refuse(format!(
                            "constructor `{cname}`: field `{}` lives in universe {fl}, too large for {level}",
                            b.name
                        ));
                    }
                }
                if dom.mentions_any(&type_names) {
                    // Strict positivity: Π ys, I params js, with the block absent from ys and js.
                    let mut ys = Vec::new();
                    let mut cur = tc.whnf(&dom)?;
                    loop {
                        match cur.kind() {
                            Kind::Pi(yb, ydom, ybody) => {
                                if ydom.mentions_any(&type_names) {
                                    return refuse(format!(
                                        "constructor `{cname}`: field `{}` is not strictly positive",
                                        b.name
                                    ));
                                }
                                let fv = tc.push_local(yb.clone(), ydom.clone(), None);
                                ys.push(fv.clone());
                                cur = tc.whnf(&ybody.instantiate1(&fv))?;
                            }
                            _ => break,
                        }
                    }
                    let (h, args) = cur.unfold_apps();
                    let Some(m) = is_block_type(&h) else {
                        return refuse(format!(
                            "constructor `{cname}`: field `{}` is not strictly positive",
                            b.name
                        ));
                    };
                    check_self_app(&h, &args, &params, lparams, nparams, cname, &tc)?;
                    let js = args[nparams..].to_vec();
                    if js.iter().any(|j| j.mentions_any(&type_names)) {
                        return refuse(format!(
                            "constructor `{cname}`: an index mentions the block"
                        ));
                    }
                    recs.push((fields.len(), ys, m, js));
                    any_rec = true;
                }
                let fv = tc.push_local(b.clone(), dom, None);
                fields.push(fv.clone());
                ty = body.instantiate1(&fv);
            }
            // The result: I_ti params indices.
            let w = tc.whnf(&ty)?;
            let (h, args) = w.unfold_apps();
            if is_block_type(&h) != Some(ti) {
                return refuse(format!("constructor `{cname}` must return `{}`", t.name));
            }
            check_self_app(&h, &args, &params, lparams, nparams, cname, &tc)?;
            let result_indices = args[nparams..].to_vec();
            if result_indices.len() != nindices[ti] {
                return refuse(format!("constructor `{cname}`: wrong number of indices"));
            }
            if result_indices.iter().any(|j| j.mentions_any(&type_names)) {
                return refuse(format!(
                    "constructor `{cname}`: an index mentions the block"
                ));
            }
            infos.push(CtorInfo {
                fields,
                recs,
                result_indices,
            });
        }
        ctor_infos.push(infos);
    }

    // 3. Elimination: into any universe, or into Prop only.
    let large_elim = if level.is_nonzero() {
        true
    } else if types.len() > 1 {
        false
    } else {
        let infos = &ctor_infos[0];
        match infos.len() {
            0 => true,
            1 => {
                let info = &infos[0];
                let mut ok = true;
                for f in &info.fields {
                    let fty = tc.local(f).ty.clone();
                    let is_prop = tc.is_prop(&fty)?;
                    let in_result = info.result_indices.iter().any(|j| j == f);
                    if !is_prop && !in_result {
                        ok = false;
                    }
                }
                ok
            }
            _ => false,
        }
    };

    // 4. Recursors.
    let elim_param: Name = fresh_level_name(lparams);
    let rec_lparams: Vec<Name> = if large_elim {
        std::iter::once(elim_param.clone())
            .chain(lparams.iter().cloned())
            .collect()
    } else {
        lparams.clone()
    };
    let elim_level = if large_elim {
        Level::Param(elim_param.clone())
    } else {
        Level::Zero
    };
    let rec_level_args: Vec<Level> = rec_lparams
        .iter()
        .map(|p| Level::Param(p.clone()))
        .collect();

    let ind_const = |i: usize| Expr::cnst(types[i].name.clone(), level_args.clone());

    // Motives: C_i : Π (is : indices_i) (t : I_i params is), Sort elim
    let mut motives = Vec::new();
    for (ti, t) in types.iter().enumerate() {
        let mut ty = t.ty.instantiate_levels(&[], &[]);
        for p in &params {
            let w = tc.whnf(&ty)?;
            let Kind::Pi(_, _, body) = w.kind() else {
                unreachable!()
            };
            ty = body.instantiate1(p);
        }
        let mut is = Vec::new();
        for _ in 0..nindices[ti] {
            let w = tc.whnf(&ty)?;
            let Kind::Pi(b, dom, body) = w.kind() else {
                unreachable!()
            };
            let fv = tc.push_local(b.clone(), dom.clone(), None);
            ty = body.instantiate1(&fv);
            is.push(fv);
        }
        let major_ty = Expr::apps(
            ind_const(ti),
            params.iter().cloned().chain(is.iter().cloned()),
        );
        let major = tc.push_local(Binder::new("t"), major_ty, None);
        let mut all = is.clone();
        all.push(major);
        let mty = tc.mk_pi(&all, Expr::sort(elim_level.clone()));
        let name = if types.len() == 1 {
            "motive".to_string()
        } else {
            format!("motive_{}", ti + 1)
        };
        let mut b = Binder::new(&name);
        b.info = BinderInfo::Implicit;
        b.mult = Mult::Zero;
        motives.push(tc.push_local(b, mty, None));
    }

    // Minors.
    let mut minors = Vec::new();
    let mut minor_parts: Vec<Vec<(Vec<Expr>, Vec<Expr>)>> = Vec::new(); // per ctor: fields, ihs
    for (ti, t) in types.iter().enumerate() {
        let mut parts = Vec::new();
        for (ci, (cname, _)) in t.ctors.iter().enumerate() {
            let info = &ctor_infos[ti][ci];
            let mut ihs = Vec::new();
            for (fi, ys, m, js) in &info.recs {
                let field = &info.fields[*fi];
                let body = Expr::apps(
                    motives[*m].clone(),
                    js.iter().cloned().chain(std::iter::once(Expr::apps(
                        field.clone(),
                        ys.iter().cloned(),
                    ))),
                );
                let ih_ty = tc.mk_pi(ys, body);
                let fname = tc.local(field).binder.name.clone();
                ihs.push(tc.push_local(Binder::new(&format!("{fname}_ih")), ih_ty, None));
            }
            let ctor_app = Expr::apps(
                Expr::cnst(cname.clone(), level_args.clone()),
                params.iter().cloned().chain(info.fields.iter().cloned()),
            );
            let concl = Expr::apps(
                motives[ti].clone(),
                info.result_indices
                    .iter()
                    .cloned()
                    .chain(std::iter::once(ctor_app)),
            );
            let mut binders = info.fields.clone();
            binders.extend(ihs.iter().cloned());
            let minor_ty = tc.mk_pi(&binders, concl);
            let short = cname.rsplit('.').next().unwrap_or(cname);
            minors.push(tc.push_local(Binder::new(short), minor_ty, None));
            parts.push((info.fields.clone(), ihs));
        }
        minor_parts.push(parts);
    }

    let rec_name = |i: usize| -> Name { format!("{}.rec", types[i].name).into() };
    let mut out = Vec::new();
    // Type and constructor declarations.
    let all_names: Vec<Name> = type_names.clone();
    for (ti, t) in types.iter().enumerate() {
        out.push(Decl {
            name: t.name.clone(),
            lparams: lparams.clone(),
            ty: t.ty.clone(),
            kind: DeclKind::Inductive {
                all: all_names.clone(),
                nparams,
                nindices: nindices[ti],
                ctors: t.ctors.iter().map(|c| c.0.clone()).collect(),
                is_rec: any_rec,
            },
            builtin: false,
        });
    }
    for (ti, t) in types.iter().enumerate() {
        for (ci, (cname, cty)) in t.ctors.iter().enumerate() {
            out.push(Decl {
                name: cname.clone(),
                lparams: lparams.clone(),
                ty: cty.clone(),
                kind: DeclKind::Ctor {
                    induct: t.name.clone(),
                    idx: ci,
                    nparams,
                    nfields: ctor_infos[ti][ci].fields.len(),
                },
                builtin: false,
            });
        }
    }
    // Recursors.
    let prefix: Vec<Expr> = params
        .iter()
        .chain(motives.iter())
        .chain(minors.iter())
        .cloned()
        .collect();
    let mut minor_idx = 0;
    let mut minor_start = Vec::new();
    for t in types {
        minor_start.push(minor_idx);
        minor_idx += t.ctors.len();
    }
    for (ti, t) in types.iter().enumerate() {
        // Type: Π params motives minors (is) (t), C_ti is t
        let mut ty = t.ty.clone();
        for p in &params {
            let w = tc.whnf(&ty)?;
            let Kind::Pi(_, _, body) = w.kind() else {
                unreachable!()
            };
            ty = body.instantiate1(p);
        }
        let mut is = Vec::new();
        for _ in 0..nindices[ti] {
            let w = tc.whnf(&ty)?;
            let Kind::Pi(b, dom, body) = w.kind() else {
                unreachable!()
            };
            let fv = tc.push_local(b.clone(), dom.clone(), None);
            ty = body.instantiate1(&fv);
            is.push(fv);
        }
        let major_ty = Expr::apps(
            ind_const(ti),
            params.iter().cloned().chain(is.iter().cloned()),
        );
        let major = tc.push_local(Binder::new("t"), major_ty, None);
        let concl = Expr::apps(
            motives[ti].clone(),
            is.iter().cloned().chain(std::iter::once(major.clone())),
        );
        let mut binders = prefix.clone();
        binders.extend(is.iter().cloned());
        binders.push(major);
        let rec_ty = tc.mk_pi(&binders, concl);

        // Rules: rec_ti params motives minors is (c params fields) = minor fields ihs
        let mut rules = Vec::new();
        for (ci, (cname, _)) in t.ctors.iter().enumerate() {
            let info = &ctor_infos[ti][ci];
            let (fields, _) = &minor_parts[ti][ci];
            let mut ih_vals = Vec::new();
            for (fi, ys, m, js) in &info.recs {
                let call = Expr::apps(
                    Expr::cnst(rec_name(*m), rec_level_args.clone()),
                    prefix
                        .iter()
                        .cloned()
                        .chain(js.iter().cloned())
                        .chain(std::iter::once(Expr::apps(
                            info.fields[*fi].clone(),
                            ys.iter().cloned(),
                        ))),
                );
                ih_vals.push(tc.mk_lam(ys, call));
            }
            let minor = minors[minor_start[ti] + ci].clone();
            let body = Expr::apps(minor, fields.iter().cloned().chain(ih_vals));
            let mut lam_binders = prefix.clone();
            lam_binders.extend(fields.iter().cloned());
            let rhs = tc.mk_lam(&lam_binders, body);
            rules.push(RecRule {
                ctor: cname.clone(),
                ctor_nparams: nparams,
                nfields: fields.len(),
                rhs,
            });
        }
        out.push(Decl {
            name: rec_name(ti),
            lparams: rec_lparams.clone(),
            ty: rec_ty,
            kind: DeclKind::Rec {
                all: all_names.clone(),
                nparams,
                nindices: nindices[ti],
                nmotives: types.len(),
                nminors: minors.len(),
                rules,
            },
            builtin: false,
        });
    }
    Ok(out)
}

/// `I.{ls} args` where `ls` are the block's own level parameters and the
/// first `nparams` arguments are the parameters themselves.
fn check_self_app(
    h: &Expr,
    args: &[Expr],
    params: &[Expr],
    lparams: &[Name],
    nparams: usize,
    cname: &Name,
    _tc: &TypeChecker,
) -> Result<()> {
    let Kind::Const(_, ls) = h.kind() else {
        unreachable!()
    };
    if ls.len() != lparams.len()
        || !ls
            .iter()
            .zip(lparams)
            .all(|(l, p)| *l == Level::Param(p.clone()))
    {
        return refuse(format!(
            "constructor `{cname}`: the block's types must be used at its own universe parameters"
        ));
    }
    if args.len() < nparams || args[..nparams].iter().zip(params).any(|(a, p)| a != p) {
        return refuse(format!(
            "constructor `{cname}`: the block's types must be applied to its parameters unchanged"
        ));
    }
    Ok(())
}

pub fn check_lparams(lparams: &[Name]) -> Result<()> {
    for (i, p) in lparams.iter().enumerate() {
        if lparams[..i].contains(p) {
            return refuse(format!("universe parameter `{p}` is declared twice"));
        }
    }
    Ok(())
}

pub fn check_closed(e: &Expr, what: &Name) -> Result<()> {
    if !e.is_closed() || e.has_fvar() {
        return refuse(format!("`{what}` has free variables"));
    }
    Ok(())
}

fn fresh_level_name(lparams: &[Name]) -> Name {
    let mut i = 0;
    let mut n = String::from("u_elim");
    while lparams.iter().any(|p| **p == *n) {
        i += 1;
        n = format!("u_elim_{i}");
    }
    n.into()
}
