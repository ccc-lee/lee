//! Nested inductive types, as in Lean: `inductive Json | arr (xs : List Json)`.
//!
//! A field type `J As` where `J` is an inductive type already declared and
//! its parameters `As` mention the block is replaced by an auxiliary type
//! `aux P idx` whose constructors are `J`'s constructors at `As`. The
//! resulting mutual block is checked as usual, then every auxiliary name is
//! translated back: `aux P` becomes `J As`, `aux.c P` becomes `J.c As` and
//! `aux.rec` becomes `T.rec_k`. The translated recursor types are checked
//! again in an environment that has the block's types and constructors.

use crate::env::{Decl, DeclKind, Environment};
use crate::expr::{Binder, Expr, Kind};
use crate::inductive::{check_plain, IndBlock, IndType};
use crate::level::{Level, Name};
use crate::tc::{refuse, Result, TypeChecker};

struct Aux {
    /// `J`, its levels and its parameters `As` (over the parameter locals).
    ind: Name,
    levels: Vec<Level>,
    args: Vec<Expr>,
    name: Name,
}

pub struct Nested {
    block: IndBlock,
    original: IndBlock,
    params: Vec<Expr>,
    auxs: Vec<Aux>,
    /// Kept alive for the parameter locals' declarations.
    param_binders: Vec<(Binder, Expr)>,
}

/// Peels `n` leading binders (Π or λ), instantiating them with `params`.
fn open(e: &Expr, params: &[Expr]) -> Result<(Vec<(Binder, Expr, bool)>, Expr)> {
    let mut cur = e.clone();
    let mut bs = Vec::new();
    for p in params {
        let (b, d, body, pi) = match cur.kind() {
            Kind::Pi(b, d, body) => (b.clone(), d.clone(), body.clone(), true),
            Kind::Lam(b, d, body) => (b.clone(), d.clone(), body.clone(), false),
            _ => return refuse("nested inductive: a declaration lacks the block's parameters"),
        };
        bs.push((b, d, pi));
        cur = body.instantiate1(p);
    }
    Ok((bs, cur))
}

/// The inverse of `open`: the binders' domains are kept as they were.
fn close(bs: &[(Binder, Expr, bool)], params: &[Expr], body: Expr) -> Expr {
    let ids: Vec<u64> = params
        .iter()
        .map(|p| match p.kind() {
            Kind::FVar(id) => *id,
            _ => unreachable!(),
        })
        .collect();
    let mut e = body.abstract_fvars(&ids);
    for (i, (b, d, pi)) in bs.iter().enumerate().rev() {
        let _ = i;
        e = if *pi {
            Expr::pi(b.clone(), d.clone(), e)
        } else {
            Expr::lam(b.clone(), d.clone(), e)
        };
    }
    e
}

/// Rebuilds `e` bottom-up with `f` tried at every node first.
fn rewrite(e: &Expr, f: &mut dyn FnMut(&Expr) -> Result<Option<Expr>>) -> Result<Expr> {
    if let Some(r) = f(e)? {
        return Ok(r);
    }
    Ok(match e.kind() {
        Kind::App(a, b) => Expr::app(rewrite(a, f)?, rewrite(b, f)?),
        Kind::Lam(bn, d, b) => Expr::lam(bn.clone(), rewrite(d, f)?, rewrite(b, f)?),
        Kind::Pi(bn, d, b) => Expr::pi(bn.clone(), rewrite(d, f)?, rewrite(b, f)?),
        Kind::Let(n, t, v, b) => {
            Expr::let_(n.clone(), rewrite(t, f)?, rewrite(v, f)?, rewrite(b, f)?)
        }
        Kind::Proj(s, i, x) => Expr::proj(s.clone(), *i, rewrite(x, f)?),
        _ => e.clone(),
    })
}

impl Nested {
    fn aux_of(&self, n: &Name) -> Option<usize> {
        self.auxs.iter().position(|a| &a.name == n)
    }

    /// `aux P idx` → `J As idx`, `aux.c P` → `J.c As`, `aux.rec` → `T.rec_k`.
    fn back(&self, e: &Expr) -> Result<Expr> {
        let first = self.original.types[0].name.clone();
        rewrite(e, &mut |x: &Expr| {
            let (h, args) = x.unfold_apps();
            let Kind::Const(n, ls) = h.kind() else {
                return Ok(None);
            };
            if let Some(stem) = n.strip_suffix(".rec") {
                if let Some(i) = self.aux_of(&Name::from(stem)) {
                    let c = Expr::cnst(format!("{first}.rec_{}", i + 1).into(), ls.to_vec());
                    let args = args
                        .iter()
                        .map(|a| self.back(a))
                        .collect::<Result<Vec<_>>>()?;
                    return Ok(Some(Expr::apps(c, args)));
                }
            }
            // A type or a constructor of an auxiliary type.
            let (aux, ctor) = match self.aux_of(n) {
                Some(i) => (i, None),
                None => match n.rsplit_once('.') {
                    Some((stem, c)) => match self.aux_of(&Name::from(stem)) {
                        Some(i) => (i, Some(c.to_string())),
                        None => return Ok(None),
                    },
                    None => return Ok(None),
                },
            };
            let np = self.params.len();
            if args.len() < np || args[..np] != self.params[..] {
                return refuse(
                    "nested inductive: an auxiliary type is not applied to the parameters",
                );
            }
            let a = &self.auxs[aux];
            let head = match ctor {
                None => a.ind.clone(),
                Some(c) => format!("{}.{c}", a.ind).into(),
            };
            let rest = args[np..]
                .iter()
                .map(|x| self.back(x))
                .collect::<Result<Vec<_>>>()?;
            let mut r = Expr::apps(Expr::cnst(head, a.levels.clone()), a.args.iter().cloned());
            r = Expr::apps(r, rest);
            Ok(Some(r))
        })
    }

    fn back_closed(&self, e: &Expr) -> Result<Expr> {
        let (bs, body) = open(e, &self.params)?;
        Ok(close(&bs, &self.params, self.back(&body)?))
    }

    /// Checks the translated block and returns the declarations in terms of
    /// the nested types.
    pub fn check(self, env: &Environment) -> Result<Vec<Decl>> {
        let decls = check_plain(env, &self.block)?;
        let originals: Vec<Name> = self.original.types.iter().map(|t| t.name.clone()).collect();
        let first = originals[0].clone();
        let mut out = Vec::new();
        let mut recs = Vec::new();
        for d in decls {
            let owner: &str = match &d.kind {
                DeclKind::Inductive { .. } => &d.name,
                DeclKind::Ctor { induct, .. } => induct,
                DeclKind::Rec { .. } => d.name.strip_suffix(".rec").unwrap_or(&d.name),
                _ => return refuse("nested inductive: unexpected declaration"),
            };
            let aux = self.aux_of(&Name::from(owner));
            match d.kind.clone() {
                DeclKind::Inductive {
                    nparams,
                    nindices,
                    ctors,
                    is_rec,
                    ..
                } => {
                    if aux.is_none() {
                        out.push(Decl {
                            kind: DeclKind::Inductive {
                                all: originals.clone(),
                                nparams,
                                nindices,
                                ctors,
                                is_rec,
                            },
                            ..d
                        });
                    }
                }
                DeclKind::Ctor { .. } => {
                    if aux.is_none() {
                        // The constructor as the user wrote it.
                        let t = self
                            .original
                            .types
                            .iter()
                            .flat_map(|t| &t.ctors)
                            .find(|c| c.0 == d.name);
                        out.push(Decl {
                            ty: t.unwrap().1.clone(),
                            ..d
                        });
                    }
                }
                DeclKind::Rec {
                    nparams,
                    nindices,
                    nmotives,
                    nminors,
                    rules,
                    ..
                } => {
                    let name: Name = match aux {
                        Some(i) => format!("{first}.rec_{}", i + 1).into(),
                        None => d.name.clone(),
                    };
                    let mut new_rules = Vec::new();
                    for r in rules {
                        let (ctor, ctor_nparams) = match r.ctor.rsplit_once('.') {
                            Some((stem, c)) if self.aux_of(&Name::from(stem)).is_some() => {
                                let a = &self.auxs[self.aux_of(&Name::from(stem)).unwrap()];
                                (format!("{}.{c}", a.ind).into(), a.args.len())
                            }
                            _ => (r.ctor.clone(), r.ctor_nparams),
                        };
                        new_rules.push(crate::env::RecRule {
                            ctor,
                            ctor_nparams,
                            nfields: r.nfields,
                            rhs: self.back_closed(&r.rhs)?,
                        });
                    }
                    recs.push(Decl {
                        name,
                        lparams: d.lparams.clone(),
                        ty: self.back_closed(&d.ty)?,
                        kind: DeclKind::Rec {
                            all: originals.clone(),
                            nparams,
                            nindices,
                            nmotives,
                            nminors,
                            rules: new_rules,
                        },
                        builtin: false,
                    });
                }
                _ => unreachable!(),
            }
        }
        // The translated recursors must be well-typed where the block's
        // types and constructors exist.
        let mut env2 = env.clone();
        env2.insert_group(out.clone());
        for r in &recs {
            let mut tc = TypeChecker::new(&env2, r.lparams.clone(), vec![]);
            tc.ensure_sort_of(&r.ty)?;
        }
        let mut env3 = env2.clone();
        env3.insert_group(recs.clone());
        for r in &recs {
            if let DeclKind::Rec { rules, .. } = &r.kind {
                for rule in rules {
                    let mut tc = TypeChecker::new(&env3, r.lparams.clone(), vec![]);
                    tc.infer(&rule.rhs)?;
                }
            }
        }
        let _ = &self.param_binders;
        out.extend(recs);
        Ok(out)
    }
}

/// Finds the nested occurrences of `block`; `None` when there are none.
pub fn eliminate(env: &Environment, block: &IndBlock) -> Result<Option<Nested>> {
    let names: Vec<Name> = block.types.iter().map(|t| t.name.clone()).collect();
    let nparams = block.nparams;
    let Some(t0) = block.types.first() else {
        return Ok(None);
    };
    // Parameters as locals.
    let mut tc = TypeChecker::new(env, block.lparams.clone(), vec![]);
    let mut params = Vec::new();
    let mut param_binders = Vec::new();
    let mut ty = t0.ty.clone();
    for _ in 0..nparams {
        let Kind::Pi(b, d, body) = ty.kind() else {
            return Ok(None);
        };
        let fv = tc.push_local(b.clone(), d.clone(), None);
        param_binders.push((b.clone(), d.clone()));
        ty = body.instantiate1(&fv);
        params.push(fv);
    }
    let level_args: Vec<Level> = block
        .lparams
        .iter()
        .map(|p| Level::Param(p.clone()))
        .collect();
    let mut auxs: Vec<Aux> = Vec::new();
    let mut aux_types: Vec<IndType> = Vec::new();
    let mut new_types: Vec<IndType> = Vec::new();
    // Ctor types still to translate: (owner index in new_types or aux, ctors).
    let mut work: Vec<(bool, usize)> = (0..block.types.len()).map(|i| (false, i)).collect();
    for t in &block.types {
        new_types.push(IndType {
            name: t.name.clone(),
            ty: t.ty.clone(),
            ctors: t.ctors.clone(),
        });
    }
    let pbs: Vec<(Binder, Expr, bool)> = param_binders
        .iter()
        .map(|(b, d)| (b.clone(), d.clone(), true))
        .collect();
    let mut changed = false;
    while let Some((is_aux, i)) = work.pop() {
        let ctors = if is_aux {
            aux_types[i].ctors.clone()
        } else {
            new_types[i].ctors.clone()
        };
        let mut out = Vec::new();
        for (cn, cty) in ctors {
            let (bs, body) = open(&cty, &params)?;
            let mut created = Vec::new();
            let body2 = rewrite(&body, &mut |x: &Expr| {
                let (h, args) = x.unfold_apps();
                let Kind::Const(j, ls) = h.kind() else {
                    return Ok(None);
                };
                let Some(DeclKind::Inductive {
                    nparams: jn,
                    ctors: jctors,
                    ..
                }) = env.get(j).map(|d| d.kind.clone())
                else {
                    return Ok(None);
                };
                if args.len() < jn {
                    return Ok(None);
                }
                let mentions = |e: &Expr| {
                    e.mentions_any(&names) || auxs.iter().any(|a| e.mentions_const(&a.name))
                };
                if !args[..jn].iter().any(mentions) {
                    return Ok(None);
                }
                if args[..jn].iter().any(|a| !a.is_closed()) {
                    return refuse(format!(
                        "constructor `{cn}`: a nested occurrence of `{j}` depends on a field"
                    ));
                }
                let k = match auxs
                    .iter()
                    .position(|a| &a.ind == j && a.args[..] == args[..jn] && a.levels[..] == ls[..])
                {
                    Some(k) => k,
                    None => {
                        let k = auxs.len();
                        let name: Name = format!("{}._nested_{}", t0.name, k + 1).into();
                        if env.contains(&name) {
                            return refuse(format!("`{name}` is already declared"));
                        }
                        let jd = env.get(j).unwrap();
                        // aux : Π P, (J As)'s remaining type
                        let mut jt = jd.ty.instantiate_levels(&jd.lparams, ls);
                        for a in &args[..jn] {
                            let Kind::Pi(_, _, b) = jt.kind() else {
                                return refuse("nested inductive: bad parameter count");
                            };
                            jt = b.instantiate1(a);
                        }
                        let mut actors = Vec::new();
                        for c in &jctors {
                            let cd = env.get(c).unwrap();
                            let mut ct = cd.ty.instantiate_levels(&cd.lparams, ls);
                            for a in &args[..jn] {
                                let Kind::Pi(_, _, b) = ct.kind() else {
                                    return refuse("nested inductive: bad constructor");
                                };
                                ct = b.instantiate1(a);
                            }
                            let short = c.rsplit('.').next().unwrap_or(c);
                            actors.push((
                                Name::from(format!("{name}.{short}")),
                                close(&pbs, &params, ct),
                            ));
                        }
                        auxs.push(Aux {
                            ind: j.clone(),
                            levels: ls.to_vec(),
                            args: args[..jn].to_vec(),
                            name: name.clone(),
                        });
                        aux_types.push(IndType {
                            name,
                            ty: close(&pbs, &params, jt),
                            ctors: actors,
                        });
                        created.push(k);
                        k
                    }
                };
                // aux P idx
                let mut r = Expr::apps(
                    Expr::cnst(auxs[k].name.clone(), level_args.clone()),
                    params.iter().cloned(),
                );
                r = Expr::apps(r, args[jn..].iter().cloned());
                Ok(Some(r))
            })?;
            if body2 != body {
                changed = true;
            }
            for k in created {
                work.push((true, k));
            }
            out.push((cn, close(&bs, &params, body2)));
        }
        if is_aux {
            aux_types[i].ctors = out;
        } else {
            new_types[i].ctors = out;
        }
    }
    if !changed {
        return Ok(None);
    }
    let mut types = new_types;
    types.extend(aux_types);
    Ok(Some(Nested {
        block: IndBlock {
            lparams: block.lparams.clone(),
            nparams,
            types,
        },
        original: block.clone(),
        params,
        auxs,
        param_binders,
    }))
}
