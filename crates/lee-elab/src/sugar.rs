//! Surface sugar that becomes ordinary syntax before elaboration: `do`
//! blocks and string interpolation.

use crate::elab::{err, EResult};
use lee_syntax::ast::{
    Arg, Arm, Binder, BinderKind, DoStmt, Expr, ExprKind, InterpPart, Mult, Pattern, Pos,
};

fn mk(pos: Pos, kind: ExprKind) -> Expr {
    Expr { pos, kind }
}

fn ident(pos: Pos, n: &str) -> Expr {
    mk(pos, ExprKind::Ident(n.into(), None))
}

fn app(pos: Pos, f: Expr, args: Vec<Expr>) -> Expr {
    mk(
        pos,
        ExprKind::App(Box::new(f), args.into_iter().map(Arg::Pos).collect()),
    )
}

fn binder(name: &str, ty: Option<Expr>, pos: Pos) -> Binder {
    Binder {
        name: name.into(),
        ty,
        kind: BinderKind::Explicit,
        mult: Mult::Many,
        pos,
    }
}

/// `throw e`, `IO.throw e`, `IO.exit n`: no value to infer a type from.
fn is_throw(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::App(f, _) => is_throw(f),
        ExprKind::Ident(n, _) => matches!(n.as_str(), "throw" | "IO.throw" | "IO.exit" | "exit"),
        _ => false,
    }
}

/// `Monad.bind x (fun pat => rest)`.
fn bind(pos: Pos, x: Expr, pat: &Pattern, ty: Option<Expr>, rest: Expr) -> Expr {
    let k = match pat {
        Pattern::Var(n, _) => mk(pos, ExprKind::Lam(vec![binder(n, ty, pos)], Box::new(rest))),
        Pattern::Wild(_) => mk(
            pos,
            ExprKind::Lam(vec![binder("_", ty, pos)], Box::new(rest)),
        ),
        p => mk(
            pos,
            ExprKind::LamMatch(vec![Arm {
                pats: vec![p.clone()],
                rhs: rest,
                pos,
            }]),
        ),
    };
    app(pos, ident(pos, "Monad.bind"), vec![x, k])
}

fn pure_unit(pos: Pos) -> Expr {
    app(pos, ident(pos, "pure"), vec![ident(pos, "Unit.unit")])
}

/// The mutable variables `vs` as one value: `()`, `x`, or `(x, y, …)`.
fn tuple(vs: &[String], pos: Pos) -> Expr {
    match vs {
        [] => ident(pos, "Unit.unit"),
        [x] => ident(pos, x),
        _ => mk(
            pos,
            ExprKind::Tuple(vs.iter().map(|v| ident(pos, v)).collect()),
        ),
    }
}

fn tuple_pat(vs: &[String], pos: Pos) -> Pattern {
    match vs {
        [] => Pattern::Wild(pos),
        [x] => Pattern::Var(x.clone(), pos),
        [x, rest @ ..] => Pattern::Anon(
            vec![Pattern::Var(x.clone(), pos), tuple_pat(rest, pos)],
            pos,
        ),
    }
}

fn pure_of(e: Expr, pos: Pos) -> DoStmt {
    DoStmt::Expr(app(pos, ident(pos, "pure"), vec![e]))
}

/// The variables of `mutv` that `stmts` assign.
fn assigned(stmts: &[DoStmt], mutv: &[String], out: &mut Vec<String>) {
    for s in stmts {
        match s {
            DoStmt::Assign { name, .. } => {
                if mutv.contains(name) && !out.contains(name) {
                    out.push(name.clone());
                }
            }
            DoStmt::Bind {
                pat: Pattern::Var(name, _),
                ..
            } => {
                if mutv.contains(name) && !out.contains(name) {
                    out.push(name.clone());
                }
            }
            DoStmt::If { then, els, .. } => {
                assigned(then, mutv, out);
                if let Some(e) = els {
                    assigned(e, mutv, out);
                }
            }
            DoStmt::For { body, .. } => assigned(body, mutv, out),
            DoStmt::Match { arms, .. } => {
                for (_, b, _) in arms {
                    assigned(b, mutv, out);
                }
            }
            _ => {}
        }
    }
    // Keep the order of declaration.
    out.sort_by_key(|v| mutv.iter().position(|m| m == v));
}

/// Does the block end by leaving it: `return`, `break` or `continue`?
fn exits(stmts: &[DoStmt]) -> bool {
    matches!(
        stmts.last(),
        Some(DoStmt::Return(..) | DoStmt::Break(_) | DoStmt::Continue(_))
    )
}

fn with_rest(mut b: Vec<DoStmt>, rest: &[DoStmt]) -> Vec<DoStmt> {
    b.extend(rest.iter().cloned());
    b
}

/// The `for` body being desugared: its state is the loop's variables, and
/// `(r, vars)` with `r : Option _` when the body may `return`.
#[derive(Clone)]
struct Loop {
    vs: Vec<String>,
    has_ret: bool,
}

#[derive(Clone)]
struct Ctx {
    mutv: Vec<String>,
    lp: Option<Loop>,
}

impl Ctx {
    fn with_mutv(&self, mutv: Vec<String>) -> Ctx {
        Ctx {
            mutv,
            lp: self.lp.clone(),
        }
    }
}

/// Desugars a `do` block. Mutable variables are rebound by `let`; branches
/// and loop bodies that assign them return them as a tuple. A branch that
/// ends with `return`, `break` or `continue` exits: the statements after
/// the branch go to the other branches.
pub fn desugar_do(stmts: &[DoStmt], pos: Pos) -> EResult<Expr> {
    let mut n = 0;
    let stmts = lift_stmts(stmts.to_vec(), &mut n);
    go(
        &stmts,
        &Ctx {
            mutv: vec![],
            lp: None,
        },
        pos,
    )
}

fn ctor(pos: Pos, n: &str, args: Vec<Expr>) -> Expr {
    app(pos, ident(pos, n), args)
}

/// `pure (ForInStep.k state)` for the loop `lp`; `ret` is the returned value.
fn step(pos: Pos, lp: &Loop, k: &str, ret: Option<Expr>) -> Expr {
    let vs = tuple(&lp.vs, pos);
    let st = if lp.has_ret {
        let r = match ret {
            Some(e) => ctor(pos, "Option.some", vec![e]),
            None => ident(pos, "Option.none"),
        };
        mk(pos, ExprKind::Tuple(vec![r, vs]))
    } else {
        vs
    };
    app(pos, ident(pos, "pure"), vec![ctor(pos, k, vec![st])])
}

fn go(stmts: &[DoStmt], cx: &Ctx, pos: Pos) -> EResult<Expr> {
    let mutv = &cx.mutv;
    let Some((first, rest)) = stmts.split_first() else {
        return Ok(pure_unit(pos));
    };
    let last = rest.is_empty();
    match first {
        DoStmt::Let {
            name,
            ty,
            val,
            mutable,
            pos,
        } => {
            let mut mv = mutv.to_vec();
            if *mutable {
                mv.push(name.clone());
            } else {
                mv.retain(|m| m != name);
            }
            let body = go(rest, &cx.with_mutv(mv), *pos)?;
            Ok(mk(
                *pos,
                ExprKind::Let(
                    name.clone(),
                    vec![],
                    ty.clone().map(Box::new),
                    Box::new(val.clone()),
                    Box::new(body),
                ),
            ))
        }
        DoStmt::Assign { name, val, pos } => {
            if !mutv.contains(name) {
                return err(*pos, format!("`{name}` is not a `let mut` variable"));
            }
            let body = go(rest, cx, *pos)?;
            Ok(mk(
                *pos,
                ExprKind::Let(
                    name.clone(),
                    vec![],
                    None,
                    Box::new(val.clone()),
                    Box::new(body),
                ),
            ))
        }
        DoStmt::Bind { pat, ty, val, pos } => {
            if last {
                return err(*pos, "a `do` block cannot end with `←`");
            }
            let body = go(rest, cx, *pos)?;
            Ok(bind(*pos, val.clone(), pat, ty.clone(), body))
        }
        DoStmt::Return(e, rpos) => {
            if !last {
                return err(*rpos, "statements after `return` never run");
            }
            let e = e.clone().unwrap_or_else(|| ident(*rpos, "Unit.unit"));
            Ok(match &cx.lp {
                Some(lp) => step(*rpos, lp, "ForInStep.done", Some(e)),
                None => app(*rpos, ident(*rpos, "pure"), vec![e]),
            })
        }
        DoStmt::Break(bpos) | DoStmt::Continue(bpos) => {
            let what = if matches!(first, DoStmt::Break(_)) {
                "break"
            } else {
                "continue"
            };
            if !last {
                return err(*bpos, format!("statements after `{what}` never run"));
            }
            let Some(lp) = &cx.lp else {
                return err(*bpos, format!("`{what}` outside a `for` loop"));
            };
            let k = if what == "break" {
                "ForInStep.done"
            } else {
                "ForInStep.yield"
            };
            Ok(step(*bpos, lp, k, None))
        }
        DoStmt::Expr(e) => {
            if last {
                Ok(e.clone())
            } else {
                let body = go(rest, cx, e.pos)?;
                // A `throw` statement has no value to infer its type from
                // (`if bad then throw "…"`): it is `Unit`, as in Lean.
                let ty = is_throw(e).then(|| mk(e.pos, ExprKind::Ident("Unit".into(), None)));
                Ok(bind(e.pos, e.clone(), &Pattern::Wild(e.pos), ty, body))
            }
        }
        DoStmt::If {
            cond,
            then,
            els,
            pos,
        } => {
            let els_v = els.clone().unwrap_or_default();
            let ifx = |t: Expr, e: Expr| {
                mk(
                    *pos,
                    ExprKind::If(Box::new(cond.clone()), Box::new(t), Box::new(e)),
                )
            };
            if exits(then) || exits(&els_v) {
                let t = if exits(then) {
                    then.clone()
                } else {
                    with_rest(then.clone(), rest)
                };
                let e = if exits(&els_v) {
                    els_v.clone()
                } else {
                    with_rest(els_v.clone(), rest)
                };
                return Ok(ifx(go(&t, cx, *pos)?, go(&e, cx, *pos)?));
            }
            if last {
                return Ok(ifx(go(then, cx, *pos)?, go(&els_v, cx, *pos)?));
            }
            let mut vs = Vec::new();
            assigned(then, mutv, &mut vs);
            assigned(&els_v, mutv, &mut vs);
            // The branches compute values, they do not leave the loop.
            let inner = Ctx {
                mutv: mutv.clone(),
                lp: None,
            };
            let t = with_rest(then.clone(), &[pure_of(tuple(&vs, *pos), *pos)]);
            let e = with_rest(els_v, &[pure_of(tuple(&vs, *pos), *pos)]);
            let x = ifx(go(&t, &inner, *pos)?, go(&e, &inner, *pos)?);
            let body = go(rest, cx, *pos)?;
            Ok(bind(*pos, x, &tuple_pat(&vs, *pos), None, body))
        }
        DoStmt::Match { discrs, arms, pos } => {
            let any_exit = arms.iter().any(|(_, b, _)| exits(b));
            let mut vs = Vec::new();
            if !any_exit && !last {
                for (_, b, _) in arms {
                    assigned(b, mutv, &mut vs);
                }
            }
            let inner = Ctx {
                mutv: mutv.clone(),
                lp: None,
            };
            let mut out = Vec::new();
            for (pats, body, apos) in arms {
                let rhs = if any_exit {
                    let b = if exits(body) {
                        body.clone()
                    } else {
                        with_rest(body.clone(), rest)
                    };
                    go(&b, cx, *apos)?
                } else if last {
                    go(body, cx, *apos)?
                } else {
                    go(
                        &with_rest(body.clone(), &[pure_of(tuple(&vs, *apos), *apos)]),
                        &inner,
                        *apos,
                    )?
                };
                out.push(Arm {
                    pats: pats.clone(),
                    rhs,
                    pos: *apos,
                });
            }
            let x = mk(*pos, ExprKind::Match(discrs.clone(), None, out));
            if any_exit || last {
                return Ok(x);
            }
            let body = go(rest, cx, *pos)?;
            Ok(bind(*pos, x, &tuple_pat(&vs, *pos), None, body))
        }
        DoStmt::For {
            pat,
            coll,
            body,
            pos,
        } => {
            let mut vs = Vec::new();
            assigned(body, mutv, &mut vs);
            let has_ret = contains_return(body);
            let lp = Loop {
                vs: vs.clone(),
                has_ret,
            };
            let body_cx = Ctx {
                mutv: mutv.clone(),
                lp: Some(lp),
            };
            // `coll.forIn init (fun pat state => do body; continue)`
            let step_body = go(
                &with_rest(body.clone(), &[DoStmt::Continue(*pos)]),
                &body_cx,
                *pos,
            )?;
            let r = "_r✝";
            let state_pat = if has_ret {
                Pattern::Anon(
                    vec![Pattern::Var(r.into(), *pos), tuple_pat(&vs, *pos)],
                    *pos,
                )
            } else {
                tuple_pat(&vs, *pos)
            };
            let init = if has_ret {
                mk(
                    *pos,
                    ExprKind::Tuple(vec![ident(*pos, "Option.none"), tuple(&vs, *pos)]),
                )
            } else {
                tuple(&vs, *pos)
            };
            let stepf = mk(
                *pos,
                ExprKind::LamMatch(vec![Arm {
                    pats: vec![pat.clone(), state_pat.clone()],
                    rhs: step_body,
                    pos: *pos,
                }]),
            );
            let f = mk(*pos, ExprKind::Proj(Box::new(coll.clone()), "forIn".into()));
            let x = app(*pos, f, vec![init, stepf]);
            let after = if last {
                vec![DoStmt::Expr(pure_unit(*pos))]
            } else {
                rest.to_vec()
            };
            let mut k = go(&after, cx, *pos)?;
            if has_ret {
                // `match r with | some v => return v | none => rest`
                let v = "_v✝";
                let ret = go(&[DoStmt::Return(Some(ident(*pos, v)), *pos)], cx, *pos)?;
                k = mk(
                    *pos,
                    ExprKind::Match(
                        vec![ident(*pos, r)],
                        None,
                        vec![
                            Arm {
                                pats: vec![Pattern::Ctor(
                                    "Option.some".into(),
                                    vec![Pattern::Var(v.into(), *pos)],
                                    *pos,
                                )],
                                rhs: ret,
                                pos: *pos,
                            },
                            Arm {
                                pats: vec![Pattern::Ctor("Option.none".into(), vec![], *pos)],
                                rhs: k,
                                pos: *pos,
                            },
                        ],
                    ),
                );
            }
            Ok(bind(*pos, x, &state_pat, None, k))
        }
    }
}

fn contains_return(stmts: &[DoStmt]) -> bool {
    stmts.iter().any(|s| match s {
        DoStmt::Return(..) => true,
        DoStmt::If { then, els, .. } => {
            contains_return(then) || els.as_ref().is_some_and(|e| contains_return(e))
        }
        DoStmt::Match { arms, .. } => arms.iter().any(|(_, b, _)| contains_return(b)),
        DoStmt::For { body, .. } => contains_return(body),
        _ => false,
    })
}

/// `s!"a{x}b"` is `"a" ++ toString x ++ "b"`.
pub fn desugar_interp(parts: &[InterpPart], pos: Pos) -> Expr {
    let mut acc: Option<Expr> = None;
    for p in parts {
        let e = match p {
            InterpPart::Str(s) => mk(pos, ExprKind::Str(s.clone())),
            InterpPart::Expr(e) => app(e.pos, ident(e.pos, "toString"), vec![e.clone()]),
        };
        acc = Some(match acc {
            None => e,
            Some(a) => mk(pos, ExprKind::BinOp("++", Box::new(a), Box::new(e))),
        });
    }
    acc.unwrap_or_else(|| mk(pos, ExprKind::Str(String::new())))
}

// ---- nested actions `(← e)` ----------------------------------------------------

/// Replaces each `(← e)` in `e` (innermost and leftmost first) by a fresh
/// name, recording `name ← e`. Not under binders or nested `do` blocks:
/// there the action would run once per call, which is not what the
/// statement says.
fn lift_expr(e: Expr, n: &mut usize, out: &mut Vec<DoStmt>) -> Expr {
    let pos = e.pos;
    let mut go = |x: Expr, out: &mut Vec<DoStmt>| lift_expr(x, n, out);
    let kind = match e.kind {
        ExprKind::Lift(x) => {
            let x = go(*x, out);
            *n += 1;
            let name = format!("_lift{n}✝");
            out.push(DoStmt::Bind {
                pat: Pattern::Var(name.clone(), pos),
                ty: None,
                val: x,
                pos,
            });
            ExprKind::Ident(name, None)
        }
        ExprKind::App(f, args) => {
            let f = go(*f, out);
            let args = args
                .into_iter()
                .map(|a| match a {
                    Arg::Pos(x) => Arg::Pos(go(x, out)),
                    Arg::Named(s, x) => Arg::Named(s, go(x, out)),
                })
                .collect();
            ExprKind::App(Box::new(f), args)
        }
        ExprKind::BinOp(op, a, b) => {
            let a = go(*a, out);
            let b = go(*b, out);
            ExprKind::BinOp(op, Box::new(a), Box::new(b))
        }
        ExprKind::UnOp(op, a) => ExprKind::UnOp(op, Box::new(go(*a, out))),
        ExprKind::Proj(a, f) => ExprKind::Proj(Box::new(go(*a, out)), f),
        ExprKind::Ascribe(a, t) => ExprKind::Ascribe(Box::new(go(*a, out)), t),
        ExprKind::Tuple(xs) => ExprKind::Tuple(xs.into_iter().map(|x| go(x, out)).collect()),
        ExprKind::List(xs) => ExprKind::List(xs.into_iter().map(|x| go(x, out)).collect()),
        ExprKind::Anon(xs) => ExprKind::Anon(xs.into_iter().map(|x| go(x, out)).collect()),
        ExprKind::Interp(ps) => ExprKind::Interp(
            ps.into_iter()
                .map(|p| match p {
                    InterpPart::Expr(x) => InterpPart::Expr(go(x, out)),
                    p => p,
                })
                .collect(),
        ),
        // Only the condition runs unconditionally.
        ExprKind::If(c, t, f) => ExprKind::If(Box::new(go(*c, out)), t, f),
        ExprKind::Match(ds, m, arms) => {
            ExprKind::Match(ds.into_iter().map(|x| go(x, out)).collect(), m, arms)
        }
        k => k,
    };
    Expr { pos, kind }
}

/// Lifts the nested actions of each statement into binds before it.
fn lift_stmts(stmts: Vec<DoStmt>, n: &mut usize) -> Vec<DoStmt> {
    let mut res = Vec::new();
    for st in stmts {
        let mut pre = Vec::new();
        let st = match st {
            DoStmt::Let {
                name,
                ty,
                val,
                mutable,
                pos,
            } => DoStmt::Let {
                name,
                ty,
                val: lift_expr(val, n, &mut pre),
                mutable,
                pos,
            },
            DoStmt::Bind { pat, ty, val, pos } => DoStmt::Bind {
                pat,
                ty,
                val: lift_expr(val, n, &mut pre),
                pos,
            },
            DoStmt::Assign { name, val, pos } => DoStmt::Assign {
                name,
                val: lift_expr(val, n, &mut pre),
                pos,
            },
            DoStmt::Expr(e) => DoStmt::Expr(lift_expr(e, n, &mut pre)),
            DoStmt::If {
                cond,
                then,
                els,
                pos,
            } => DoStmt::If {
                cond: lift_expr(cond, n, &mut pre),
                then: lift_stmts(then, n),
                els: els.map(|b| lift_stmts(b, n)),
                pos,
            },
            DoStmt::For {
                pat,
                coll,
                body,
                pos,
            } => DoStmt::For {
                pat,
                coll: lift_expr(coll, n, &mut pre),
                body: lift_stmts(body, n),
                pos,
            },
            DoStmt::Match { discrs, arms, pos } => DoStmt::Match {
                discrs: discrs
                    .into_iter()
                    .map(|d| lift_expr(d, n, &mut pre))
                    .collect(),
                arms: arms
                    .into_iter()
                    .map(|(p, b, q)| (p, lift_stmts(b, n), q))
                    .collect(),
                pos,
            },
            DoStmt::Return(e, pos) => DoStmt::Return(e.map(|e| lift_expr(e, n, &mut pre)), pos),
            s => s,
        };
        res.extend(pre);
        res.push(st);
    }
    res
}
