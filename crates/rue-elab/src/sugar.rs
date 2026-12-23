//! Surface sugar that becomes ordinary syntax before elaboration: `do`
//! blocks and string interpolation.

use crate::elab::{err, EResult};
use rue_syntax::ast::{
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
        _ => mk(pos, ExprKind::Tuple(vs.iter().map(|v| ident(pos, v)).collect())),
    }
}

fn tuple_pat(vs: &[String], pos: Pos) -> Pattern {
    match vs {
        [] => Pattern::Wild(pos),
        [x] => Pattern::Var(x.clone(), pos),
        [x, rest @ ..] => Pattern::Anon(vec![Pattern::Var(x.clone(), pos), tuple_pat(rest, pos)], pos),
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
            DoStmt::Bind { pat: Pattern::Var(name, _), .. } => {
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

fn ends_with_return(stmts: &[DoStmt]) -> bool {
    matches!(stmts.last(), Some(DoStmt::Return(..)))
}

fn with_rest(mut b: Vec<DoStmt>, rest: &[DoStmt]) -> Vec<DoStmt> {
    b.extend(rest.iter().cloned());
    b
}

/// Desugars a `do` block. Mutable variables are rebound by `let`; branches
/// and loop bodies that assign them return them as a tuple. A branch that
/// ends with `return` exits: the statements after the branch go to the
/// other branches.
pub fn desugar_do(stmts: &[DoStmt], pos: Pos) -> EResult<Expr> {
    go(stmts, &[], pos)
}

fn go(stmts: &[DoStmt], mutv: &[String], pos: Pos) -> EResult<Expr> {
    let Some((first, rest)) = stmts.split_first() else {
        return Ok(pure_unit(pos));
    };
    let last = rest.is_empty();
    match first {
        DoStmt::Let { name, ty, val, mutable, pos } => {
            let mut mv = mutv.to_vec();
            if *mutable {
                mv.push(name.clone());
            } else {
                mv.retain(|m| m != name);
            }
            let body = go(rest, &mv, *pos)?;
            Ok(mk(
                *pos,
                ExprKind::Let(name.clone(), vec![], ty.clone().map(Box::new), Box::new(val.clone()), Box::new(body)),
            ))
        }
        DoStmt::Assign { name, val, pos } => {
            if !mutv.contains(name) {
                return err(*pos, format!("`{name}` is not a `let mut` variable"));
            }
            let body = go(rest, mutv, *pos)?;
            Ok(mk(*pos, ExprKind::Let(name.clone(), vec![], None, Box::new(val.clone()), Box::new(body))))
        }
        DoStmt::Bind { pat, ty, val, pos } => {
            if last {
                return err(*pos, "a `do` block cannot end with `←`");
            }
            let body = go(rest, mutv, *pos)?;
            Ok(bind(*pos, val.clone(), pat, ty.clone(), body))
        }
        DoStmt::Return(e, rpos) => {
            if !last {
                return err(*rpos, "statements after `return` never run");
            }
            Ok(match e {
                Some(e) => app(*rpos, ident(*rpos, "pure"), vec![e.clone()]),
                None => pure_unit(*rpos),
            })
        }
        DoStmt::Expr(e) => {
            if last {
                Ok(e.clone())
            } else {
                let body = go(rest, mutv, e.pos)?;
                Ok(bind(e.pos, e.clone(), &Pattern::Wild(e.pos), None, body))
            }
        }
        DoStmt::If { cond, then, els, pos } => {
            let els_v = els.clone().unwrap_or_default();
            let ifx = |t: Expr, e: Expr| mk(*pos, ExprKind::If(Box::new(cond.clone()), Box::new(t), Box::new(e)));
            if ends_with_return(then) || ends_with_return(&els_v) {
                let t = if ends_with_return(then) { then.clone() } else { with_rest(then.clone(), rest) };
                let e = if ends_with_return(&els_v) { els_v.clone() } else { with_rest(els_v.clone(), rest) };
                return Ok(ifx(go(&t, mutv, *pos)?, go(&e, mutv, *pos)?));
            }
            if last {
                return Ok(ifx(go(then, mutv, *pos)?, go(&els_v, mutv, *pos)?));
            }
            let mut vs = Vec::new();
            assigned(then, mutv, &mut vs);
            assigned(&els_v, mutv, &mut vs);
            let t = with_rest(then.clone(), &[pure_of(tuple(&vs, *pos), *pos)]);
            let e = with_rest(els_v, &[pure_of(tuple(&vs, *pos), *pos)]);
            let x = ifx(go(&t, mutv, *pos)?, go(&e, mutv, *pos)?);
            let body = go(rest, mutv, *pos)?;
            Ok(bind(*pos, x, &tuple_pat(&vs, *pos), None, body))
        }
        DoStmt::Match { discrs, arms, pos } => {
            let any_ret = arms.iter().any(|(_, b, _)| ends_with_return(b));
            let mut vs = Vec::new();
            if !any_ret && !last {
                for (_, b, _) in arms {
                    assigned(b, mutv, &mut vs);
                }
            }
            let mut out = Vec::new();
            for (pats, body, apos) in arms {
                let b = if any_ret {
                    if ends_with_return(body) { body.clone() } else { with_rest(body.clone(), rest) }
                } else if last {
                    body.clone()
                } else {
                    with_rest(body.clone(), &[pure_of(tuple(&vs, *apos), *apos)])
                };
                out.push(Arm { pats: pats.clone(), rhs: go(&b, mutv, *apos)?, pos: *apos });
            }
            let x = mk(*pos, ExprKind::Match(discrs.clone(), None, out));
            if any_ret || last {
                return Ok(x);
            }
            let body = go(rest, mutv, *pos)?;
            Ok(bind(*pos, x, &tuple_pat(&vs, *pos), None, body))
        }
        DoStmt::For { pat, coll, body, pos } => {
            if contains_return(body) {
                return err(*pos, "`return` inside `for` is not supported yet; use a recursive function");
            }
            let mut vs = Vec::new();
            assigned(body, mutv, &mut vs);
            // `coll.forIn vs (fun pat vs => do body; pure vs)`
            let step_body = go(&with_rest(body.clone(), &[pure_of(tuple(&vs, *pos), *pos)]), mutv, *pos)?;
            let step = mk(
                *pos,
                ExprKind::LamMatch(vec![Arm { pats: vec![pat.clone(), tuple_pat(&vs, *pos)], rhs: step_body, pos: *pos }]),
            );
            let f = mk(*pos, ExprKind::Proj(Box::new(coll.clone()), "forIn".into()));
            let x = app(*pos, f, vec![tuple(&vs, *pos), step]);
            if last {
                return Ok(app(*pos, ident(*pos, "Monad.bind"), vec![x, mk(*pos, ExprKind::Lam(vec![binder("_", None, *pos)], Box::new(pure_unit(*pos))))]));
            }
            let body = go(rest, mutv, *pos)?;
            Ok(bind(*pos, x, &tuple_pat(&vs, *pos), None, body))
        }
    }
}

fn contains_return(stmts: &[DoStmt]) -> bool {
    stmts.iter().any(|s| match s {
        DoStmt::Return(..) => true,
        DoStmt::If { then, els, .. } => contains_return(then) || els.as_ref().is_some_and(|e| contains_return(e)),
        DoStmt::Match { arms, .. } => arms.iter().any(|(_, b, _)| contains_return(b)),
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
