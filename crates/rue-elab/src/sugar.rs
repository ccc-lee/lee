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

/// Desugars a `do` block. Mutable variables, `for` loops and early `return`
/// arrive in M4.
pub fn desugar_do(stmts: &[DoStmt], pos: Pos) -> EResult<Expr> {
    let Some((first, rest)) = stmts.split_first() else {
        return err(pos, "empty `do` block");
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
            if *mutable {
                return err(*pos, "`let mut` arrives in M4");
            }
            if last {
                return err(*pos, "a `do` block cannot end with `let`");
            }
            let body = desugar_do(rest, *pos)?;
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
        DoStmt::Bind { pat, ty, val, pos } => {
            if last {
                return err(*pos, "a `do` block cannot end with `←`");
            }
            let body = desugar_do(rest, *pos)?;
            Ok(bind(*pos, val.clone(), pat, ty.clone(), body))
        }
        DoStmt::Assign { pos, .. } => err(*pos, "assignment to `mut` variables arrives in M4"),
        DoStmt::For { pos, .. } => err(*pos, "`for` loops arrive in M4"),
        DoStmt::Return(e, rpos) => {
            if !last {
                return err(
                    *rpos,
                    "early `return` arrives in M4; `return` must be the last statement",
                );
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
                let body = desugar_do(rest, e.pos)?;
                Ok(bind(e.pos, e.clone(), &Pattern::Wild(e.pos), None, body))
            }
        }
        DoStmt::If {
            cond,
            then,
            els,
            pos,
        } => {
            let t = desugar_do(then, *pos)?;
            let e = match els {
                Some(els) => desugar_do(els, *pos)?,
                None => pure_unit(*pos),
            };
            let x = mk(
                *pos,
                ExprKind::If(Box::new(cond.clone()), Box::new(t), Box::new(e)),
            );
            if last {
                Ok(x)
            } else {
                let body = desugar_do(rest, *pos)?;
                Ok(bind(*pos, x, &Pattern::Wild(*pos), None, body))
            }
        }
        DoStmt::Match { discrs, arms, pos } => {
            let mut out = Vec::new();
            for (pats, body, apos) in arms {
                out.push(Arm {
                    pats: pats.clone(),
                    rhs: desugar_do(body, *apos)?,
                    pos: *apos,
                });
            }
            let x = mk(*pos, ExprKind::Match(discrs.clone(), None, out));
            if last {
                Ok(x)
            } else {
                let body = desugar_do(rest, *pos)?;
                Ok(bind(*pos, x, &Pattern::Wild(*pos), None, body))
            }
        }
    }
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
