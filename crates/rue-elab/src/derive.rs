//! `deriving BEq, Repr, Hashable, Inhabited`: instances written as syntax
//! and elaborated like the user's own. A recursive type gets a `partial
//! def` that sees its own instance through a local, as in Lean; such an
//! instance runs but cannot be unfolded in proofs.

use crate::decls::elab_decl;
use crate::elab::{err, EResult};
use crate::State;
use rue_core::env::DeclKind;
use rue_core::expr::{BinderInfo, Expr, Kind};
use rue_syntax::ast::{
    Arg, Arm, Binder, BinderKind, Decl, DefBody, DefKind, Expr as AExpr, ExprKind, Modifiers, Mult,
    Pattern, Pos,
};

fn mk(pos: Pos, kind: ExprKind) -> AExpr {
    AExpr { pos, kind }
}

fn ident(pos: Pos, n: &str) -> AExpr {
    mk(pos, ExprKind::Ident(n.into(), None))
}

fn app(pos: Pos, f: AExpr, args: Vec<AExpr>) -> AExpr {
    if args.is_empty() {
        return f;
    }
    mk(
        pos,
        ExprKind::App(Box::new(f), args.into_iter().map(Arg::Pos).collect()),
    )
}

fn str_lit(pos: Pos, s: &str) -> AExpr {
    mk(pos, ExprKind::Str(s.into()))
}

fn num(pos: Pos, n: usize) -> AExpr {
    mk(pos, ExprKind::Num(n.to_string()))
}

fn binop(pos: Pos, op: &'static str, a: AExpr, b: AExpr) -> AExpr {
    mk(pos, ExprKind::BinOp(op, Box::new(a), Box::new(b)))
}

fn binder(name: &str, ty: Option<AExpr>, kind: BinderKind, pos: Pos) -> Binder {
    Binder {
        name: name.into(),
        ty,
        kind,
        mult: Mult::Many,
        pos,
    }
}

/// A constructor as the derived code sees it.
struct CtorInfo {
    name: String,
    /// Explicit fields only (the ones patterns bind), and whether each
    /// mentions the type itself.
    fields: Vec<bool>,
}

struct TypeInfo {
    full: String,
    pos: Pos,
    /// The parameters as implicit binders.
    params: Vec<Binder>,
    /// Parameters that are types: they get an instance of the class.
    type_params: Vec<String>,
    ctors: Vec<CtorInfo>,
    recursive: bool,
    /// Field names, for a structure.
    struct_fields: Option<Vec<String>>,
}

impl TypeInfo {
    /// `T a b`
    fn applied(&self) -> AExpr {
        let args = self
            .params
            .iter()
            .map(|b| ident(self.pos, &b.name))
            .collect();
        app(self.pos, ident(self.pos, &self.full), args)
    }

    /// The parameters, then `[C α]` for each type parameter.
    fn binders(&self, class: &str) -> Vec<Binder> {
        let mut bs = self.params.clone();
        for t in &self.type_params {
            let ty = app(self.pos, ident(self.pos, class), vec![ident(self.pos, t)]);
            bs.push(binder("", Some(ty), BinderKind::Instance, self.pos));
        }
        bs
    }
}

fn info(
    st: &State,
    short: &str,
    binders: &[Binder],
    struct_fields: Option<Vec<String>>,
    pos: Pos,
) -> EResult<TypeInfo> {
    let full = st.full_name(short);
    let Some(d) = st.env.get(&full) else {
        return err(pos, format!("unknown type `{full}`"));
    };
    let DeclKind::Inductive { ctors, nparams, .. } = &d.kind else {
        return err(pos, format!("`{full}` is not an inductive type"));
    };
    if *nparams != binders.len() {
        return err(pos, "`deriving` needs every parameter written as a binder");
    }
    // Which parameters are types, from the kernel's view of the type.
    let mut type_params = Vec::new();
    let mut t = d.ty.clone();
    for b in binders {
        let Kind::Pi(_, dom, body) = t.kind() else {
            break;
        };
        if matches!(dom.kind(), Kind::Sort(l) if !l.is_zero()) {
            type_params.push(b.name.clone());
        }
        t = body.instantiate1(&Expr::prop());
    }
    let mut out = Vec::new();
    let mut recursive = false;
    for c in ctors {
        let cd = st.env.get(c).unwrap();
        let mut t = cd.ty.clone();
        for _ in 0..*nparams {
            if let Kind::Pi(_, _, body) = t.kind() {
                t = body.instantiate1(&Expr::prop());
            }
        }
        let mut fields = Vec::new();
        while let Kind::Pi(b, dom, body) = t.kind() {
            let rec = mentions_const(dom, &full);
            recursive |= rec;
            if b.info == BinderInfo::Default {
                fields.push(rec);
            }
            t = body.instantiate1(&Expr::prop());
        }
        out.push(CtorInfo {
            name: c.to_string(),
            fields,
        });
    }
    let params = binders
        .iter()
        .map(|b| Binder {
            kind: BinderKind::Implicit,
            ..b.clone()
        })
        .collect();
    Ok(TypeInfo {
        full,
        pos,
        params,
        type_params,
        ctors: out,
        recursive,
        struct_fields,
    })
}

fn mentions_const(e: &Expr, n: &str) -> bool {
    match e.kind() {
        Kind::Const(c, _) => &**c == n,
        Kind::App(f, a) => mentions_const(f, n) || mentions_const(a, n),
        Kind::Pi(_, d, b) | Kind::Lam(_, d, b) => mentions_const(d, n) || mentions_const(b, n),
        Kind::Let(_, t, v, b) => {
            mentions_const(t, n) || mentions_const(v, n) || mentions_const(b, n)
        }
        Kind::Proj(s, _, x) => &**s == n || mentions_const(x, n),
        _ => false,
    }
}

fn vars(prefix: &str, n: usize) -> Vec<String> {
    (0..n).map(|i| format!("{prefix}{i}✝")).collect()
}

fn ctor_pat(c: &CtorInfo, names: &[String], pos: Pos) -> Pattern {
    Pattern::Ctor(
        c.name.clone(),
        names.iter().map(|n| Pattern::Var(n.clone(), pos)).collect(),
        pos,
    )
}

/// `def T.name {ps} [C α] (args : T ps) : ret := body`, recursive types as
/// `partial def` with `let _ : C (T ps) := ⟨T.name⟩` in front of the body.
fn helper(
    st: &mut State,
    ti: &TypeInfo,
    class: &str,
    name: &str,
    args: &[&str],
    ret: AExpr,
    body: AExpr,
) -> EResult<()> {
    let pos = ti.pos;
    let mut bs = ti.binders(class);
    for a in args {
        bs.push(binder(a, Some(ti.applied()), BinderKind::Explicit, pos));
    }
    let short = format!("{}.{name}", ti.full.rsplit('.').next().unwrap());
    let body = mk(
        pos,
        ExprKind::Ascribe(Box::new(body), Box::new(ret.clone())),
    );
    let body = if ti.recursive {
        let inst_ty = app(pos, ident(pos, class), vec![ti.applied()]);
        let val = mk(pos, ExprKind::Anon(vec![ident(pos, &short)]));
        // `(fun (_inst : C (T ps)) => body) ⟨T.name⟩`
        let f = mk(
            pos,
            ExprKind::Lam(
                vec![binder("_inst✝", Some(inst_ty), BinderKind::Explicit, pos)],
                Box::new(body),
            ),
        );
        app(pos, f, vec![val])
    } else {
        body
    };
    let d = Decl::Def {
        kind: if ti.recursive {
            DefKind::Partial
        } else {
            DefKind::Def
        },
        name: short,
        lparams: vec![],
        binders: bs,
        ty: Some(ret),
        unfold: vec![],
        body: DefBody::Expr(body),
        wheres: vec![],
        mods: no_mods(),
        pos,
    };
    elab_decl(st, &d)
}

fn no_mods() -> Modifiers {
    Modifiers {
        private: false,
        protected: false,
        attrs: vec![],
        termination: None,
        decreasing: None,
        ..Default::default()
    }
}

/// `instance {ps} [C α] : C (T ps) := val`
fn instance(st: &mut State, ti: &TypeInfo, class: &str, val: AExpr) -> EResult<()> {
    let pos = ti.pos;
    let d = Decl::Def {
        kind: DefKind::Instance,
        name: String::new(),
        lparams: vec![],
        binders: ti.binders(class),
        ty: Some(app(pos, ident(pos, class), vec![ti.applied()])),
        unfold: vec![],
        body: DefBody::Expr(val),
        wheres: vec![],
        mods: no_mods(),
        pos,
    };
    elab_decl(st, &d)
}

fn short_ctor(c: &str) -> &str {
    c.rsplit('.').next().unwrap_or(c)
}

fn derive_beq(st: &mut State, ti: &TypeInfo) -> EResult<()> {
    let pos = ti.pos;
    let mut arms = Vec::new();
    for c in &ti.ctors {
        let xs = vars("a", c.fields.len());
        let ys = vars("b", c.fields.len());
        let mut e = ident(pos, "true");
        for (x, y) in xs.iter().zip(&ys) {
            let eq = binop(pos, "==", ident(pos, x), ident(pos, y));
            e = if matches!(e.kind, ExprKind::Ident(ref n, _) if n == "true") {
                eq
            } else {
                binop(pos, "&&", e, eq)
            };
        }
        arms.push(Arm {
            pats: vec![ctor_pat(c, &xs, pos), ctor_pat(c, &ys, pos)],
            rhs: e,
            pos,
        });
    }
    if ti.ctors.len() != 1 {
        arms.push(Arm {
            pats: vec![Pattern::Wild(pos), Pattern::Wild(pos)],
            rhs: ident(pos, "false"),
            pos,
        });
    }
    let body = mk(
        pos,
        ExprKind::Match(vec![ident(pos, "x✝"), ident(pos, "y✝")], None, arms),
    );
    helper(
        st,
        ti,
        "BEq",
        "beqDerived",
        &["x✝", "y✝"],
        ident(pos, "Bool"),
        body,
    )?;
    let short = format!("{}.beqDerived", ti.full);
    instance(
        st,
        ti,
        "BEq",
        mk(pos, ExprKind::Anon(vec![ident(pos, &short)])),
    )
}

/// `instance T.decEqDerived (x y : T) : Decidable (x = y)`: a match on both,
/// fields compared in order; the proofs are `subst`/`rfl` and `cases`.
fn derive_deceq(st: &mut State, ti: &TypeInfo) -> EResult<()> {
    use rue_syntax::ast::{Tactic, TacticKind};
    let pos = ti.pos;
    let tac = |kind| Tactic { kind, pos };
    let by = |ts: Vec<Tactic>| mk(pos, ExprKind::By(ts));
    let lam = |n: &str, body: AExpr| {
        mk(
            pos,
            ExprKind::Lam(
                vec![binder(n, None, BinderKind::Explicit, pos)],
                Box::new(body),
            ),
        )
    };
    let is_true = |p: AExpr| app(pos, ident(pos, "Decidable.isTrue"), vec![p]);
    let is_false = |p: AExpr| app(pos, ident(pos, "Decidable.isFalse"), vec![p]);
    let fname = format!("{}.decEqDerived", ti.full);
    let mut arms = Vec::new();
    for (i, c) in ti.ctors.iter().enumerate() {
        for (j, d) in ti.ctors.iter().enumerate() {
            let xs = vars("a", c.fields.len());
            let ys = vars("b", d.fields.len());
            let rhs = if i != j {
                // Different constructors: the equation is impossible.
                is_false(lam(
                    "h✝",
                    by(vec![tac(TacticKind::Cases(ident(pos, "h✝"), vec![]))]),
                ))
            } else {
                let n = xs.len();
                let hs = vars("h", n);
                // Innermost: all fields equal.
                let mut substs: Vec<Tactic> = hs
                    .iter()
                    .map(|h| tac(TacticKind::Subst(h.clone())))
                    .collect();
                substs.push(tac(TacticKind::Rfl));
                let mut e = is_true(by(substs));
                for k in (0..n).rev() {
                    let eq = binop(pos, "=", ident(pos, &xs[k]), ident(pos, &ys[k]));
                    // A field that differs: from `h`, `cases` recovers it.
                    let neq = is_false(lam(
                        "h✝",
                        app(
                            pos,
                            ident(pos, &hs[k]),
                            vec![by(vec![
                                tac(TacticKind::Cases(ident(pos, "h✝"), vec![])),
                                tac(TacticKind::Rfl),
                            ])],
                        ),
                    ));
                    e = if c.fields[k] {
                        // A recursive field: the function being defined.
                        let inst = app(
                            pos,
                            ident(pos, &fname),
                            vec![ident(pos, &xs[k]), ident(pos, &ys[k])],
                        );
                        app(
                            pos,
                            mk(pos, ExprKind::Explicit("dite".into(), None)),
                            vec![
                                mk(pos, ExprKind::Hole),
                                eq,
                                inst,
                                lam(&hs[k], e),
                                lam(&hs[k], neq),
                            ],
                        )
                    } else {
                        app(
                            pos,
                            ident(pos, "dite"),
                            vec![eq, lam(&hs[k], e), lam(&hs[k], neq)],
                        )
                    };
                }
                e
            };
            arms.push(Arm {
                pats: vec![ctor_pat(c, &xs, pos), ctor_pat(d, &ys, pos)],
                rhs,
                pos,
            });
        }
    }
    let body = mk(
        pos,
        ExprKind::Match(vec![ident(pos, "x✝"), ident(pos, "y✝")], None, arms),
    );
    let mut bs = ti.binders("DecidableEq");
    for a in ["x✝", "y✝"] {
        bs.push(binder(a, Some(ti.applied()), BinderKind::Explicit, pos));
    }
    let ret = app(
        pos,
        ident(pos, "Decidable"),
        vec![binop(pos, "=", ident(pos, "x✝"), ident(pos, "y✝"))],
    );
    let d = Decl::Def {
        kind: DefKind::Instance,
        name: format!("{}.decEqDerived", ti.full.rsplit('.').next().unwrap()),
        lparams: vec![],
        binders: bs,
        ty: Some(ret),
        unfold: vec![],
        body: DefBody::Expr(body),
        wheres: vec![],
        mods: no_mods(),
        pos,
    };
    elab_decl(st, &d)
}

fn derive_repr(st: &mut State, ti: &TypeInfo) -> EResult<()> {
    let pos = ti.pos;
    let mut arms = Vec::new();
    let repr = |x: &str| app(pos, ident(pos, "Repr.repr"), vec![ident(pos, x)]);
    for c in &ti.ctors {
        let xs = vars("a", c.fields.len());
        let e = match &ti.struct_fields {
            Some(names) if names.len() == xs.len() => {
                // `{ x := 1, y := 2 }`
                let mut e = str_lit(pos, "{ ");
                for (i, (n, x)) in names.iter().zip(&xs).enumerate() {
                    let sep = if i == 0 { "" } else { ", " };
                    e = binop(pos, "++", e, str_lit(pos, &format!("{sep}{n} := ")));
                    e = binop(pos, "++", e, repr(x));
                }
                binop(pos, "++", e, str_lit(pos, " }"))
            }
            _ => {
                let head = format!("{}.{}", ti.full, short_ctor(&c.name));
                let mut e = str_lit(pos, &head);
                for x in &xs {
                    let arg = app(pos, ident(pos, "Repr.arg"), vec![repr(x)]);
                    e = binop(pos, "++", e, binop(pos, "++", str_lit(pos, " "), arg));
                }
                e
            }
        };
        arms.push(Arm {
            pats: vec![ctor_pat(c, &xs, pos)],
            rhs: e,
            pos,
        });
    }
    let body = mk(pos, ExprKind::Match(vec![ident(pos, "x✝")], None, arms));
    helper(
        st,
        ti,
        "Repr",
        "reprDerived",
        &["x✝"],
        ident(pos, "String"),
        body,
    )?;
    let short = format!("{}.reprDerived", ti.full);
    instance(
        st,
        ti,
        "Repr",
        mk(pos, ExprKind::Anon(vec![ident(pos, &short)])),
    )
}

fn derive_hashable(st: &mut State, ti: &TypeInfo) -> EResult<()> {
    let pos = ti.pos;
    let mut arms = Vec::new();
    for (i, c) in ti.ctors.iter().enumerate() {
        let xs = vars("a", c.fields.len());
        let mut e = num(pos, i);
        for x in &xs {
            let h = app(pos, ident(pos, "Hashable.hash"), vec![ident(pos, x)]);
            e = app(pos, ident(pos, "mixHash"), vec![e, h]);
        }
        arms.push(Arm {
            pats: vec![ctor_pat(c, &xs, pos)],
            rhs: e,
            pos,
        });
    }
    let body = mk(pos, ExprKind::Match(vec![ident(pos, "x✝")], None, arms));
    helper(
        st,
        ti,
        "Hashable",
        "hashDerived",
        &["x✝"],
        ident(pos, "Nat"),
        body,
    )?;
    let short = format!("{}.hashDerived", ti.full);
    instance(
        st,
        ti,
        "Hashable",
        mk(pos, ExprKind::Anon(vec![ident(pos, &short)])),
    )
}

fn derive_inhabited(st: &mut State, ti: &TypeInfo) -> EResult<()> {
    let pos = ti.pos;
    // The first constructor that does not need the type itself.
    let Some(c) = ti.ctors.iter().find(|c| !c.fields.iter().any(|r| *r)) else {
        return err(
            pos,
            format!(
                "cannot derive `Inhabited` for `{}`: every constructor needs a value of the type",
                ti.full
            ),
        );
    };
    let defaults = c
        .fields
        .iter()
        .map(|_| ident(pos, "Inhabited.default"))
        .collect();
    let v = app(pos, ident(pos, &c.name), defaults);
    instance(st, ti, "Inhabited", mk(pos, ExprKind::Anon(vec![v])))
}

/// Derives each class in `classes` for the type `short` just declared.
pub fn derive(
    st: &mut State,
    short: &str,
    binders: &[Binder],
    struct_fields: Option<Vec<String>>,
    classes: &[String],
    pos: Pos,
) -> EResult<()> {
    let ti = info(st, short, binders, struct_fields, pos)?;
    for c in classes {
        match c.as_str() {
            "BEq" => derive_beq(st, &ti)?,
            "Repr" => derive_repr(st, &ti)?,
            "Hashable" => derive_hashable(st, &ti)?,
            "Inhabited" => derive_inhabited(st, &ti)?,
            "DecidableEq" => derive_deceq(st, &ti)?,
            _ => {
                return err(
                    pos,
                    format!("cannot derive `{c}` (Rue derives BEq, Repr, Hashable, Inhabited and DecidableEq)"),
                )
            }
        }
    }
    Ok(())
}
