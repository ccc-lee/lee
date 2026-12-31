//! Adding declarations to an environment: the kernel's entry point.

use crate::env::{Decl, DeclKind, Environment, Transparency};
use crate::expr::Expr;
use crate::inductive::{check_block, check_closed, check_lparams};
use crate::level::Name;
use crate::syntax::Command;
use crate::tc::{refuse, Result, TypeChecker};

/// Checks a command and adds its declarations. On error nothing is added.
pub fn add_command(env: &mut Environment, cmd: &Command) -> Result<Vec<Name>> {
    add_command_with(env, cmd, false)
}

pub(crate) fn add_command_with(
    env: &mut Environment,
    cmd: &Command,
    builtin: bool,
) -> Result<Vec<Name>> {
    let decls = check_command(env, cmd)?;
    let names = decls.iter().map(|d| d.name.clone()).collect();
    env.insert_group(
        decls
            .into_iter()
            .map(|mut d| {
                d.builtin = builtin;
                d
            })
            .collect(),
    );
    Ok(names)
}

/// Adds a definition or theorem **without checking its type or value**:
/// only for work this kernel checked before, restored from a trusted
/// cache (doc/trust.md, "trusted cache"). The name must be fresh and the
/// terms closed; anything else is refused (`lee-check` never calls this).
pub fn add_trusted(env: &mut Environment, cmd: &Command) -> Result<Vec<Name>> {
    let decl = match cmd {
        Command::Def {
            name,
            lparams,
            ty,
            value,
            transparency,
            unfold,
        } => Decl {
            name: name.clone(),
            lparams: lparams.clone(),
            ty: ty.clone(),
            kind: DeclKind::Def {
                value: value.clone(),
                transparency: *transparency,
                unfold: unfold.clone(),
            },
            builtin: false,
        },
        Command::Theorem {
            name,
            lparams,
            ty,
            value,
            unfold,
        } => Decl {
            name: name.clone(),
            lparams: lparams.clone(),
            ty: ty.clone(),
            kind: DeclKind::Theorem {
                value: value.clone(),
                unfold: unfold.clone(),
            },
            builtin: false,
        },
        _ => return refuse("only a definition or theorem can be restored unchecked"),
    };
    check_fresh(env, &decl.name)?;
    check_lparams(&decl.lparams)?;
    check_closed(&decl.ty, &decl.name)?;
    if let DeclKind::Def { value, .. } | DeclKind::Theorem { value, .. } = &decl.kind {
        check_closed(value, &decl.name)?;
    }
    let name = decl.name.clone();
    env.insert_group(vec![decl]);
    Ok(vec![name])
}

fn check_fresh(env: &Environment, name: &Name) -> Result<()> {
    if env.contains(name) {
        return refuse(format!("`{name}` is already declared"));
    }
    if name.is_empty() || name.split('.').any(|p| p.is_empty()) {
        return refuse(format!("`{name}` is not a valid name"));
    }
    Ok(())
}

fn check_unfold(env: &Environment, unfold: &[Name]) -> Result<()> {
    for n in unfold {
        match env.get(n).map(|d| &d.kind) {
            Some(DeclKind::Def {
                transparency: Transparency::Sealed,
                ..
            }) => {
                return refuse(format!(
                "`unfolding {n}`: `{n}` is opaque (a `partial def` or `opaque`) and never unfolds"
            ))
            }
            Some(DeclKind::Def { .. }) => {}
            Some(_) => return refuse(format!("`unfolding {n}`: `{n}` is not a definition")),
            None => return refuse(format!("`unfolding {n}`: unknown constant")),
        }
    }
    Ok(())
}

fn check_value(
    env: &Environment,
    name: &Name,
    lparams: &[Name],
    ty: &Expr,
    value: &Expr,
    unfold: &[Name],
) -> Result<()> {
    check_closed(value, name)?;
    let mut tc = TypeChecker::new(env, lparams.to_vec(), unfold.to_vec());
    let vt = tc.infer(value)?;
    if !tc.is_def_eq(&vt, ty)? {
        return refuse(format!(
            "`{name}`: the value has type\n    {}\n  but the declared type is\n    {}",
            tc.show(&vt),
            tc.show(ty)
        ));
    }
    crate::usage::check_usage(&mut tc, name, ty, value)
}

fn check_type(env: &Environment, name: &Name, lparams: &[Name], ty: &Expr) -> Result<()> {
    check_fresh(env, name)?;
    check_lparams(lparams)?;
    check_closed(ty, name)?;
    let mut tc = TypeChecker::new(env, lparams.to_vec(), vec![]);
    tc.ensure_sort_of(ty)?;
    Ok(())
}

/// The quotient constants, as Lean's kernel has them.
const QUOT: &[(&str, &str)] = &[
    ("Quot", "{α : Sort u} → (α → α → Prop) → Sort u"),
    ("Quot.mk", "{α : Sort u} → (r : α → α → Prop) → α → Quot.{u} α r"),
    (
        "Quot.lift",
        "{α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) → ((a b : α) → r a b → Eq.{v} β (f a) (f b)) → Quot.{u} α r → β",
    ),
    (
        "Quot.ind",
        "{α : Sort u} → {r : α → α → Prop} → {β : Quot.{u} α r → Prop} → ((a : α) → β (Quot.mk.{u} α r a)) → (q : Quot.{u} α r) → β q",
    ),
];

fn check_quot(env: &Environment) -> Result<Vec<Decl>> {
    // `Eq` must be the usual equality: `Quot.lift`'s type mentions it.
    let expect = [
        ("Eq", "{α : Sort u} → α → α → Prop"),
        ("Eq.refl", "{α : Sort u} → (a : α) → Eq.{u} α a a"),
    ];
    let u: Name = "u".into();
    for (n, src) in expect {
        let Some(d) = env.get(n) else {
            return refuse(format!("`init_quot` needs `{n}`"));
        };
        let ok_kind = match (n, &d.kind) {
            (
                "Eq",
                DeclKind::Inductive {
                    nparams: 2,
                    nindices: 1,
                    ctors,
                    ..
                },
            ) => ctors.len() == 1 && &*ctors[0] == "Eq.refl",
            ("Eq.refl", DeclKind::Ctor { .. }) => true,
            _ => false,
        };
        if !ok_kind || d.lparams.len() != 1 {
            return refuse(format!("`init_quot`: `{n}` is not the usual equality"));
        }
        let want = crate::syntax::Parser::new(src)
            .and_then(|mut p| p.term())
            .or_else(|e| refuse(format!("internal: {e}")))?;
        let have =
            d.ty.instantiate_levels(&d.lparams, &[crate::level::Level::param(&u)]);
        let mut tc = TypeChecker::new(env, vec![u.clone()], vec![]);
        if !tc.is_def_eq(&want, &have)? {
            return refuse(format!("`init_quot`: `{n}` is not the usual equality"));
        }
    }
    let mut out = Vec::new();
    let mut scratch = env.clone();
    for (n, src) in QUOT {
        let name: Name = (*n).into();
        check_fresh(env, &name)?;
        let ty = crate::syntax::Parser::new(src)
            .and_then(|mut p| p.term())
            .or_else(|e| refuse(format!("internal: {e}")))?;
        let lparams: Vec<Name> = if *n == "Quot.lift" {
            vec!["u".into(), "v".into()]
        } else {
            vec!["u".into()]
        };
        check_type(&scratch, &name, &lparams, &ty)?;
        let d = Decl {
            name,
            lparams,
            ty,
            kind: DeclKind::Quot,
            builtin: false,
        };
        scratch.insert_group(vec![d.clone()]);
        out.push(d);
    }
    Ok(out)
}

pub fn check_command(env: &Environment, cmd: &Command) -> Result<Vec<Decl>> {
    match cmd {
        Command::Quot => check_quot(env),
        Command::Axiom { name, lparams, ty } => {
            check_type(env, name, lparams, ty)?;
            Ok(vec![Decl {
                name: name.clone(),
                lparams: lparams.clone(),
                ty: ty.clone(),
                kind: DeclKind::Axiom,
                builtin: false,
            }])
        }
        Command::Def {
            name,
            lparams,
            ty,
            value,
            transparency,
            unfold,
        } => {
            check_type(env, name, lparams, ty)?;
            check_unfold(env, unfold)?;
            if *transparency == Transparency::Abbrev && !unfold.is_empty() {
                return refuse("an abbrev may not list `unfolding`");
            }
            check_value(env, name, lparams, ty, value, unfold)?;
            Ok(vec![Decl {
                name: name.clone(),
                lparams: lparams.clone(),
                ty: ty.clone(),
                kind: DeclKind::Def {
                    value: value.clone(),
                    transparency: *transparency,
                    unfold: unfold.clone(),
                },
                builtin: false,
            }])
        }
        Command::Theorem {
            name,
            lparams,
            ty,
            value,
            unfold,
        } => {
            check_type(env, name, lparams, ty)?;
            check_unfold(env, unfold)?;
            let mut tc = TypeChecker::new(env, lparams.clone(), vec![]);
            if !tc.is_prop(ty)? {
                return refuse(format!(
                    "theorem `{name}`: its statement is not a proposition"
                ));
            }
            check_value(env, name, lparams, ty, value, unfold)?;
            Ok(vec![Decl {
                name: name.clone(),
                lparams: lparams.clone(),
                ty: ty.clone(),
                kind: DeclKind::Theorem {
                    value: value.clone(),
                    unfold: unfold.clone(),
                },
                builtin: false,
            }])
        }
        Command::Inductive(block) => check_block(env, block),
    }
}
