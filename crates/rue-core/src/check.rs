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

pub fn check_command(env: &Environment, cmd: &Command) -> Result<Vec<Decl>> {
    match cmd {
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
