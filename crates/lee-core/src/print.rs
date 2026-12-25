//! The canonical printer of the `.core` text format.
//!
//! Printing is deterministic, and parsing what it prints gives back a term
//! that prints the same: content hashes are taken of this text.

use crate::env::{Decl, DeclKind, Environment, Transparency};
use crate::expr::{BinderInfo, Expr, Kind, Mult};
use crate::level::{Level, Name};
use crate::syntax::KEYWORDS;
use std::collections::{HashMap, HashSet};

pub fn expr_to_string(e: &Expr, scope: &[Name]) -> String {
    expr_to_string_with(e, scope, &HashMap::new())
}

/// Prints `e` with `scope` naming its loose bound variables (innermost last)
/// and `fvars` naming free variables.
pub fn expr_to_string_with(e: &Expr, scope: &[Name], fvars: &HashMap<u64, Name>) -> String {
    let mut p = Printer {
        scope: scope.to_vec(),
        fvars,
        out: String::new(),
    };
    p.term(e, 0);
    p.out
}

struct Printer<'a> {
    scope: Vec<Name>,
    fvars: &'a HashMap<u64, Name>,
    out: String,
}

fn level_str(l: &Level) -> String {
    l.to_string()
}

/// Prints a level as an argument of `Sort`.
fn level_atom(l: &Level) -> String {
    let s = level_str(l);
    if s.contains(' ') || s.contains('+') {
        if s.starts_with('(') && s.ends_with(')') && !s.contains('+') {
            s
        } else {
            format!("({s})")
        }
    } else {
        s
    }
}

fn uses_bvar0(e: &Expr) -> bool {
    fn go(e: &Expr, k: u32) -> bool {
        if e.bvar_range() <= k {
            return false;
        }
        match e.kind() {
            Kind::BVar(i) => *i == k,
            Kind::App(f, a) => go(f, k) || go(a, k),
            Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => go(t, k) || go(b, k + 1),
            Kind::Let(_, t, v, b) => go(t, k) || go(v, k) || go(b, k + 1),
            Kind::Proj(_, _, x) => go(x, k),
            _ => false,
        }
    }
    go(e, 0)
}

fn consts_of(e: &Expr) -> HashSet<Name> {
    let mut s = HashSet::new();
    e.for_each_const(&mut |n| {
        s.insert(n.clone());
    });
    s
}

impl Printer<'_> {
    /// A name for a new binder: not a keyword, not shadowing a name in scope,
    /// and not the name of a constant that the body mentions.
    fn fresh(&self, base: &Name, body: &Expr) -> Name {
        let consts = consts_of(body);
        let ok = |n: &str| {
            !KEYWORDS.contains(&n)
                && !self.scope.iter().any(|s| &**s == n)
                && !consts
                    .iter()
                    .any(|c| &**c == n || c.starts_with(&format!("{n}.")))
                && !n.contains('.')
                && !n.is_empty()
                && !n.chars().next().unwrap().is_ascii_digit()
        };
        let base: &str = if base.is_empty() || &**base == "_" {
            "x"
        } else {
            base
        };
        // Dotted binder names would read as constants.
        let base = base.replace('.', "_");
        if ok(&base) {
            return base.into();
        }
        let mut i = 1;
        loop {
            let n = format!("{base}_{i}");
            if ok(&n) {
                return n.into();
            }
            i += 1;
        }
    }

    fn binder_open(&mut self, info: BinderInfo, mult: Mult) {
        self.out.push(match info {
            BinderInfo::Default => '(',
            BinderInfo::Implicit => '{',
            BinderInfo::Instance => '[',
        });
        match mult {
            Mult::Zero => self.out.push_str("0 "),
            Mult::One => self.out.push_str("1 "),
            Mult::Many => {}
        }
    }

    fn binder_close(&mut self, info: BinderInfo) {
        self.out.push(match info {
            BinderInfo::Default => ')',
            BinderInfo::Implicit => '}',
            BinderInfo::Instance => ']',
        });
    }

    /// prec: 0 = binder/arrow, 1 = application, 2 = atom
    fn term(&mut self, e: &Expr, prec: u8) {
        match e.kind() {
            Kind::Lam(..) | Kind::Pi(..) | Kind::Let(..) if prec > 0 => {
                self.out.push('(');
                self.term(e, 0);
                self.out.push(')');
            }
            Kind::App(..) | Kind::Proj(..) if prec > 1 => {
                self.out.push('(');
                self.term(e, 1);
                self.out.push(')');
            }
            Kind::Sort(l) if prec > 1 && !l.is_zero() && *l != Level::of_nat(1) => {
                self.out.push('(');
                self.term(e, 1);
                self.out.push(')');
            }
            Kind::BVar(i) => match self.scope.len().checked_sub(1 + *i as usize) {
                Some(k) => {
                    let n = self.scope[k].clone();
                    self.out.push_str(&n)
                }
                None => self.out.push_str(&format!("#{i}")),
            },
            Kind::FVar(id) => match self.fvars.get(id) {
                Some(n) => self.out.push_str(n),
                None => self.out.push_str(&format!("_fvar{id}")),
            },
            Kind::Sort(l) => {
                if *l == Level::Zero {
                    self.out.push_str("Prop")
                } else if *l == Level::of_nat(1) {
                    self.out.push_str("Type")
                } else {
                    self.out.push_str("Sort ");
                    self.out.push_str(&level_atom(l));
                }
            }
            Kind::Const(n, ls) => {
                self.out.push_str(n);
                if !ls.is_empty() {
                    self.out.push_str(".{");
                    let parts: Vec<String> = ls.iter().map(level_str).collect();
                    self.out.push_str(&parts.join(", "));
                    self.out.push('}');
                }
            }
            Kind::Nat(n) => self.out.push_str(&n.to_string()),
            Kind::MVar(m) => self.out.push_str(&format!("?m{m}")),
            Kind::Proj(sn, i, x) => {
                self.out.push_str(&format!("proj {sn} {i} "));
                self.term(x, 2);
            }
            Kind::App(f, a) => {
                self.term(f, 1);
                self.out.push(' ');
                self.term(a, 2);
            }
            Kind::Lam(..) => {
                self.out.push_str("fun");
                let mut cur = e.clone();
                let mut pushed = 0;
                while let Kind::Lam(b, t, body) = cur.kind() {
                    let name = self.fresh(&b.name, body);
                    self.out.push(' ');
                    self.binder_open(b.info, b.mult);
                    self.out.push_str(&name);
                    self.out.push_str(" : ");
                    self.term(t, 0);
                    self.binder_close(b.info);
                    self.scope.push(name);
                    pushed += 1;
                    let body = body.clone();
                    cur = body;
                }
                self.out.push_str(" => ");
                self.term(&cur, 0);
                for _ in 0..pushed {
                    self.scope.pop();
                }
            }
            Kind::Pi(b, t, body) => {
                if !uses_bvar0(body) && b.info == BinderInfo::Default && b.mult == Mult::Many {
                    self.term(t, 1);
                    self.out.push_str(" → ");
                    self.scope.push("_".into());
                    self.term(body, 0);
                    self.scope.pop();
                } else {
                    let name = self.fresh(&b.name, body);
                    self.binder_open(b.info, b.mult);
                    self.out.push_str(&name);
                    self.out.push_str(" : ");
                    self.term(t, 0);
                    self.binder_close(b.info);
                    self.out.push_str(" → ");
                    self.scope.push(name);
                    self.term(body, 0);
                    self.scope.pop();
                }
            }
            Kind::Let(x, t, v, body) => {
                let name = self.fresh(x, body);
                self.out.push_str("let ");
                self.out.push_str(&name);
                self.out.push_str(" : ");
                self.term(t, 0);
                self.out.push_str(" := ");
                self.term(v, 0);
                self.out.push_str("; ");
                self.scope.push(name);
                self.term(body, 0);
                self.scope.pop();
            }
        }
    }
}

fn lparams_str(ps: &[Name]) -> String {
    if ps.is_empty() {
        String::new()
    } else {
        format!(
            ".{{{}}}",
            ps.iter()
                .map(|p| p.to_string())
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

/// Splits the first `n` Π binders off a type, returning their printed binder
/// groups and the names they bind.
fn print_params(ty: &Expr, n: usize, scope: &mut Vec<Name>) -> (String, Expr) {
    let mut out = String::new();
    let mut cur = ty.clone();
    for _ in 0..n {
        let Kind::Pi(b, t, body) = cur.kind() else {
            break;
        };
        let mut p = Printer {
            scope: scope.clone(),
            fvars: &HashMap::new(),
            out: String::new(),
        };
        let name = p.fresh(&b.name, body);
        p.binder_open(b.info, b.mult);
        p.out.push_str(&name);
        p.out.push_str(" : ");
        p.term(t, 0);
        p.binder_close(b.info);
        out.push(' ');
        out.push_str(&p.out);
        scope.push(name);
        let body = body.clone();
        cur = body;
    }
    (out, cur)
}

/// Prints the source form of a declaration group: one declaration, or an
/// inductive block (constructors and recursors are not printed: the block
/// generates them).
pub fn group_to_string(env: &Environment, group: &[Name]) -> String {
    let d = env.get(&group[0]).expect("declared");
    match &d.kind {
        DeclKind::Inductive { all, .. } => {
            let mut out = String::new();
            let mutual = all.len() > 1;
            if mutual {
                out.push_str("mutual\n");
            }
            for tn in all {
                let td = env.get(tn).unwrap();
                out.push_str(&inductive_to_string(env, td));
            }
            if mutual {
                out.push_str("end\n");
            }
            out
        }
        DeclKind::Quot => "init_quot\n".into(),
        _ => decl_to_string(d),
    }
}

fn inductive_to_string(env: &Environment, d: &Decl) -> String {
    let DeclKind::Inductive { nparams, ctors, .. } = &d.kind else {
        unreachable!()
    };
    let mut scope = Vec::new();
    let (params, rest) = print_params(&d.ty, *nparams, &mut scope);
    let mut out = format!(
        "inductive {}{}{} : {}\n",
        d.name,
        lparams_str(&d.lparams),
        params,
        expr_to_string(&rest, &scope)
    );
    for c in ctors {
        let cd = env.get(c).unwrap();
        // Drop the parameter binders: they are the block's.
        let mut cty = cd.ty.clone();
        for _ in 0..*nparams {
            let Kind::Pi(_, _, body) = cty.kind() else {
                break;
            };
            let body = body.clone();
            cty = body;
        }
        // A short name that is a keyword (`max`) would not parse back.
        let short = match c.strip_prefix(&format!("{}.", d.name)) {
            Some(s) if !KEYWORDS.contains(&s) => s.to_string(),
            _ => format!("_root_.{c}"),
        };
        out.push_str(&format!(
            "  | {} : {}\n",
            short,
            expr_to_string(&cty, &scope)
        ));
    }
    out
}

pub fn decl_to_string(d: &Decl) -> String {
    let unfold_str = |u: &[Name]| {
        if u.is_empty() {
            String::new()
        } else {
            format!(
                "\n  unfolding {}",
                u.iter()
                    .map(|n| n.to_string())
                    .collect::<Vec<_>>()
                    .join(" ")
            )
        }
    };
    let head = |kw: &str| {
        format!(
            "{kw} {}{} : {}",
            d.name,
            lparams_str(&d.lparams),
            expr_to_string(&d.ty, &[])
        )
    };
    match &d.kind {
        DeclKind::Axiom => format!("{}\n", head("axiom")),
        DeclKind::Quot => "init_quot\n".into(),
        DeclKind::Def {
            value,
            transparency,
            unfold,
        } => {
            let kw = match transparency {
                Transparency::Abbrev => "abbrev",
                Transparency::Opaque => "def",
                Transparency::Sealed => "opaque",
            };
            format!(
                "{}{} :=\n  {}\n",
                head(kw),
                unfold_str(unfold),
                expr_to_string(value, &[])
            )
        }
        DeclKind::Theorem { value, unfold } => {
            format!(
                "{}{} :=\n  {}\n",
                head("theorem"),
                unfold_str(unfold),
                expr_to_string(value, &[])
            )
        }
        DeclKind::Inductive { .. } | DeclKind::Ctor { .. } | DeclKind::Rec { .. } => {
            format!(
                "-- {} {}{} : {}\n",
                d.kind_word(),
                d.name,
                lparams_str(&d.lparams),
                expr_to_string(&d.ty, &[])
            )
        }
    }
}

/// Prints only the statement of a declaration (no value).
pub fn statement_to_string(d: &Decl) -> String {
    format!(
        "{} {}{} : {}",
        d.kind_word(),
        d.name,
        lparams_str(&d.lparams),
        expr_to_string(&d.ty, &[])
    )
}
