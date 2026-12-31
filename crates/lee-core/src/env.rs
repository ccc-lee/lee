//! Declarations and the environment.

use crate::expr::Expr;
use crate::level::Name;

/// Whether a definition unfolds for the kernel.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Transparency {
    /// Unfolds everywhere.
    Abbrev,
    /// Unfolds only in declarations that list it under `unfolding`.
    Opaque,
    /// Never unfolds: a `partial def` or `opaque`, whose value here (often
    /// `Inhabited.default`) only shows its type is inhabited and need not
    /// be what runs. Written `opaque` in `.core` files.
    Sealed,
}

#[derive(Clone, Debug)]
pub struct RecRule {
    pub ctor: Name,
    /// Parameters of the constructor's own type: the block's, except for
    /// the recursor of a nested occurrence (`List.cons` has one).
    pub ctor_nparams: usize,
    pub nfields: usize,
    /// `λ params motives minors fields, minor fields ihs`
    pub rhs: Expr,
}

#[derive(Clone, Debug)]
pub enum DeclKind {
    Axiom,
    /// `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`: declared together by
    /// `init_quot`, once `Eq` is the usual equality.
    Quot,
    Def {
        value: Expr,
        transparency: Transparency,
        unfold: Vec<Name>,
    },
    Theorem {
        value: Expr,
        unfold: Vec<Name>,
    },
    Inductive {
        all: Vec<Name>,
        nparams: usize,
        nindices: usize,
        ctors: Vec<Name>,
        is_rec: bool,
    },
    Ctor {
        induct: Name,
        idx: usize,
        nparams: usize,
        nfields: usize,
    },
    Rec {
        all: Vec<Name>,
        nparams: usize,
        nindices: usize,
        nmotives: usize,
        nminors: usize,
        rules: Vec<RecRule>,
    },
}

#[derive(Clone, Debug)]
pub struct Decl {
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub kind: DeclKind,
    /// Built into the kernel: the prelude, whose definitions the kernel may
    /// compute natively.
    pub builtin: bool,
}

impl Decl {
    pub fn value(&self) -> Option<&Expr> {
        match &self.kind {
            DeclKind::Def { value, .. } | DeclKind::Theorem { value, .. } => Some(value),
            _ => None,
        }
    }
    pub fn kind_word(&self) -> &'static str {
        match &self.kind {
            DeclKind::Axiom => "axiom",
            DeclKind::Quot => "quot",
            DeclKind::Def {
                transparency: Transparency::Abbrev,
                ..
            } => "abbrev",
            DeclKind::Def { .. } => "def",
            DeclKind::Theorem { .. } => "theorem",
            DeclKind::Inductive { .. } => "inductive",
            DeclKind::Ctor { .. } => "constructor",
            DeclKind::Rec { .. } => "recursor",
        }
    }
}

/// A block of declarations added together: one declaration, or a mutual
/// inductive block with its constructors and recursors.
#[derive(Clone, Debug, Default)]
pub struct Environment {
    /// Each declaration with its position in `order`.
    decls: crate::fxhash::FxHashMap<Name, (usize, Decl)>,
    order: Vec<Name>,
    /// Groups in the order they were added; an inductive block is one group.
    groups: Vec<Vec<Name>>,
}

impl Environment {
    pub fn get(&self, n: &str) -> Option<&Decl> {
        self.decls.get(n).map(|(_, d)| d)
    }
    /// Where `n` is in `order` (later declarations may mention earlier ones,
    /// never the reverse).
    pub fn position(&self, n: &str) -> Option<usize> {
        self.decls.get(n).map(|(i, _)| *i)
    }
    pub fn contains(&self, n: &str) -> bool {
        self.decls.contains_key(n)
    }
    pub fn order(&self) -> &[Name] {
        &self.order
    }
    pub fn groups(&self) -> &[Vec<Name>] {
        &self.groups
    }
    pub fn len(&self) -> usize {
        self.order.len()
    }
    pub fn is_empty(&self) -> bool {
        self.order.is_empty()
    }

    /// Adds already-checked declarations as one group. Only the kernel calls
    /// this (see `crate::check`).
    pub(crate) fn insert_group(&mut self, ds: Vec<Decl>) {
        let names: Vec<Name> = ds.iter().map(|d| d.name.clone()).collect();
        for d in ds {
            assert!(
                !self.decls.contains_key(&d.name),
                "duplicate declaration {}",
                d.name
            );
            let name = d.name.clone();
            self.decls.insert(name.clone(), (self.order.len(), d));
            self.order.push(name);
        }
        self.groups.push(names);
    }

    /// Axioms that `name` rests on, transitively, through types and values.
    pub fn axioms_of(&self, name: &str) -> Vec<Name> {
        let mut seen: std::collections::HashSet<Name> = Default::default();
        let mut stack: Vec<Name> = vec![name.into()];
        let mut axioms = Vec::new();
        while let Some(n) = stack.pop() {
            if !seen.insert(n.clone()) {
                continue;
            }
            let Some(d) = self.get(&n) else { continue };
            if matches!(d.kind, DeclKind::Axiom) {
                axioms.push(n.clone());
            }
            let mut push = |c: &Name| stack.push(c.clone());
            d.ty.for_each_const(&mut push);
            if let Some(v) = d.value() {
                v.for_each_const(&mut push);
            }
            match &d.kind {
                DeclKind::Ctor { induct, .. } => stack.push(induct.clone()),
                DeclKind::Inductive { all, ctors, .. } => {
                    stack.extend(all.iter().cloned());
                    stack.extend(ctors.iter().cloned());
                }
                DeclKind::Rec { all, rules, .. } => {
                    stack.extend(all.iter().cloned());
                    for r in rules {
                        r.rhs.for_each_const(&mut |c| stack.push(c.clone()));
                    }
                }
                _ => {}
            }
        }
        axioms.sort();
        axioms
    }

    /// Names that `name`'s statement rests on: what its type mentions, and,
    /// for definitions, what their values mention,
    /// in dependency order (each before its users).
    pub fn statement_closure(&self, name: &str) -> Vec<Name> {
        let mut out = Vec::new();
        let mut seen = std::collections::HashSet::new();
        fn visit(
            env: &Environment,
            n: &Name,
            seen: &mut std::collections::HashSet<Name>,
            out: &mut Vec<Name>,
        ) {
            if !seen.insert(n.clone()) {
                return;
            }
            let Some(d) = env.get(n) else { return };
            let mut deps = Vec::new();
            d.ty.for_each_const(&mut |c| deps.push(c.clone()));
            // What a statement means depends on the definitions it mentions,
            // so their values are part of it (a theorem's proof is not).
            if let DeclKind::Def { value, .. } = &d.kind {
                value.for_each_const(&mut |c| deps.push(c.clone()));
            }
            if let DeclKind::Ctor { induct, .. } = &d.kind {
                deps.push(induct.clone());
            }
            if let DeclKind::Inductive { all, ctors, .. } = &d.kind {
                deps.extend(all.iter().cloned());
                for c in ctors {
                    if let Some(cd) = env.get(c) {
                        cd.ty.for_each_const(&mut |x| deps.push(x.clone()));
                    }
                }
            }
            for c in deps {
                visit(env, &c, seen, out);
            }
            out.push(n.clone());
        }
        visit(self, &name.into(), &mut seen, &mut out);
        out
    }
}
