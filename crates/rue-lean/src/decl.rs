//! Decoding Lean's `Name`, `Level`, `Expr` and `ConstantInfo` from an
//! `.olean` object graph (Lean 4.36–4.37 layouts).
//!
//! Terms are shared in the file; decoding memoizes by address so a shared
//! subterm becomes one shared `Rc`.

use crate::olean::{Obj, Olean, OleanError, Result};
use std::collections::HashMap;
use std::fmt;
use std::rc::Rc;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Component {
    Str(Rc<str>),
    Num(u64),
}

/// A hierarchical name, root first; empty is `Name.anonymous`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct Name(pub Vec<Component>);

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            return write!(f, "[anonymous]");
        }
        for (i, c) in self.0.iter().enumerate() {
            if i > 0 {
                write!(f, ".")?;
            }
            match c {
                Component::Str(s) => write!(f, "{s}")?,
                Component::Num(n) => write!(f, "{n}")?,
            }
        }
        Ok(())
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Level {
    Zero,
    Succ(Rc<Level>),
    Max(Rc<Level>, Rc<Level>),
    IMax(Rc<Level>, Rc<Level>),
    Param(Name),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Lit {
    /// Little-endian 64-bit limbs.
    Nat(Vec<u64>),
    Str(String),
}

#[derive(Debug, PartialEq, Eq)]
pub enum Expr {
    BVar(u64),
    Sort(Rc<Level>),
    Const(Name, Vec<Rc<Level>>),
    App(Rc<Expr>, Rc<Expr>),
    Lam(Name, BinderInfo, Rc<Expr>, Rc<Expr>),
    Pi(Name, BinderInfo, Rc<Expr>, Rc<Expr>),
    Let(Name, Rc<Expr>, Rc<Expr>, Rc<Expr>),
    Lit(Lit),
    /// `mdata` is dropped: it carries no meaning for the kernel.
    Proj(Name, u64, Rc<Expr>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuotKind {
    Type,
    Mk,
    Lift,
    Ind,
}

#[derive(Debug, Clone)]
pub struct RecRule {
    pub ctor: Name,
    pub nfields: u64,
    pub rhs: Rc<Expr>,
}

#[derive(Debug, Clone)]
pub enum Kind {
    Axiom {
        unsafe_: bool,
    },
    /// `unsafe_`/`partial` definitions are kept, marked by `safety`
    /// (0 unsafe, 1 safe, 2 partial).
    Def {
        value: Rc<Expr>,
        safety: u8,
    },
    Thm {
        value: Rc<Expr>,
    },
    Opaque {
        value: Rc<Expr>,
        unsafe_: bool,
    },
    Quot(QuotKind),
    Induct {
        nparams: u64,
        nindices: u64,
        all: Vec<Name>,
        ctors: Vec<Name>,
        nnested: u64,
        rec: bool,
        unsafe_: bool,
    },
    Ctor {
        induct: Name,
        cidx: u64,
        nparams: u64,
        nfields: u64,
        unsafe_: bool,
    },
    Rec {
        all: Vec<Name>,
        nparams: u64,
        nindices: u64,
        nmotives: u64,
        nminors: u64,
        rules: Vec<RecRule>,
        k: bool,
        unsafe_: bool,
    },
}

#[derive(Debug, Clone)]
pub struct Decl {
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Rc<Expr>,
    pub kind: Kind,
}

impl Decl {
    pub fn kind_word(&self) -> &'static str {
        match self.kind {
            Kind::Axiom { .. } => "axiom",
            Kind::Def { .. } => "def",
            Kind::Thm { .. } => "theorem",
            Kind::Opaque { .. } => "opaque",
            Kind::Quot(_) => "quot",
            Kind::Induct { .. } => "inductive",
            Kind::Ctor { .. } => "ctor",
            Kind::Rec { .. } => "rec",
        }
    }
}

/// The decoder for one file: memo tables keyed by object address.
pub struct Reader<'a> {
    pub olean: &'a Olean,
    names: HashMap<u64, Name>,
    levels: HashMap<u64, Rc<Level>>,
    exprs: HashMap<u64, Rc<Expr>>,
}

fn bad(msg: String) -> OleanError {
    OleanError::Malformed(msg)
}

impl<'a> Reader<'a> {
    pub fn new(olean: &'a Olean) -> Reader<'a> {
        Reader {
            olean,
            names: HashMap::new(),
            levels: HashMap::new(),
            exprs: HashMap::new(),
        }
    }

    fn ctor(&self, v: u64) -> Result<(u8, Vec<u64>, &'a [u8])> {
        match self.olean.obj(v)? {
            Obj::Ctor {
                tag,
                fields,
                scalars,
            } => Ok((tag, fields, scalars)),
            Obj::Scalar(n) => Ok((n as u8, Vec::new(), &[])),
            _ => Err(bad(format!("expected a constructor at 0x{v:x}"))),
        }
    }

    /// A `Nat` that fits in 64 bits (counts and indices).
    fn small(&self, v: u64) -> Result<u64> {
        match self.olean.obj(v)? {
            Obj::Scalar(n) => Ok(n),
            Obj::Mpz { limbs } if limbs.len() <= 1 => Ok(limbs.first().copied().unwrap_or(0)),
            _ => Err(bad(format!("expected a small Nat at 0x{v:x}"))),
        }
    }

    fn list(&self, mut v: u64) -> Result<Vec<u64>> {
        let mut out = Vec::new();
        loop {
            match self.olean.obj(v)? {
                Obj::Scalar(0) => return Ok(out),
                Obj::Ctor { tag: 1, fields, .. } if fields.len() == 2 => {
                    out.push(fields[0]);
                    v = fields[1];
                }
                _ => return Err(bad(format!("expected a List at 0x{v:x}"))),
            }
        }
    }

    pub fn name(&mut self, addr: u64) -> Result<Name> {
        if let Some(n) = self.names.get(&addr) {
            return Ok(n.clone());
        }
        let n = match self.olean.obj(addr)? {
            Obj::Scalar(0) => Name::default(),
            Obj::Ctor { tag, fields, .. } if (tag == 1 || tag == 2) && fields.len() == 2 => {
                let mut p = self.name(fields[0])?;
                p.0.push(if tag == 1 {
                    Component::Str(Rc::from(self.olean.string(fields[1])?))
                } else {
                    Component::Num(self.small(fields[1])?)
                });
                p
            }
            _ => return Err(bad(format!("expected a Name at 0x{addr:x}"))),
        };
        self.names.insert(addr, n.clone());
        Ok(n)
    }

    fn names(&mut self, v: u64) -> Result<Vec<Name>> {
        self.list(v)?.into_iter().map(|a| self.name(a)).collect()
    }

    pub fn level(&mut self, addr: u64) -> Result<Rc<Level>> {
        if let Some(l) = self.levels.get(&addr) {
            return Ok(l.clone());
        }
        let (tag, f, _) = self.ctor(addr)?;
        let l = Rc::new(match tag {
            0 => Level::Zero,
            1 => Level::Succ(self.level(f[0])?),
            2 => Level::Max(self.level(f[0])?, self.level(f[1])?),
            3 => Level::IMax(self.level(f[0])?, self.level(f[1])?),
            4 => Level::Param(self.name(f[0])?),
            _ => return Err(bad(format!("level metavariable or bad level tag {tag}"))),
        });
        self.levels.insert(addr, l.clone());
        Ok(l)
    }

    pub fn expr(&mut self, addr: u64) -> Result<Rc<Expr>> {
        if let Some(e) = self.exprs.get(&addr) {
            return Ok(e.clone());
        }
        let (tag, f, sc) = self.ctor(addr)?;
        // Scalars: the cached `data : UInt64` first, then binder info / nondep.
        let bi = || match sc.get(8).copied().unwrap_or(0) {
            1 => BinderInfo::Implicit,
            2 => BinderInfo::StrictImplicit,
            3 => BinderInfo::InstImplicit,
            _ => BinderInfo::Default,
        };
        let e = match tag {
            0 => Rc::new(Expr::BVar(self.small(f[0])?)),
            1 | 2 => return Err(bad("free or meta variable in a declaration".into())),
            3 => Rc::new(Expr::Sort(self.level(f[0])?)),
            4 => {
                let n = self.name(f[0])?;
                let ls = self.list(f[1])?;
                let ls = ls
                    .into_iter()
                    .map(|l| self.level(l))
                    .collect::<Result<_>>()?;
                Rc::new(Expr::Const(n, ls))
            }
            5 => Rc::new(Expr::App(self.expr(f[0])?, self.expr(f[1])?)),
            6 | 7 => {
                let (n, t, b) = (self.name(f[0])?, self.expr(f[1])?, self.expr(f[2])?);
                Rc::new(if tag == 6 {
                    Expr::Lam(n, bi(), t, b)
                } else {
                    Expr::Pi(n, bi(), t, b)
                })
            }
            8 => Rc::new(Expr::Let(
                self.name(f[0])?,
                self.expr(f[1])?,
                self.expr(f[2])?,
                self.expr(f[3])?,
            )),
            9 => {
                let (lt, lf, _) = self.ctor(f[0])?;
                Rc::new(Expr::Lit(if lt == 0 {
                    Lit::Nat(match self.olean.obj(lf[0])? {
                        Obj::Scalar(n) => vec![n],
                        Obj::Mpz { limbs } => limbs,
                        _ => return Err(bad("bad Nat literal".into())),
                    })
                } else {
                    Lit::Str(self.olean.string(lf[0])?.to_string())
                }))
            }
            10 => self.expr(f[1])?,
            11 => Rc::new(Expr::Proj(
                self.name(f[0])?,
                self.small(f[1])?,
                self.expr(f[2])?,
            )),
            _ => return Err(bad(format!("bad Expr tag {tag}"))),
        };
        self.exprs.insert(addr, e.clone());
        Ok(e)
    }

    /// One `ConstantInfo`.
    pub fn decl(&mut self, addr: u64) -> Result<Decl> {
        let (tag, f, _) = self.ctor(addr)?;
        let val = f[0];
        let (_, vf, vs) = self.ctor(val)?;
        let (_, cv, _) = self.ctor(vf[0])?;
        let name = self.name(cv[0])?;
        let lparams = self.names(cv[1])?;
        let ty = self.expr(cv[2])?;
        let b = |i: usize| vs.get(i).copied().unwrap_or(0) != 0;
        let kind = match tag {
            0 => Kind::Axiom { unsafe_: b(0) },
            1 => Kind::Def {
                value: self.expr(vf[1])?,
                safety: vs.first().copied().unwrap_or(1),
            },
            2 => Kind::Thm {
                value: self.expr(vf[1])?,
            },
            3 => Kind::Opaque {
                value: self.expr(vf[1])?,
                unsafe_: b(0),
            },
            4 => Kind::Quot(match vs.first().copied().unwrap_or(0) {
                0 => QuotKind::Type,
                1 => QuotKind::Mk,
                2 => QuotKind::Lift,
                _ => QuotKind::Ind,
            }),
            5 => Kind::Induct {
                nparams: self.small(vf[1])?,
                nindices: self.small(vf[2])?,
                all: self.names(vf[3])?,
                ctors: self.names(vf[4])?,
                nnested: self.small(vf[5])?,
                rec: b(0),
                unsafe_: b(1),
            },
            6 => Kind::Ctor {
                induct: self.name(vf[1])?,
                cidx: self.small(vf[2])?,
                nparams: self.small(vf[3])?,
                nfields: self.small(vf[4])?,
                unsafe_: b(0),
            },
            7 => {
                let mut rules = Vec::new();
                for r in self.list(vf[6])? {
                    let (_, rf, _) = self.ctor(r)?;
                    rules.push(RecRule {
                        ctor: self.name(rf[0])?,
                        nfields: self.small(rf[1])?,
                        rhs: self.expr(rf[2])?,
                    });
                }
                Kind::Rec {
                    all: self.names(vf[1])?,
                    nparams: self.small(vf[2])?,
                    nindices: self.small(vf[3])?,
                    nmotives: self.small(vf[4])?,
                    nminors: self.small(vf[5])?,
                    rules,
                    k: b(0),
                    unsafe_: b(1),
                }
            }
            _ => return Err(bad(format!("bad ConstantInfo tag {tag}"))),
        };
        Ok(Decl {
            name,
            lparams,
            ty,
            kind,
        })
    }

    /// The module's imports (module names).
    pub fn imports(&mut self) -> Result<Vec<Name>> {
        let root = self.olean.root_addr();
        let imps = self.olean.array(self.olean.field(root, 0)?)?;
        imps.into_iter()
            .map(|i| {
                let m = self.olean.field(i, 0)?;
                self.name(m)
            })
            .collect()
    }

    /// Every declaration of the module, in file order.
    pub fn decls(&mut self) -> Result<Vec<Decl>> {
        let root = self.olean.root_addr();
        let cs = self.olean.array(self.olean.field(root, 2)?)?;
        cs.into_iter().map(|c| self.decl(c)).collect()
    }
}

// ---- printing (for inspection) ----

impl fmt::Display for Level {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Level::Zero => write!(f, "0"),
            Level::Succ(l) => write!(f, "{l}+1"),
            Level::Max(a, b) => write!(f, "max ({a}) ({b})"),
            Level::IMax(a, b) => write!(f, "imax ({a}) ({b})"),
            Level::Param(n) => write!(f, "{n}"),
        }
    }
}

/// Prints `e` with binder names for bound variables.
pub fn show(e: &Expr, ctx: &mut Vec<String>, out: &mut String) {
    use std::fmt::Write;
    match e {
        Expr::BVar(i) => {
            let k = ctx.len() as u64;
            match k.checked_sub(i + 1) {
                Some(j) => out.push_str(&ctx[j as usize]),
                None => {
                    let _ = write!(out, "#{i}");
                }
            }
        }
        Expr::Sort(l) => {
            let _ = write!(out, "Sort ({l})");
        }
        Expr::Const(n, ls) => {
            let _ = write!(out, "{n}");
            if !ls.is_empty() {
                let ls: Vec<String> = ls.iter().map(|l| l.to_string()).collect();
                let _ = write!(out, ".{{{}}}", ls.join(", "));
            }
        }
        Expr::App(..) => {
            let mut args = Vec::new();
            let mut h = e;
            while let Expr::App(g, a) = h {
                args.push(a);
                h = g;
            }
            out.push('(');
            show(h, ctx, out);
            for a in args.iter().rev() {
                out.push(' ');
                show(a, ctx, out);
            }
            out.push(')');
        }
        Expr::Lam(n, _, t, b) | Expr::Pi(n, _, t, b) => {
            let kw = if matches!(e, Expr::Lam(..)) {
                "fun"
            } else {
                "∀"
            };
            let _ = write!(out, "({kw} ({n} : ");
            show(t, ctx, out);
            out.push_str("), ");
            ctx.push(n.to_string());
            show(b, ctx, out);
            ctx.pop();
            out.push(')');
        }
        Expr::Let(n, t, v, b) => {
            let _ = write!(out, "(let {n} : ");
            show(t, ctx, out);
            out.push_str(" := ");
            show(v, ctx, out);
            out.push_str("; ");
            ctx.push(n.to_string());
            show(b, ctx, out);
            ctx.pop();
            out.push(')');
        }
        Expr::Lit(Lit::Nat(ls)) => {
            if ls.len() <= 1 {
                let _ = write!(out, "{}", ls.first().copied().unwrap_or(0));
            } else {
                let _ = write!(out, "<nat {} limbs>", ls.len());
            }
        }
        Expr::Lit(Lit::Str(s)) => {
            let _ = write!(out, "{s:?}");
        }
        Expr::Proj(s, i, x) => {
            show(x, ctx, out);
            let _ = write!(out, ".{s}.{i}");
        }
    }
}
