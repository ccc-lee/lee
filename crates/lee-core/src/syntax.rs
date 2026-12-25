//! The `.core` text format: lexer and parser.
//!
//! The parser is not trusted for soundness: the kernel checks whatever it
//! reads, and `lee-check --show` prints what was read. See `doc/core-format.md`.

use crate::bignum::BigNat;
use crate::env::Transparency;
use crate::expr::{Binder, BinderInfo, Expr, Mult};
use crate::inductive::{IndBlock, IndType};
use crate::level::{Level, Name};
use std::fmt;

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Ident(String),
    Num(String),
    /// `.{`, directly after an identifier.
    DotBrace,
    Sym(&'static str),
    Eof,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pos {
    pub line: u32,
    pub col: u32,
}

#[derive(Debug, Clone)]
pub struct ParseError {
    pub pos: Pos,
    pub msg: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}:{}: {}", self.pos.line, self.pos.col, self.msg)
    }
}

const SYMS: [&str; 17] = [
    ":=", "=>", "->", "→", "(", ")", "{", "}", "[", "]", ":", ",", "|", ";", "+", "λ", "∀",
];
pub const KEYWORDS: [&str; 18] = [
    "proj",
    "fun",
    "let",
    "Sort",
    "Type",
    "Prop",
    "axiom",
    "def",
    "abbrev",
    "opaque",
    "theorem",
    "inductive",
    "mutual",
    "end",
    "unfolding",
    "max",
    "imax",
    "_",
];

fn is_ident_start(c: char) -> bool {
    c.is_alphabetic() || c == '_' || (c as u32 > 0x7f && !"→λ∀".contains(c))
}
fn is_ident_char(c: char) -> bool {
    is_ident_start(c) || c.is_ascii_digit() || c == '\'' || c == '!' || c == '?'
}

pub fn lex(src: &str) -> Result<Vec<(Tok, Pos)>, ParseError> {
    let chars: Vec<char> = src.chars().collect();
    let mut i = 0;
    let (mut line, mut col) = (1u32, 1u32);
    let mut out = Vec::new();
    let adv = |i: &mut usize, line: &mut u32, col: &mut u32, chars: &[char]| {
        if chars[*i] == '\n' {
            *line += 1;
            *col = 1;
        } else {
            *col += 1;
        }
        *i += 1;
    };
    while i < chars.len() {
        let c = chars[i];
        let pos = Pos { line, col };
        if c.is_whitespace() {
            adv(&mut i, &mut line, &mut col, &chars);
            continue;
        }
        if c == '-' && chars.get(i + 1) == Some(&'-') {
            while i < chars.len() && chars[i] != '\n' {
                adv(&mut i, &mut line, &mut col, &chars);
            }
            continue;
        }
        if c.is_ascii_digit() {
            let mut s = String::new();
            while i < chars.len() && (chars[i].is_ascii_digit() || chars[i] == '_') {
                if chars[i] != '_' {
                    s.push(chars[i]);
                }
                adv(&mut i, &mut line, &mut col, &chars);
            }
            out.push((Tok::Num(s), pos));
            continue;
        }
        if is_ident_start(c) {
            let mut s = String::new();
            loop {
                while i < chars.len() && is_ident_char(chars[i]) {
                    s.push(chars[i]);
                    adv(&mut i, &mut line, &mut col, &chars);
                }
                // A dot continues a dotted name, unless it starts `.{`.
                if i + 1 < chars.len() && chars[i] == '.' && is_ident_start(chars[i + 1]) {
                    s.push('.');
                    adv(&mut i, &mut line, &mut col, &chars);
                    continue;
                }
                break;
            }
            out.push((Tok::Ident(s), pos));
            if i + 1 < chars.len() && chars[i] == '.' && chars[i + 1] == '{' {
                let p2 = Pos { line, col };
                adv(&mut i, &mut line, &mut col, &chars);
                adv(&mut i, &mut line, &mut col, &chars);
                out.push((Tok::DotBrace, p2));
            }
            continue;
        }
        let rest: String = chars[i..chars.len().min(i + 2)].iter().collect();
        if let Some(s) = SYMS.iter().find(|s| rest.starts_with(**s)) {
            for _ in 0..s.chars().count() {
                adv(&mut i, &mut line, &mut col, &chars);
            }
            out.push((Tok::Sym(s), pos));
            continue;
        }
        return Err(ParseError {
            pos,
            msg: format!("unexpected character `{c}`"),
        });
    }
    out.push((Tok::Eof, Pos { line, col }));
    Ok(out)
}

/// A top-level command of a `.core` file.
#[derive(Clone, Debug)]
pub enum Command {
    Axiom {
        name: Name,
        lparams: Vec<Name>,
        ty: Expr,
    },
    Def {
        name: Name,
        lparams: Vec<Name>,
        ty: Expr,
        value: Expr,
        transparency: Transparency,
        unfold: Vec<Name>,
    },
    Theorem {
        name: Name,
        lparams: Vec<Name>,
        ty: Expr,
        value: Expr,
        unfold: Vec<Name>,
    },
    Inductive(IndBlock),
    /// `init_quot`: declares the quotient constants.
    Quot,
}

impl Command {
    pub fn name(&self) -> Name {
        match self {
            Command::Axiom { name, .. }
            | Command::Def { name, .. }
            | Command::Theorem { name, .. } => name.clone(),
            Command::Inductive(b) => b.types[0].name.clone(),
            Command::Quot => "Quot".into(),
        }
    }
}

pub struct Parser {
    toks: Vec<(Tok, Pos)>,
    i: usize,
    /// Bound variable names, innermost last.
    scope: Vec<Name>,
}

type PResult<T> = Result<T, ParseError>;

impl Parser {
    pub fn new(src: &str) -> PResult<Parser> {
        Ok(Parser {
            toks: lex(src)?,
            i: 0,
            scope: Vec::new(),
        })
    }

    fn peek(&self) -> &Tok {
        &self.toks[self.i].0
    }
    fn peek_at(&self, k: usize) -> &Tok {
        &self.toks[(self.i + k).min(self.toks.len() - 1)].0
    }
    fn pos(&self) -> Pos {
        self.toks[self.i].1
    }
    fn next(&mut self) -> Tok {
        let t = self.toks[self.i].0.clone();
        if self.i + 1 < self.toks.len() {
            self.i += 1;
        }
        t
    }
    fn err<T>(&self, msg: impl Into<String>) -> PResult<T> {
        Err(ParseError {
            pos: self.pos(),
            msg: msg.into(),
        })
    }
    fn is_sym(&self, s: &str) -> bool {
        matches!(self.peek(), Tok::Sym(x) if *x == s)
    }
    fn is_kw(&self, s: &str) -> bool {
        matches!(self.peek(), Tok::Ident(x) if x == s)
    }
    fn expect_sym(&mut self, s: &str) -> PResult<()> {
        if self.is_sym(s) || (s == "→" && self.is_sym("->")) {
            self.next();
            Ok(())
        } else {
            self.err(format!("expected `{s}`, found {}", show_tok(self.peek())))
        }
    }
    fn expect_kw(&mut self, s: &str) -> PResult<()> {
        if self.is_kw(s) {
            self.next();
            Ok(())
        } else {
            self.err(format!("expected `{s}`, found {}", show_tok(self.peek())))
        }
    }
    fn ident(&mut self) -> PResult<String> {
        match self.peek().clone() {
            Tok::Ident(s) if !KEYWORDS.contains(&s.as_str()) || s == "_" => {
                self.next();
                Ok(s)
            }
            t => self.err(format!("expected a name, found {}", show_tok(&t))),
        }
    }
    fn is_arrow(&self) -> bool {
        self.is_sym("→") || self.is_sym("->")
    }

    pub fn at_eof(&self) -> bool {
        *self.peek() == Tok::Eof
    }

    // ---- levels ----

    fn level_params(&mut self) -> PResult<Vec<Name>> {
        let mut ps = Vec::new();
        if *self.peek() == Tok::DotBrace {
            self.next();
            while !self.is_sym("}") {
                ps.push(self.ident()?.into());
                if self.is_sym(",") {
                    self.next();
                }
            }
            self.next();
        }
        Ok(ps)
    }

    fn level(&mut self) -> PResult<Level> {
        if self.is_kw("max") || self.is_kw("imax") {
            let imax = self.is_kw("imax");
            self.next();
            let a = self.level_atom()?;
            let b = self.level_atom()?;
            return Ok(if imax {
                Level::imax(a, b)
            } else {
                Level::max(a, b)
            });
        }
        let mut l = self.level_atom()?;
        while self.is_sym("+") {
            self.next();
            let Tok::Num(n) = self.next() else {
                return self.err("expected a number after `+`");
            };
            let k: u32 = n.parse().map_err(|_| ParseError {
                pos: self.pos(),
                msg: "level offset too large".into(),
            })?;
            if k > 1000 {
                return self.err("level offset too large");
            }
            for _ in 0..k {
                l = Level::succ(l);
            }
        }
        Ok(l)
    }

    fn level_atom(&mut self) -> PResult<Level> {
        match self.peek().clone() {
            Tok::Num(n) => {
                self.next();
                let k: u32 = n.parse().map_err(|_| ParseError {
                    pos: self.pos(),
                    msg: "level too large".into(),
                })?;
                if k > 1000 {
                    return self.err("level too large");
                }
                Ok(Level::of_nat(k))
            }
            Tok::Sym("(") => {
                self.next();
                let l = self.level()?;
                self.expect_sym(")")?;
                Ok(l)
            }
            Tok::Ident(_) => Ok(Level::Param(self.ident()?.into())),
            t => self.err(format!("expected a universe level, found {}", show_tok(&t))),
        }
    }

    // ---- terms ----

    pub fn term(&mut self) -> PResult<Expr> {
        if self.is_kw("fun") || self.is_sym("λ") {
            self.next();
            let groups = self.binder_groups()?;
            if groups.is_empty() {
                return self.err("expected binders after `fun`");
            }
            self.expect_sym("=>")?;
            return self.close_binders(groups, false);
        }
        if self.is_kw("let") {
            self.next();
            let x: Name = self.ident()?.into();
            self.expect_sym(":")?;
            let t = self.term()?;
            self.expect_sym(":=")?;
            let v = self.term()?;
            self.expect_sym(";")?;
            self.scope.push(x.clone());
            let body = self.term();
            self.scope.pop();
            return Ok(Expr::let_(x, t, v, body?));
        }
        if self.is_sym("∀") {
            self.next();
            let groups = self.binder_groups()?;
            self.expect_sym(",")?;
            return self.close_binders(groups, true);
        }
        // A dependent arrow `(x : A) → B` starts with binder groups followed by an arrow.
        if self.looks_like_binder() {
            let save = self.i;
            let groups = self.binder_groups()?;
            if self.is_arrow() {
                self.next();
                return self.close_binders(groups, true);
            }
            // Not a Π: undo (the groups pushed nothing permanent to scope).
            for _ in groups.iter().flat_map(|g| g.0.iter()) {
                self.scope.pop();
            }
            self.i = save;
        }
        let lhs = self.app()?;
        if self.is_arrow() {
            self.next();
            self.scope.push("_".into());
            let rhs = self.term();
            self.scope.pop();
            return Ok(Expr::pi(Binder::new("a"), lhs, rhs?));
        }
        Ok(lhs)
    }

    fn looks_like_binder(&self) -> bool {
        let open = matches!(self.peek(), Tok::Sym("(") | Tok::Sym("{") | Tok::Sym("["));
        if !open {
            return false;
        }
        // ( [0|1]? ident+ :
        let mut k = 1;
        if matches!(self.peek_at(k), Tok::Num(n) if n == "0" || n == "1") {
            k += 1;
        }
        let mut any = false;
        while let Tok::Ident(s) = self.peek_at(k) {
            if KEYWORDS.contains(&s.as_str()) && s != "_" {
                return false;
            }
            any = true;
            k += 1;
        }
        any && matches!(self.peek_at(k), Tok::Sym(":"))
    }

    /// Parses binder groups, pushing their names on the scope as it goes
    /// (later types see earlier names). Returns (names, type, binder info, mult).
    fn binder_groups(&mut self) -> PResult<Vec<(Vec<Name>, Expr, BinderInfo, Mult)>> {
        let mut groups = Vec::new();
        while self.looks_like_binder() {
            let close = match self.next() {
                Tok::Sym("(") => ")",
                Tok::Sym("{") => "}",
                _ => "]",
            };
            let info = match close {
                ")" => BinderInfo::Default,
                "}" => BinderInfo::Implicit,
                _ => BinderInfo::Instance,
            };
            let mut mult = Mult::Many;
            if let Tok::Num(n) = self.peek().clone() {
                self.next();
                mult = if n == "0" { Mult::Zero } else { Mult::One };
            }
            let mut names = Vec::new();
            while let Tok::Ident(_) = self.peek() {
                names.push(Name::from(self.ident()?));
            }
            self.expect_sym(":")?;
            let ty = self.term()?;
            self.expect_sym(close)?;
            for n in &names {
                self.scope.push(n.clone());
            }
            groups.push((names, ty, info, mult));
        }
        Ok(groups)
    }

    /// Builds the term after the binders, then wraps it. The binders' types
    /// were parsed with earlier binders in scope, but a type inside a group of
    /// several names is the same for each, so it must be lifted.
    fn close_binders(
        &mut self,
        groups: Vec<(Vec<Name>, Expr, BinderInfo, Mult)>,
        pi: bool,
    ) -> PResult<Expr> {
        let total: usize = groups.iter().map(|g| g.0.len()).sum();
        let body = self.term();
        for _ in 0..total {
            self.scope.pop();
        }
        let mut body = body?;
        for (names, ty, info, mult) in groups.into_iter().rev() {
            let n = names.len();
            for (j, name) in names.into_iter().enumerate().rev() {
                // `ty` was parsed with the group's names not yet in scope; under
                // j earlier names of the same group it must be lifted by j.
                let t = lift(&ty, j as u32);
                let b = Binder { name, mult, info };
                body = if pi {
                    Expr::pi(b, t, body)
                } else {
                    Expr::lam(b, t, body)
                };
            }
            let _ = n;
        }
        Ok(body)
    }

    fn app(&mut self) -> PResult<Expr> {
        let mut f = if matches!(self.peek(), Tok::Ident(s) if s == "proj") {
            // proj S i x
            self.next();
            let s = self.ident()?;
            let Tok::Num(i) = self.next() else {
                return self.err("`proj` needs a field index");
            };
            let Ok(i) = i.parse::<u32>() else {
                return self.err("`proj` field index too large");
            };
            let x = self.atom()?;
            Expr::proj(s.into(), i, x)
        } else {
            self.atom()?
        };
        while self.starts_atom() {
            let a = self.atom()?;
            f = Expr::app(f, a);
        }
        Ok(f)
    }

    fn starts_atom(&self) -> bool {
        match self.peek() {
            Tok::Ident(s) => !matches!(
                s.as_str(),
                "fun"
                    | "let"
                    | "proj"
                    | "init_quot"
                    | "axiom"
                    | "def"
                    | "abbrev"
                    | "opaque"
                    | "theorem"
                    | "inductive"
                    | "mutual"
                    | "end"
                    | "unfolding"
            ),
            Tok::Num(_) => true,
            Tok::Sym("(") => !self.looks_like_binder(),
            _ => false,
        }
    }

    fn atom(&mut self) -> PResult<Expr> {
        match self.peek().clone() {
            Tok::Num(n) => {
                self.next();
                Ok(Expr::nat(BigNat::parse(&n).unwrap()))
            }
            Tok::Sym("(") => {
                self.next();
                let t = self.term()?;
                self.expect_sym(")")?;
                Ok(t)
            }
            Tok::Ident(s) if s == "Prop" => {
                self.next();
                Ok(Expr::prop())
            }
            Tok::Ident(s) if s == "Type" => {
                self.next();
                Ok(Expr::sort(Level::of_nat(1)))
            }
            Tok::Ident(s) if s == "Sort" => {
                self.next();
                let l = self.level_atom()?;
                Ok(Expr::sort(l))
            }
            Tok::Ident(_) => {
                let name = self.ident()?;
                if *self.peek() == Tok::DotBrace {
                    self.next();
                    let mut ls = Vec::new();
                    while !self.is_sym("}") {
                        ls.push(self.level()?);
                        if self.is_sym(",") {
                            self.next();
                        }
                    }
                    self.next();
                    return Ok(Expr::cnst(name.into(), ls));
                }
                if let Some(k) = self.scope.iter().rev().position(|s| **s == *name) {
                    if name == "_" {
                        return self.err("`_` cannot be referred to");
                    }
                    return Ok(Expr::bvar(k as u32));
                }
                Ok(Expr::cnst(name.into(), vec![]))
            }
            t => self.err(format!("expected a term, found {}", show_tok(&t))),
        }
    }

    // ---- commands ----

    pub fn command(&mut self) -> PResult<Command> {
        let Tok::Ident(kw) = self.peek().clone() else {
            return self.err("expected a declaration");
        };
        match kw.as_str() {
            "init_quot" => {
                self.next();
                Ok(Command::Quot)
            }
            "axiom" => {
                self.next();
                let name: Name = self.ident()?.into();
                let lparams = self.level_params()?;
                self.expect_sym(":")?;
                let ty = self.term()?;
                Ok(Command::Axiom { name, lparams, ty })
            }
            "def" | "abbrev" | "opaque" | "theorem" => {
                self.next();
                let name: Name = self.ident()?.into();
                let lparams = self.level_params()?;
                self.expect_sym(":")?;
                let ty = self.term()?;
                let mut unfold = Vec::new();
                if self.is_kw("unfolding") {
                    if kw == "abbrev" {
                        return self.err("an abbrev unfolds everything it needs already; `unfolding` is not allowed");
                    }
                    self.next();
                    while let Tok::Ident(s) = self.peek().clone() {
                        if KEYWORDS.contains(&s.as_str()) {
                            break;
                        }
                        self.next();
                        unfold.push(s.into());
                    }
                }
                self.expect_sym(":=")?;
                let value = self.term()?;
                Ok(match kw.as_str() {
                    "theorem" => Command::Theorem {
                        name,
                        lparams,
                        ty,
                        value,
                        unfold,
                    },
                    "abbrev" => Command::Def {
                        name,
                        lparams,
                        ty,
                        value,
                        transparency: Transparency::Abbrev,
                        unfold,
                    },
                    "opaque" => Command::Def {
                        name,
                        lparams,
                        ty,
                        value,
                        transparency: Transparency::Sealed,
                        unfold,
                    },
                    _ => Command::Def {
                        name,
                        lparams,
                        ty,
                        value,
                        transparency: Transparency::Opaque,
                        unfold,
                    },
                })
            }
            "inductive" => {
                let (lparams, nparams, t) = self.inductive_type()?;
                Ok(Command::Inductive(IndBlock {
                    lparams,
                    nparams,
                    types: vec![t],
                }))
            }
            "mutual" => {
                self.next();
                let mut types = Vec::new();
                let mut first: Option<(Vec<Name>, usize)> = None;
                while self.is_kw("inductive") {
                    let (lparams, nparams, t) = self.inductive_type()?;
                    match &first {
                        None => first = Some((lparams, nparams)),
                        Some((l, n)) => {
                            if *l != lparams || *n != nparams {
                                return self.err("the types of a mutual block must have the same universe parameters and number of parameters");
                            }
                        }
                    }
                    types.push(t);
                }
                self.expect_kw("end")?;
                let Some((lparams, nparams)) = first else {
                    return self.err("`mutual` needs an `inductive`");
                };
                Ok(Command::Inductive(IndBlock {
                    lparams,
                    nparams,
                    types,
                }))
            }
            other => self.err(format!("expected a declaration, found `{other}`")),
        }
    }

    /// `inductive Name.{us} params : indices → Sort l | c : T ...`
    fn inductive_type(&mut self) -> PResult<(Vec<Name>, usize, IndType)> {
        self.expect_kw("inductive")?;
        let name: Name = self.ident()?.into();
        let lparams = self.level_params()?;
        let groups = self.binder_groups()?;
        let nparams: usize = groups.iter().map(|g| g.0.len()).sum();
        self.expect_sym(":")?;
        let ity = self.term()?;
        let mut ctors = Vec::new();
        while self.is_sym("|") {
            self.next();
            let short = self.ident()?;
            self.expect_sym(":")?;
            let cty = self.term()?;
            // `_root_.c` names a constructor outside the type's namespace
            // (Lean's private constructors).
            let full = match short.strip_prefix("_root_.") {
                Some(n) => n.to_string(),
                None => format!("{name}.{short}"),
            };
            ctors.push((Name::from(full), cty));
        }
        // Wrap the type and constructor types with the parameters.
        for _ in 0..nparams {
            self.scope.pop();
        }
        let wrap = |body: Expr| -> Expr {
            let mut body = body;
            for (names, ty, info, mult) in groups.iter().rev() {
                for (j, n) in names.iter().enumerate().rev() {
                    let b = Binder {
                        name: n.clone(),
                        mult: *mult,
                        info: *info,
                    };
                    body = Expr::pi(b, lift(ty, j as u32), body);
                }
            }
            body
        };
        let ty = wrap(ity);
        let ctors = ctors.into_iter().map(|(n, t)| (n, wrap(t))).collect();
        Ok((lparams, nparams, IndType { name, ty, ctors }))
    }
}

/// Lifts loose bound variables by `k`.
pub fn lift(e: &Expr, k: u32) -> Expr {
    if k == 0 || e.is_closed() {
        return e.clone();
    }
    lift_at(e, 0, k)
}

fn lift_at(e: &Expr, depth: u32, k: u32) -> Expr {
    use crate::expr::Kind;
    if e.bvar_range() <= depth {
        return e.clone();
    }
    match e.kind() {
        Kind::BVar(i) if *i >= depth => Expr::bvar(i + k),
        Kind::App(f, a) => Expr::app(lift_at(f, depth, k), lift_at(a, depth, k)),
        Kind::Lam(b, t, x) => Expr::lam(b.clone(), lift_at(t, depth, k), lift_at(x, depth + 1, k)),
        Kind::Pi(b, t, x) => Expr::pi(b.clone(), lift_at(t, depth, k), lift_at(x, depth + 1, k)),
        Kind::Let(n, t, v, x) => Expr::let_(
            n.clone(),
            lift_at(t, depth, k),
            lift_at(v, depth, k),
            lift_at(x, depth + 1, k),
        ),
        Kind::Proj(s, i, x) => Expr::proj(s.clone(), *i, lift_at(x, depth, k)),
        _ => e.clone(),
    }
}

fn show_tok(t: &Tok) -> String {
    match t {
        Tok::Ident(s) => format!("`{s}`"),
        Tok::Num(s) => format!("`{s}`"),
        Tok::DotBrace => "`.{`".into(),
        Tok::Sym(s) => format!("`{s}`"),
        Tok::Eof => "the end of the file".into(),
    }
}

/// Parses a whole file.
pub fn parse_file(src: &str) -> PResult<Vec<Command>> {
    let mut p = Parser::new(src)?;
    let mut out = Vec::new();
    while !p.at_eof() {
        out.push(p.command()?);
    }
    Ok(out)
}
