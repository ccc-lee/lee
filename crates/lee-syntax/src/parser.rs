//! The parser: a Pratt parser for terms, with column-based layout.
//!
//! Layout: the parser keeps a stack of frames. A token is visible when its
//! column is at least the frame's `min_col`, or when it is one of a few
//! continuation tokens (`|`, `then`, `else`) at the frame's `exc_col`. An
//! invisible token ends whatever is being parsed. Declarations start at
//! column 1; their bodies see columns from 2. Inside brackets layout is off.

use crate::ast::*;
use crate::lexer::{lex, Tok, Token, KEYWORDS};
use std::fmt;

#[derive(Debug, Clone)]
pub struct ParseError {
    pub pos: Pos,
    pub msg: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}: {}", self.pos, self.msg)
    }
}

type PResult<T> = Result<T, ParseError>;

#[derive(Clone, Copy)]
struct Frame {
    min_col: u32,
    exc_col: Option<u32>,
    /// This token is visible whatever its column (the first of a statement).
    start: Option<usize>,
}

pub struct Parser {
    toks: Vec<Token>,
    i: usize,
    frames: Vec<Frame>,
    /// Inside `for x in e do` and `unless c do`: `do` ends `e`.
    no_trailing_do: bool,
    /// The column of the `if` whose `else if` is being parsed in a `do`.
    else_if_col: Option<u32>,
    /// Names declared with `universe`: `Type u` takes them as levels.
    universes: Vec<String>,
    /// Macro expansions in progress (a bound stops a macro that expands to
    /// itself).
    expansions: usize,
    /// Declarations that follow the one `decl` returned (`open X in d`).
    pending: Vec<Decl>,
}

const CONT: &[&str] = &["then", "else"];

fn binop_info(t: &Tok) -> Option<(&'static str, u32, bool)> {
    // (op, precedence, right-assoc)
    let s = match t {
        Tok::Sym(s) => *s,
        _ => return None,
    };
    Some(match s {
        "<|" | "$" => ("<|", 10, true),
        "|>" => ("|>", 10, false),
        "↔" => ("↔", 20, false),
        "∨" => ("∨", 30, true),
        "||" => ("||", 30, true),
        "∧" => ("∧", 35, true),
        "&&" => ("&&", 35, true),
        "×" => ("×", 35, true),
        "=" => ("=", 50, false),
        "==" => ("==", 50, false),
        "!=" => ("!=", 50, false),
        "≠" => ("≠", 50, false),
        "∈" => ("∈", 50, false),
        "∉" => ("∉", 50, false),
        "<" => ("<", 50, false),
        ">" => (">", 50, false),
        "<=" | "≤" => ("≤", 50, false),
        ">=" | "≥" => ("≥", 50, false),
        ">>=" => (">>=", 55, false),
        "<$>" => ("<$>", 100, true),
        "|||" => ("|||", 55, false),
        "^^^" => ("^^^", 58, false),
        "&&&" => ("&&&", 60, false),
        "<<<" => ("<<<", 75, false),
        ">>>" => (">>>", 75, false),
        "++" => ("++", 65, false),
        "::" => ("::", 67, true),
        "+" => ("+", 65, false),
        "-" => ("-", 65, false),
        "*" => ("*", 70, false),
        "/" => ("/", 70, false),
        "%" => ("%", 70, false),
        "^" => ("^", 75, true),
        "▸" => ("▸", 75, true),
        "∘" => ("∘", 90, true),
        _ => return None,
    })
}

impl Parser {
    pub fn new(src: &str) -> PResult<Parser> {
        let toks = lex(src).map_err(|e| ParseError {
            pos: e.pos,
            msg: e.msg,
        })?;
        Ok(Parser {
            no_trailing_do: false,
            else_if_col: None,
            universes: Vec::new(),
            expansions: 0,
            pending: Vec::new(),
            toks,
            i: 0,
            frames: vec![Frame {
                min_col: 0,
                exc_col: None,
                start: None,
            }],
        })
    }

    // ---- token access -------------------------------------------------

    fn frame(&self) -> Frame {
        *self.frames.last().unwrap()
    }

    fn visible_at(&self, k: usize) -> bool {
        let t = &self.toks[(self.i + k).min(self.toks.len() - 1)];
        if t.tok == Tok::Eof {
            return false;
        }
        let f = self.frame();
        if t.pos.col >= f.min_col || f.start == Some(self.i + k) {
            return true;
        }
        if f.exc_col == Some(t.pos.col) {
            return matches!(&t.tok, Tok::Sym("|"))
                || matches!(&t.tok, Tok::Ident(s) if CONT.contains(&s.as_str()));
        }
        false
    }

    fn peek(&self) -> &Tok {
        if self.visible_at(0) {
            &self.toks[self.i].tok
        } else {
            &Tok::Eof
        }
    }
    fn peek_at(&self, k: usize) -> &Tok {
        // Lookahead ignores layout (used only within one construct).
        &self.toks[(self.i + k).min(self.toks.len() - 1)].tok
    }
    /// `x :=` as the first thing on its line: a structure instance's next
    /// field when written one per line (#13).
    fn field_line_start(&self) -> bool {
        matches!(self.peek(), Tok::Ident(_))
            && matches!(self.peek_at(1), Tok::Sym(":="))
            && self.i > 0
            && self.toks[self.i - 1].pos.line < self.toks[self.i].pos.line
    }
    fn raw(&self) -> &Token {
        &self.toks[self.i]
    }
    fn pos(&self) -> Pos {
        self.toks[self.i].pos
    }
    fn next(&mut self) -> Tok {
        let t = self.toks[self.i].tok.clone();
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
        matches!(self.peek(), Tok::Ident(x) if x == s) && !self.raw().quoted
    }
    /// Whether `s`, the current token's text, is a keyword (a `«…»` name
    /// never is).
    fn kw(&self, s: &str) -> bool {
        KEYWORDS.contains(&s) && !self.raw().quoted
    }
    fn eat_sym(&mut self, s: &str) -> bool {
        if self.is_sym(s) {
            self.next();
            true
        } else {
            false
        }
    }
    fn eat_kw(&mut self, s: &str) -> bool {
        if self.is_kw(s) {
            self.next();
            true
        } else {
            false
        }
    }
    fn expect_sym(&mut self, s: &str) -> PResult<()> {
        if self.eat_sym(s) {
            Ok(())
        } else {
            self.err(format!("expected `{s}`, found {}", self.describe()))
        }
    }
    fn expect_kw(&mut self, s: &str) -> PResult<()> {
        if self.eat_kw(s) {
            Ok(())
        } else {
            self.err(format!("expected `{s}`, found {}", self.describe()))
        }
    }
    fn describe(&self) -> String {
        match self.peek() {
            Tok::Eof if self.raw().tok != Tok::Eof => {
                format!(
                    "the end of the expression (the next token, at {}, is not indented enough)",
                    self.pos()
                )
            }
            t => describe(t),
        }
    }
    fn is_arrow(&self) -> bool {
        self.is_sym("→") || self.is_sym("->")
    }
    fn is_larrow(&self) -> bool {
        self.is_sym("←") || self.is_sym("<-")
    }
    fn is_fatarrow(&self) -> bool {
        self.is_sym("=>")
    }

    fn ident(&mut self) -> PResult<String> {
        match self.peek().clone() {
            Tok::Ident(s) if !self.kw(&s) => {
                self.next();
                Ok(s)
            }
            _ => self.err(format!("expected a name, found {}", self.describe())),
        }
    }

    fn with_frame<T>(
        &mut self,
        f: Frame,
        body: impl FnOnce(&mut Self) -> PResult<T>,
    ) -> PResult<T> {
        self.frames.push(f);
        let r = body(self);
        self.frames.pop();
        r
    }

    fn no_layout<T>(&mut self, body: impl FnOnce(&mut Self) -> PResult<T>) -> PResult<T> {
        self.with_frame(
            Frame {
                min_col: 0,
                exc_col: None,
                start: None,
            },
            body,
        )
    }

    fn indented<T>(&mut self, col: u32, body: impl FnOnce(&mut Self) -> PResult<T>) -> PResult<T> {
        let min = col.max(self.frame().min_col);
        self.with_frame(
            Frame {
                min_col: min,
                exc_col: None,
                start: None,
            },
            body,
        )
    }

    // ---- levels ---------------------------------------------------------

    fn level(&mut self) -> PResult<Level> {
        if self.eat_kw_raw("max") {
            let a = self.level_atom()?;
            let b = self.level_atom()?;
            return Ok(Level::Max(Box::new(a), Box::new(b)));
        }
        if self.eat_kw_raw("imax") {
            let a = self.level_atom()?;
            let b = self.level_atom()?;
            return Ok(Level::IMax(Box::new(a), Box::new(b)));
        }
        let mut l = self.level_atom()?;
        while self.is_sym("+") {
            self.next();
            let Tok::Num(n) = self.next() else {
                return self.err("expected a number");
            };
            l = Level::Succ(Box::new(l), n.parse().unwrap_or(0));
        }
        Ok(l)
    }

    fn eat_kw_raw(&mut self, s: &str) -> bool {
        if matches!(self.peek(), Tok::Ident(x) if x == s) {
            self.next();
            true
        } else {
            false
        }
    }

    fn level_atom(&mut self) -> PResult<Level> {
        match self.peek().clone() {
            Tok::Num(n) => {
                self.next();
                Ok(Level::Num(n.parse().unwrap_or(0)))
            }
            Tok::Sym("(") => {
                self.next();
                let l = self.no_layout(|p| p.level())?;
                self.expect_sym(")")?;
                Ok(l)
            }
            Tok::Ident(s) if s == "_" => {
                self.next();
                Ok(Level::Hole)
            }
            Tok::Ident(s) if !KEYWORDS.contains(&s.as_str()) => {
                self.next();
                Ok(Level::Name(s))
            }
            _ => self.err(format!(
                "expected a universe level, found {}",
                self.describe()
            )),
        }
    }

    fn explicit_levels(&mut self) -> PResult<Option<Vec<Level>>> {
        if *self.peek() == Tok::DotBrace {
            self.next();
            let ls = self.no_layout(|p| {
                let mut ls = Vec::new();
                while !p.is_sym("}") {
                    ls.push(p.level()?);
                    if !p.eat_sym(",") {
                        break;
                    }
                }
                Ok(ls)
            })?;
            self.expect_sym("}")?;
            Ok(Some(ls))
        } else {
            Ok(None)
        }
    }

    fn level_params(&mut self) -> PResult<Vec<String>> {
        Ok(match self.explicit_levels()? {
            None => vec![],
            Some(ls) => ls
                .into_iter()
                .map(|l| match l {
                    Level::Name(n) => Ok(n),
                    _ => self.err("expected universe parameter names"),
                })
                .collect::<PResult<_>>()?,
        })
    }

    // ---- binders -----------------------------------------------------------

    /// Does a binder group start here: `(x y : T)`, `{x : T}`, `[C α]`, `(0 x : T)`?
    fn at_binder_group(&self) -> bool {
        let open = match self.peek() {
            Tok::Sym("(") | Tok::Sym("{") | Tok::Sym("⟨") => true,
            Tok::Sym("[") => return true,
            _ => false,
        };
        if !open {
            return false;
        }
        let mut k = 1;
        if matches!(self.peek_at(k), Tok::Num(n) if n == "0" || n == "1") {
            k += 1;
        }
        let mut any = false;
        while let Tok::Ident(s) = self.peek_at(k) {
            if KEYWORDS.contains(&s.as_str()) {
                return false;
            }
            any = true;
            k += 1;
        }
        any && matches!(self.peek_at(k), Tok::Sym(":"))
            || (matches!(self.peek(), Tok::Sym("{"))
                && any
                && matches!(self.peek_at(k), Tok::Sym("}")))
    }

    /// Binder groups for declarations and Π: `(x y : A) {z : B} [C α]`.
    fn binder_groups(&mut self, allow_bare: bool) -> PResult<Vec<Binder>> {
        let mut out = Vec::new();
        loop {
            if self.at_binder_group() {
                out.extend(self.binder_group()?);
            } else if allow_bare {
                match self.peek().clone() {
                    Tok::Ident(s) if !KEYWORDS.contains(&s.as_str()) => {
                        let pos = self.pos();
                        self.next();
                        out.push(Binder {
                            name: s,
                            ty: None,
                            kind: BinderKind::Explicit,
                            mult: Mult::Many,
                            pos,
                        });
                    }
                    _ => break,
                }
            } else {
                break;
            }
        }
        Ok(out)
    }

    fn binder_group(&mut self) -> PResult<Vec<Binder>> {
        let pos = self.pos();
        let (close, kind) = match self.next() {
            Tok::Sym("(") => (")", BinderKind::Explicit),
            Tok::Sym("{") => ("}", BinderKind::Implicit),
            Tok::Sym("[") => ("]", BinderKind::Instance),
            _ => return self.err("expected a binder"),
        };
        self.no_layout(|p| {
            let mut mult = Mult::Many;
            if kind == BinderKind::Instance {
            } else if let Tok::Num(n) = p.peek().clone() {
                if n == "0" || n == "1" {
                    p.next();
                    mult = if n == "0" { Mult::Zero } else { Mult::One };
                }
            }
            // `[C α]` without a name
            if kind == BinderKind::Instance
                && !(matches!(p.peek(), Tok::Ident(_)) && matches!(p.peek_at(1), Tok::Sym(":")))
            {
                let ty = p.term()?;
                p.expect_sym(close)?;
                return Ok(vec![Binder {
                    name: "_inst".into(),
                    ty: Some(ty),
                    kind,
                    mult,
                    pos,
                }]);
            }
            let mut names = Vec::new();
            while let Tok::Ident(s) = p.peek().clone() {
                if KEYWORDS.contains(&s.as_str()) {
                    break;
                }
                names.push((s, p.pos()));
                p.next();
            }
            let ty = if p.eat_sym(":") {
                Some(p.term()?)
            } else {
                None
            };
            p.expect_sym(close)?;
            Ok(names
                .into_iter()
                .map(|(name, pos)| Binder {
                    name,
                    ty: ty.clone(),
                    kind,
                    mult,
                    pos,
                })
                .collect())
        })
    }

    // ---- terms --------------------------------------------------------------

    pub fn term(&mut self) -> PResult<Expr> {
        self.expr(0)
    }

    fn expr(&mut self, min_prec: u32) -> PResult<Expr> {
        let pos = self.pos();
        // Leading binders and keyword forms extend as far right as possible.
        if let Some(e) = self.leading()? {
            return Ok(e);
        }
        let mut lhs = self.prefix()?;
        loop {
            if self.is_arrow() && min_prec <= 25 {
                self.next();
                let rhs = self.expr(25)?;
                lhs = Expr {
                    pos,
                    kind: ExprKind::Arrow(Box::new(lhs), Box::new(rhs)),
                };
                continue;
            }
            // A postfix operator below `max` (those bind in `postfix`).
            if let Tok::Sym(s) = self.peek() {
                if let Some(op) = crate::notation::lookup_postfix(s) {
                    if op.prec >= min_prec {
                        self.next();
                        let f = Expr {
                            pos,
                            kind: ExprKind::Ident(op.func.clone(), None),
                        };
                        lhs = Expr {
                            pos,
                            kind: ExprKind::App(Box::new(f), vec![Arg::Pos(lhs)]),
                        };
                        continue;
                    }
                    break;
                }
            }
            let user = match self.peek() {
                Tok::Sym(s) if binop_info(self.peek()).is_none() => crate::notation::lookup(s),
                _ => None,
            };
            let Some((op, prec, right)) =
                binop_info(self.peek()).or_else(|| user.as_ref().map(|u| (u.sym, u.prec, u.right)))
            else {
                break;
            };
            if prec < min_prec {
                break;
            }
            self.next();
            let rhs = if let Some(e) = self.leading()? {
                e
            } else {
                self.expr(if right { prec } else { prec + 1 })?
            };
            if let Some((x, y, body)) = user.as_ref().and_then(|u| u.body.clone()) {
                // `let a✝ := lhs; let b✝ := rhs; let x := a✝; let y := b✝;
                // body`: the operands are bound outside each other's scope,
                // and the elaborator substitutes each value (no `let` is
                // left in the term).
                let (a, b) = (format!("{x}✝l"), format!("{y}✝r"));
                let var = |n: &str| Expr {
                    pos,
                    kind: ExprKind::Ident(n.to_string(), None),
                };
                // The sentinel type: the elaborator substitutes the value.
                let mk = |n: String, v: Expr, k: Expr| Expr {
                    pos,
                    kind: ExprKind::Let(
                        n,
                        vec![],
                        Some(Box::new(var("✝notation"))),
                        Box::new(v),
                        Box::new(k),
                    ),
                };
                let inner = mk(x, var(&a), mk(y, var(&b), body));
                lhs = mk(a.clone(), lhs, mk(b.clone(), rhs, inner));
                continue;
            }
            if let Some(u) = &user {
                let f = Expr {
                    pos,
                    kind: ExprKind::Ident(u.func.clone(), None),
                };
                lhs = Expr {
                    pos,
                    kind: ExprKind::App(Box::new(f), vec![Arg::Pos(lhs), Arg::Pos(rhs)]),
                };
                continue;
            }
            lhs = Expr {
                pos,
                kind: match op {
                    "▸" => ExprKind::Subst(Box::new(lhs), Box::new(rhs)),
                    _ => ExprKind::BinOp(op, Box::new(lhs), Box::new(rhs)),
                },
            };
        }
        Ok(lhs)
    }

    fn prefix(&mut self) -> PResult<Expr> {
        let pos = self.pos();
        if let Tok::Sym(s) = self.peek() {
            if let Some(op) = crate::notation::lookup_prefix(s) {
                self.next();
                let e = self.expr(op.prec)?;
                let f = Expr {
                    pos,
                    kind: ExprKind::Ident(op.func.clone(), None),
                };
                return Ok(Expr {
                    pos,
                    kind: ExprKind::App(Box::new(f), vec![Arg::Pos(e)]),
                });
            }
        }
        if self.eat_sym("¬") {
            let e = self.expr(40)?;
            return Ok(Expr {
                pos,
                kind: ExprKind::UnOp("¬", Box::new(e)),
            });
        }
        if self.is_sym("-") {
            self.next();
            let e = self.expr(75)?;
            return Ok(Expr {
                pos,
                kind: ExprKind::UnOp("-", Box::new(e)),
            });
        }
        // As in Lean, `!` takes its operand at precedence 40: `!a == b` is
        // `!(a == b)`, `!a && b` is `(!a) && b`.
        if self.is_sym("!") {
            self.next();
            let e = self.expr(40)?;
            return Ok(Expr {
                pos,
                kind: ExprKind::UnOp("!", Box::new(e)),
            });
        }
        self.app()
    }

    /// Forms that start with a keyword or binder and extend to the right.
    fn leading(&mut self) -> PResult<Option<Expr>> {
        let pos = self.pos();
        if self.is_kw("fun") || self.is_sym("λ") {
            self.next();
            return Ok(Some(self.lambda(pos)?));
        }
        if self.is_kw("let") {
            return Ok(Some(self.let_expr()?));
        }
        if self.is_kw("have") {
            let col = self.pos().col;
            self.next();
            let name = if matches!(self.peek(), Tok::Ident(_))
                && matches!(self.peek_at(1), Tok::Sym(":"))
            {
                Some(self.ident()?)
            } else {
                None
            };
            self.expect_sym(":")?;
            let ty = self.indented(col + 1, |p| p.term())?;
            self.expect_sym(":=")?;
            let val = self.indented(col + 1, |p| p.term())?;
            self.eat_sym(";");
            let body = self.indented(col, |p| p.term())?;
            return Ok(Some(Expr {
                pos,
                kind: ExprKind::Have(name, Box::new(ty), Box::new(val), Box::new(body)),
            }));
        }
        if self.is_kw("show") {
            self.next();
            let ty = self.term()?;
            let val = if self.eat_kw("from") || self.is_kw("by") {
                self.term()?
            } else {
                return self.err("expected `from` or `by` after `show T`");
            };
            return Ok(Some(Expr {
                pos,
                kind: ExprKind::Show(Box::new(ty), Box::new(val)),
            }));
        }
        if self.is_kw("if") {
            return Ok(Some(self.if_expr()?));
        }
        if self.is_kw("match") {
            return Ok(Some(self.match_expr()?));
        }
        if self.is_kw("do") {
            self.next();
            let stmts = self.do_block()?;
            return Ok(Some(Expr {
                pos,
                kind: ExprKind::Do(stmts),
            }));
        }
        if self.is_kw("by") {
            self.next();
            let tacs = self.tactic_seq()?;
            return Ok(Some(Expr {
                pos,
                kind: ExprKind::By(tacs),
            }));
        }
        if self.is_sym("∀") || self.is_sym("∃") {
            let exists = self.is_sym("∃");
            self.next();
            let mut bs = self.binder_groups(true)?;
            if bs.is_empty() {
                return self.err("expected binders");
            }
            if self.eat_sym(":") {
                // `∀ x y : T, p`: the type applies to the bare names.
                let ty = self.term()?;
                for b in bs.iter_mut() {
                    if b.ty.is_none() {
                        b.ty = Some(ty.clone());
                    }
                }
            }
            // `∀ x ∈ s, p` is `∀ x, x ∈ s → p`; `∃ x < n, p` is
            // `∃ x, x < n ∧ p` (also `∉ ≤ ≥ > ≠`).
            let mut bound = None;
            if let Tok::Sym(op) = self.peek().clone() {
                if let Some((op, _, _)) = binop_info(&Tok::Sym(op)) {
                    if matches!(op, "∈" | "∉" | "<" | "≤" | ">" | "≥" | "≠") {
                        self.next();
                        bound = Some((op, self.expr(51)?));
                    }
                }
            }
            self.expect_sym(",")?;
            let mut body = self.term()?;
            if let Some((op, rhs)) = bound {
                for b in bs.iter().rev() {
                    let var = Expr {
                        pos: b.pos,
                        kind: ExprKind::Ident(b.name.clone(), None),
                    };
                    let hyp = Expr {
                        pos,
                        kind: ExprKind::BinOp(op, Box::new(var), Box::new(rhs.clone())),
                    };
                    body = Expr {
                        pos,
                        kind: if exists {
                            ExprKind::BinOp("∧", Box::new(hyp), Box::new(body))
                        } else {
                            ExprKind::Arrow(Box::new(hyp), Box::new(body))
                        },
                    };
                }
            }
            return Ok(Some(Expr {
                pos,
                kind: if exists {
                    ExprKind::Exists(bs, Box::new(body))
                } else {
                    ExprKind::Pi(bs, Box::new(body))
                },
            }));
        }
        if self.at_binder_group() {
            // `(x : A) → B`: binder groups followed by an arrow.
            let save = self.i;
            if let Ok(bs) = self.binder_groups(false) {
                if self.is_arrow() {
                    self.next();
                    let body = self.expr(25)?;
                    return Ok(Some(Expr {
                        pos,
                        kind: ExprKind::Pi(bs, Box::new(body)),
                    }));
                }
            }
            self.i = save;
        }
        Ok(None)
    }

    fn lambda(&mut self, pos: Pos) -> PResult<Expr> {
        if self.is_sym("|") {
            let arms = self.arms()?;
            return Ok(Expr {
                pos,
                kind: ExprKind::LamMatch(arms),
            });
        }
        // `fun ⟨a, b⟩ c => e`: patterns, as a match.
        let mut binders = Vec::new();
        let mut pats: Vec<Pattern> = Vec::new();
        let mut has_pat = false;
        loop {
            if self.at_binder_group() {
                for b in self.binder_group()? {
                    pats.push(Pattern::Var(b.name.clone(), b.pos));
                    binders.push(b);
                }
            } else if self.is_sym("⟨") || (self.is_sym("(") && !self.at_binder_group()) {
                has_pat = true;
                let p = self.pattern_atom()?;
                pats.push(p);
                binders.push(Binder {
                    name: format!("_x{}", pats.len()),
                    ty: None,
                    kind: BinderKind::Explicit,
                    mult: Mult::Many,
                    pos: self.pos(),
                });
            } else if let Tok::Ident(s) = self.peek().clone() {
                if KEYWORDS.contains(&s.as_str()) {
                    break;
                }
                let bp = self.pos();
                self.next();
                pats.push(Pattern::Var(s.clone(), bp));
                binders.push(Binder {
                    name: s,
                    ty: None,
                    kind: BinderKind::Explicit,
                    mult: Mult::Many,
                    pos: bp,
                });
            } else {
                break;
            }
        }
        if binders.is_empty() {
            return self.err("expected binders after `fun`");
        }
        // `fun x y : T => e`: one type for the untyped names.
        if self.is_sym(":") && !has_pat {
            self.next();
            let ty = self.term()?;
            for b in binders.iter_mut().filter(|b| b.ty.is_none()) {
                b.ty = Some(ty.clone());
            }
        }
        if !self.is_fatarrow() {
            return self.err(format!("expected `=>`, found {}", self.describe()));
        }
        self.next();
        let body = self.term()?;
        if has_pat {
            let arm = Arm {
                pats,
                rhs: body,
                pos,
            };
            let discrs: Vec<Expr> = binders
                .iter()
                .map(|b| Expr {
                    pos: b.pos,
                    kind: ExprKind::Ident(b.name.clone(), None),
                })
                .collect();
            let m = Expr {
                pos,
                kind: ExprKind::Match(discrs, None, vec![arm]),
            };
            return Ok(Expr {
                pos,
                kind: ExprKind::Lam(binders, Box::new(m)),
            });
        }
        Ok(Expr {
            pos,
            kind: ExprKind::Lam(binders, Box::new(body)),
        })
    }

    /// `let rec` is reserved (local recursive functions may come in v1.x).
    fn no_let_rec(&self) -> PResult<()> {
        if matches!(self.peek(), Tok::Ident(s) if s == "rec")
            && matches!(self.peek_at(1), Tok::Ident(_))
        {
            return self.err(
                "`let rec` is not supported: write the recursive function as a `where` helper \
                 or a separate `def`, passing it what it uses",
            );
        }
        Ok(())
    }

    fn let_expr(&mut self) -> PResult<Expr> {
        let pos = self.pos();
        let col = pos.col;
        self.expect_kw("let")?;
        self.no_let_rec()?;
        if self.is_sym("⟨") || self.is_sym("(") {
            let pat = self.pattern_atom()?;
            self.expect_sym(":=")?;
            let val = self.indented(col + 1, |p| p.term())?;
            self.eat_sym(";");
            let body = self.indented(col, |p| p.term())?;
            return Ok(Expr {
                pos,
                kind: ExprKind::LetPat(pat, Box::new(val), Box::new(body)),
            });
        }
        let name = self.ident()?;
        let binders = self.binder_groups(true)?;
        let ty = if self.eat_sym(":") {
            Some(Box::new(self.indented(col + 1, |p| p.term())?))
        } else {
            None
        };
        self.expect_sym(":=")?;
        let val = self.indented(col + 1, |p| p.term())?;
        self.eat_sym(";");
        let body = self.indented(col, |p| p.term())?;
        Ok(Expr {
            pos,
            kind: ExprKind::Let(name, binders, ty, Box::new(val), Box::new(body)),
        })
    }

    fn if_expr(&mut self) -> PResult<Expr> {
        let pos = self.pos();
        // `else if` chains: the inner `if` lines up with the outer one.
        let after_else =
            self.i > 0 && matches!(&self.toks[self.i - 1].tok, Tok::Ident(s) if s == "else");
        self.expect_kw("if")?;
        let col = match self.frame().exc_col {
            Some(c) if after_else => c,
            _ => pos.col,
        };
        // Inside brackets layout does not matter: the brackets delimit the
        // `if`, and `then`/`else` may start a line anywhere.
        let bracketed = self.frame().min_col == 0 && self.frame().exc_col.is_none();
        let with_exc = if bracketed {
            self.frame()
        } else {
            Frame {
                min_col: self.frame().min_col.max(col + 1),
                exc_col: Some(col),
                start: None,
            }
        };
        if matches!(self.peek(), Tok::Ident(_)) && matches!(self.peek_at(1), Tok::Sym(":")) {
            let h = self.ident()?;
            self.next();
            let c = self.with_frame(with_exc, |p| p.term())?;
            self.with_frame(with_exc, |p| p.expect_kw("then"))?;
            let t = self.with_frame(with_exc, |p| p.term())?;
            self.with_frame(with_exc, |p| p.expect_kw("else"))?;
            let e = self.term()?;
            return Ok(Expr {
                pos,
                kind: ExprKind::IfH(h, Box::new(c), Box::new(t), Box::new(e)),
            });
        }
        let c = self.with_frame(with_exc, |p| p.term())?;
        self.with_frame(with_exc, |p| p.expect_kw("then"))?;
        let t = self.with_frame(with_exc, |p| p.term())?;
        self.with_frame(with_exc, |p| p.expect_kw("else"))?;
        let else_frame = if bracketed {
            self.frame()
        } else {
            Frame {
                exc_col: Some(col),
                ..self.frame()
            }
        };
        let e = self.with_frame(else_frame, |p| p.term())?;
        Ok(Expr {
            pos,
            kind: ExprKind::If(Box::new(c), Box::new(t), Box::new(e)),
        })
    }

    fn match_expr(&mut self) -> PResult<Expr> {
        let pos = self.pos();
        self.expect_kw("match")?;
        let mut discrs = Vec::new();
        loop {
            discrs.push(self.term()?);
            if !self.eat_sym(",") {
                break;
            }
        }
        self.expect_kw("with")?;
        let arms = self.arms()?;
        Ok(Expr {
            pos,
            kind: ExprKind::Match(discrs, None, arms),
        })
    }

    /// `| p, q => e` arms.
    fn arms(&mut self) -> PResult<Vec<Arm>> {
        let mut arms = Vec::new();
        while self.is_sym("|") {
            let pos = self.pos();
            self.next();
            let pats = self.no_layout_until_arrow()?;
            if !self.is_fatarrow() {
                return self.err(format!("expected `=>`, found {}", self.describe()));
            }
            self.next();
            let rhs = self.indented(pos.col + 1, |p| p.term())?;
            arms.push(Arm { pats, rhs, pos });
        }
        if arms.is_empty() {
            return self.err("expected `|`");
        }
        Ok(arms)
    }

    fn no_layout_until_arrow(&mut self) -> PResult<Vec<Pattern>> {
        let mut pats = Vec::new();
        loop {
            pats.push(self.pattern()?);
            if !self.eat_sym(",") {
                break;
            }
        }
        Ok(pats)
    }

    // ---- patterns -------------------------------------------------------------

    pub fn pattern(&mut self) -> PResult<Pattern> {
        let pos = self.pos();
        let p = match self.peek().clone() {
            Tok::Ident(s) if !self.kw(&s) && s != "_" => {
                self.next();
                if self.is_sym("@") && !self.toks[self.i].space_before {
                    self.next();
                    let inner = self.pattern_atom()?;
                    return Ok(Pattern::As(s, Box::new(inner), pos));
                }
                let mut args = Vec::new();
                while self.starts_pattern_atom() {
                    args.push(self.pattern_atom()?);
                }
                if args.is_empty() {
                    Pattern::Var(s, pos)
                } else {
                    Pattern::Ctor(s, args, pos)
                }
            }
            Tok::Sym(".") => {
                // `.ctor args`
                self.next();
                let s = self.ident()?;
                let mut args = Vec::new();
                while self.starts_pattern_atom() {
                    args.push(self.pattern_atom()?);
                }
                Pattern::Ctor(format!(".{s}"), args, pos)
            }
            _ => self.pattern_atom()?,
        };
        if self.is_sym("+") {
            self.next();
            let Tok::Num(n) = self.next() else {
                return self.err("expected a number after `+` in a pattern");
            };
            return Ok(Pattern::Add(Box::new(p), n, pos));
        }
        if self.is_sym("::") {
            self.next();
            let rest = self.pattern()?;
            return Ok(Pattern::Ctor("List.cons".into(), vec![p, rest], pos));
        }
        Ok(p)
    }

    fn starts_pattern_atom(&self) -> bool {
        match self.peek() {
            Tok::Ident(s) => !self.kw(s),
            Tok::Num(_) | Tok::Sci(..) | Tok::Str(_) | Tok::Char(_) => true,
            Tok::Sym("(") | Tok::Sym("⟨") | Tok::Sym("[") => true,
            Tok::Sym(".") => {
                matches!(self.peek_at(1), Tok::Sym("(")) || matches!(self.peek_at(1), Tok::Ident(_))
            }
            _ => false,
        }
    }

    fn pattern_atom(&mut self) -> PResult<Pattern> {
        let pos = self.pos();
        match self.next() {
            Tok::Ident(s) if s == "_" => Ok(Pattern::Wild(pos)),
            Tok::Ident(s) if !KEYWORDS.contains(&s.as_str()) => Ok(Pattern::Var(s, pos)),
            Tok::Num(n) => Ok(Pattern::Num(n, pos)),
            Tok::Sci(..) => Err(ParseError {
                pos,
                msg: "a decimal literal cannot be a pattern: compare with `==`".into(),
            }),
            Tok::Str(s) => Ok(Pattern::Str(s, pos)),
            Tok::Char(c) => Ok(Pattern::Char(c, pos)),
            Tok::Sym(".") => {
                if self.eat_sym("(") {
                    let e = self.no_layout(|p| p.term())?;
                    self.expect_sym(")")?;
                    Ok(Pattern::Inaccessible(Box::new(e)))
                } else {
                    let s = self.ident()?;
                    Ok(Pattern::Ctor(format!(".{s}"), vec![], pos))
                }
            }
            Tok::Sym("(") => {
                let ps = self.no_layout(|p| {
                    let mut ps = Vec::new();
                    if p.is_sym(")") {
                        return Ok(ps);
                    }
                    loop {
                        ps.push(p.pattern()?);
                        if !p.eat_sym(",") {
                            break;
                        }
                    }
                    Ok(ps)
                })?;
                self.expect_sym(")")?;
                Ok(match ps.len() {
                    0 => Pattern::Ctor("Unit.unit".into(), vec![], pos),
                    1 => ps.into_iter().next().unwrap(),
                    _ => tuple_pattern(ps, pos),
                })
            }
            Tok::Sym("⟨") => {
                let ps = self.no_layout(|p| {
                    let mut ps = Vec::new();
                    if p.is_sym("⟩") {
                        return Ok(ps);
                    }
                    loop {
                        ps.push(p.pattern()?);
                        if !p.eat_sym(",") {
                            break;
                        }
                    }
                    Ok(ps)
                })?;
                self.expect_sym("⟩")?;
                Ok(Pattern::Anon(ps, pos))
            }
            Tok::Sym("[") => {
                let ps = self.no_layout(|p| {
                    let mut ps = Vec::new();
                    if p.is_sym("]") {
                        return Ok(ps);
                    }
                    loop {
                        ps.push(p.pattern()?);
                        if !p.eat_sym(",") {
                            break;
                        }
                    }
                    Ok(ps)
                })?;
                self.expect_sym("]")?;
                let mut r = Pattern::Ctor("List.nil".into(), vec![], pos);
                for p in ps.into_iter().rev() {
                    r = Pattern::Ctor("List.cons".into(), vec![p, r], pos);
                }
                Ok(r)
            }
            t => Err(ParseError {
                pos,
                msg: format!("expected a pattern, found {}", describe(&t)),
            }),
        }
    }

    // ---- applications and atoms ---------------------------------------------

    fn starts_arg(&self) -> bool {
        match self.peek() {
            // `x := e` starts the next field of a structure instance written
            // one field per line, not an argument (#13).
            Tok::Ident(_) if self.field_line_start() => false,
            Tok::Ident(s) => {
                !self.kw(s)
                    || matches!(s.as_str(), "Type" | "Prop" | "Sort" | "fun")
                    || (s == "do" && !self.no_trailing_do)
            }
            Tok::Num(_) | Tok::Sci(..) | Tok::Str(_) | Tok::Char(_) => true,
            Tok::Sym("(")
            | Tok::Sym("⟨")
            | Tok::Sym("[")
            | Tok::Sym("@")
            | Tok::Sym("·")
            | Tok::Sym("λ") => true,
            Tok::Sym("#") => matches!(self.peek_at(1), Tok::Sym("[")),
            Tok::Sym("{") => !self.at_binder_group(),
            Tok::Sym(".") => self.raw().space_before && matches!(self.peek_at(1), Tok::Ident(_)),
            Tok::Sym("?") => true,
            _ => false,
        }
    }

    fn app(&mut self) -> PResult<Expr> {
        let pos = self.pos();

        if let Tok::Ident(name) = self.peek() {
            let ms = crate::notation::lookup_macros(name, "term");
            if !ms.is_empty() {
                if self.expansions >= 64 {
                    return self.err(format!("macro `{}` expands without end", ms[0].name));
                }
                self.next();
                self.expand_macros(ms, pos)?;
                self.expansions += 1;
                let r = self.app();
                self.expansions -= 1;
                return r;
            }
        }
        let f = self.postfix()?;
        let mut args = Vec::new();
        while self.starts_arg() {
            // Named argument `(x := e)`
            if self.is_sym("(")
                && matches!(self.peek_at(1), Tok::Ident(_))
                && matches!(self.peek_at(2), Tok::Sym(":="))
            {
                self.next();
                let Tok::Ident(n) = self.next() else {
                    unreachable!()
                };
                self.next();
                let e = self.no_layout(|p| p.term())?;
                self.expect_sym(")")?;
                args.push(Arg::Named(n, e));
                continue;
            }
            if self.is_kw("fun") || self.is_sym("λ") || self.is_kw("do") {
                // A trailing lambda or do block is the last argument.
                let e = self.leading()?.unwrap();
                args.push(Arg::Pos(e));
                break;
            }
            args.push(Arg::Pos(self.postfix()?));
        }
        if args.is_empty() {
            Ok(f)
        } else {
            Ok(Expr {
                pos,
                kind: ExprKind::App(Box::new(f), args),
            })
        }
    }

    fn postfix(&mut self) -> PResult<Expr> {
        let mut e = self.atom()?;
        loop {
            // `e.f` and `e.1` with no space before the dot.
            if self.is_sym(".") && !self.raw().space_before {
                let pos = self.pos();
                self.next();
                let field = match self.next() {
                    Tok::Ident(s) => s,
                    Tok::Num(n) => n,
                    t => {
                        return Err(ParseError {
                            pos,
                            msg: format!("expected a field name, found {}", describe(&t)),
                        })
                    }
                };
                // A dotted name `a.b` after the dot is several projections.
                for part in field.split('.') {
                    e = Expr {
                        pos,
                        kind: ExprKind::Proj(Box::new(e), part.to_string()),
                    };
                }
                continue;
            }
            // `postfix:max`: binds like a projection (`f x²` is `f (x²)`).
            if let Tok::Sym(s) = self.peek() {
                if let Some(op) = crate::notation::lookup_postfix(s).filter(|o| o.prec >= 1024) {
                    let pos = self.pos();
                    self.next();
                    let f = Expr {
                        pos,
                        kind: ExprKind::Ident(op.func.clone(), None),
                    };
                    e = Expr {
                        pos,
                        kind: ExprKind::App(Box::new(f), vec![Arg::Pos(e)]),
                    };
                    continue;
                }
            }
            break;
        }
        Ok(e)
    }

    fn atom(&mut self) -> PResult<Expr> {
        // A `syntax` rule of category `term`: its expansion is parsed.
        if let Some(w) = tok_text(&self.raw().tok) {
            let pos = self.pos();
            if crate::notation::starts_term_syntax(&w) && self.expand_syntax(pos)? {
                self.expansions += 1;
                let r = self.atom();
                self.expansions -= 1;
                return r;
            }
        }
        let pos = self.pos();
        let t = self.peek().clone();
        let kind = match t {
            Tok::Num(n) => {
                self.next();
                ExprKind::Num(n)
            }
            Tok::Sym("#") if matches!(self.peek_at(1), Tok::Sym("[")) => {
                // `#[a, b]` is `List.toArray [a, b]`, as in Lean.
                self.next();
                let list = self.atom()?;
                ExprKind::App(
                    Box::new(Expr {
                        pos,
                        kind: ExprKind::Ident("List.toArray".into(), None),
                    }),
                    vec![Arg::Pos(list)],
                )
            }
            Tok::Sci(m, neg, e) => {
                // `OfScientific.ofScientific m neg e`, as in Lean.
                self.next();
                let mk = |kind| Expr { pos, kind };
                let b = if neg { "Bool.true" } else { "Bool.false" };
                ExprKind::App(
                    Box::new(mk(ExprKind::Ident(
                        "OfScientific.ofScientific".into(),
                        None,
                    ))),
                    vec![
                        Arg::Pos(mk(ExprKind::Num(m))),
                        Arg::Pos(mk(ExprKind::Ident(b.into(), None))),
                        Arg::Pos(mk(ExprKind::Num(e))),
                    ],
                )
            }
            Tok::Str(s) => {
                self.next();
                ExprKind::Str(s)
            }
            Tok::Char(c) => {
                self.next();
                ExprKind::Char(c)
            }
            Tok::Ident(s) if s == "_" => {
                self.next();
                ExprKind::Hole
            }
            Tok::Ident(s) if s == "Type" => {
                self.next();
                let l = if self.starts_level_arg() {
                    Some(self.level_atom()?)
                } else if self.is_sym("(") {
                    // `Type (u + 1)`; `Type` is no function, so a bracket that
                    // is not a level is left for the caller.
                    let save = self.i;
                    match self.level_atom() {
                        Ok(l) => Some(l),
                        Err(_) => {
                            self.i = save;
                            None
                        }
                    }
                } else {
                    None
                };
                ExprKind::Type(l)
            }
            Tok::Ident(s) if s == "Prop" => {
                self.next();
                ExprKind::Prop
            }
            Tok::Ident(s) if s == "Sort" => {
                self.next();
                ExprKind::Sort(self.level_atom()?)
            }
            Tok::Ident(s) if s == "fun" || s == "do" || s == "match" || s == "if" || s == "let" => {
                return Ok(self.leading()?.unwrap());
            }
            Tok::Ident(s) if s == "s!" => {
                self.next();
                let Tok::Str(lit) = self.next() else {
                    return self.err("expected a string after `s!`");
                };
                return self.interp(&lit, pos);
            }
            Tok::Ident(s) if !self.kw(&s) => {
                self.next();
                let ls = self.explicit_levels()?;
                ExprKind::Ident(s, ls)
            }
            Tok::Sym("@") => {
                self.next();
                let n = self.ident()?;
                let ls = self.explicit_levels()?;
                ExprKind::Explicit(n, ls)
            }
            Tok::Sym("?") => {
                self.next();
                ExprKind::NamedHole(self.ident()?)
            }
            Tok::Sym("·") => {
                self.next();
                ExprKind::Cdot
            }
            Tok::Sym(".") => {
                self.next();
                // A keyword may follow: `q |>.where c` (leedb #5).
                match self.peek().clone() {
                    Tok::Ident(n) => {
                        self.next();
                        ExprKind::DotIdent(n)
                    }
                    _ => ExprKind::DotIdent(self.ident()?),
                }
            }
            Tok::Sym("λ") => return Ok(self.leading()?.unwrap()),
            Tok::Sym("(") => {
                self.next();
                let e = self.no_layout(|p| {
                    if p.is_sym(")") {
                        return Ok(Expr {
                            pos,
                            kind: ExprKind::Ident("Unit.unit".into(), None),
                        });
                    }
                    // `(← e)`, and `(← a, ← b)`: each part of a tuple may be
                    // an action to run first.
                    let part = |p: &mut Self| -> PResult<(Expr, bool)> {
                        if p.is_larrow() {
                            let lpos = p.pos();
                            p.next();
                            let e = p.term()?;
                            return Ok((
                                Expr {
                                    pos: lpos,
                                    kind: ExprKind::Lift(Box::new(e)),
                                },
                                true,
                            ));
                        }
                        Ok((p.term()?, false))
                    };
                    let (first, lifted) = part(p)?;
                    if lifted && !p.is_sym(",") {
                        return Ok(Expr { pos, ..first });
                    }
                    if p.eat_sym(":") {
                        let ty = p.term()?;
                        return Ok(Expr {
                            pos,
                            kind: ExprKind::Ascribe(Box::new(first), Box::new(ty)),
                        });
                    }
                    if p.is_sym(",") {
                        let mut items = vec![first];
                        while p.eat_sym(",") {
                            items.push(part(p)?.0);
                        }
                        return Ok(Expr {
                            pos,
                            kind: ExprKind::Tuple(items),
                        });
                    }
                    Ok(first)
                })?;
                self.expect_sym(")")?;
                return Ok(cdot_to_lambda(e));
            }
            Tok::Sym("⟨") => {
                self.next();
                let items = self.no_layout(|p| p.comma_list("⟩"))?;
                self.expect_sym("⟩")?;
                ExprKind::Anon(items)
            }
            Tok::Sym("[") => {
                self.next();
                let items = self.no_layout(|p| p.comma_list("]"))?;
                self.expect_sym("]")?;
                ExprKind::List(items)
            }
            Tok::Sym("{")
                if matches!(self.peek_at(1), Tok::Ident(_))
                    && matches!(self.peek_at(2), Tok::Sym("//") | Tok::Sym(":")) =>
            {
                // `{x // p}`, `{x : T // p}`: `Subtype (fun x => p)`.
                self.next();
                return self.no_layout(|p| {
                    let Tok::Ident(name) = p.peek().clone() else {
                        unreachable!()
                    };
                    let bpos = p.pos();
                    p.next();
                    let ty = if p.eat_sym(":") {
                        Some(p.term()?)
                    } else {
                        None
                    };
                    p.expect_sym("//")?;
                    let body = p.term()?;
                    p.expect_sym("}")?;
                    let lam = Expr {
                        pos,
                        kind: ExprKind::Lam(
                            vec![Binder {
                                name,
                                ty,
                                kind: BinderKind::Explicit,
                                mult: Mult::Many,
                                pos: bpos,
                            }],
                            Box::new(body),
                        ),
                    };
                    Ok(Expr {
                        pos,
                        kind: ExprKind::App(
                            Box::new(Expr {
                                pos,
                                kind: ExprKind::Ident("Subtype".into(), None),
                            }),
                            vec![Arg::Pos(lam)],
                        ),
                    })
                });
            }
            Tok::Sym("{") => {
                self.next();
                // The closing `}` may sit at any column (#13).
                let r = self.no_layout(|p| {
                    let r = p.struct_inst(pos)?;
                    p.expect_sym("}")?;
                    Ok(r)
                })?;
                return Ok(r);
            }
            _ => return self.err(format!("expected a term, found {}", self.describe())),
        };
        Ok(Expr { pos, kind })
    }

    fn starts_level_arg(&self) -> bool {
        match self.peek() {
            Tok::Num(_) => true,
            // `_`, a declared universe, or a short lowercase name (`u`,
            // `v₁`, `u'`): universes are named so by convention, and a type
            // argument after `Type` would be an error anyway.
            Tok::Ident(s) => {
                s == "_"
                    || self.universes.contains(s)
                    || (s.chars().count() <= 3
                        && s.chars().next().is_some_and(|c| c.is_lowercase())
                        && s.chars().all(|c| {
                            c.is_lowercase()
                                || c.is_ascii_digit()
                                || ('₀'..='₉').contains(&c)
                                || c == '\''
                        })
                        && !KEYWORDS.contains(&s.as_str()))
            }
            _ => false,
        }
    }

    fn comma_list(&mut self, close: &str) -> PResult<Vec<Expr>> {
        let mut items = Vec::new();
        if self.is_sym(close) {
            return Ok(items);
        }
        loop {
            items.push(self.term()?);
            if !self.eat_sym(",") {
                break;
            }
        }
        Ok(items)
    }

    /// `{ x := a, y := b }`, `{ s with x := a }`, `{ x := a : T }`
    fn struct_inst(&mut self, pos: Pos) -> PResult<Expr> {
        let mut base = None;
        if !(matches!(self.peek(), Tok::Ident(_)) && matches!(self.peek_at(1), Tok::Sym(":=")))
            && !self.is_sym("}")
        {
            let b = self.term()?;
            self.expect_kw("with")?;
            base = Some(Box::new(b));
        }
        let mut fields = Vec::new();
        while let Tok::Ident(n) = self.peek().clone() {
            self.next();
            self.expect_sym(":=")?;
            let v = self.term()?;
            fields.push((n, v));
            // Fields one per line need no commas (#13).
            if !self.eat_sym(",") && !self.field_line_start() {
                break;
            }
        }
        let ty = if self.eat_sym(":") {
            Some(Box::new(self.term()?))
        } else {
            None
        };
        Ok(Expr {
            pos,
            kind: ExprKind::StructInst(base, fields, ty),
        })
    }

    /// `s!"…{e}…"`: `lit` is the text as written (escapes not yet undone).
    fn interp(&mut self, lit: &str, pos: Pos) -> PResult<Expr> {
        let mut parts = Vec::new();
        let mut cur = String::new();
        let cs: Vec<char> = lit.chars().collect();
        let mut i = 0;
        while i < cs.len() {
            let c = cs[i];
            if c == '\\' {
                if cs.get(i + 1) == Some(&'{') {
                    cur.push('{');
                    i += 2;
                    continue;
                }
                let (u, n) = crate::lexer::escape_at(&cs, i + 1).ok_or(ParseError {
                    pos,
                    msg: "unknown escape in the string".into(),
                })?;
                cur.push(u);
                i += 1 + n;
            } else if c == '{' {
                let mut inner = String::new();
                let mut depth = 1;
                i += 1;
                while i < cs.len() {
                    let d = cs[i];
                    i += 1;
                    if d == '"' {
                        // A string literal of the term: its braces do not count.
                        inner.push(d);
                        while i < cs.len() {
                            let e = cs[i];
                            i += 1;
                            inner.push(e);
                            if e == '\\' && i < cs.len() {
                                inner.push(cs[i]);
                                i += 1;
                            } else if e == '"' {
                                break;
                            }
                        }
                        continue;
                    }
                    if d == '{' {
                        depth += 1;
                    }
                    if d == '}' {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    inner.push(d);
                }
                if depth != 0 {
                    return Err(ParseError {
                        pos,
                        msg: "unterminated `{` in the string (write `\\{` for a brace)".into(),
                    });
                }
                if !cur.is_empty() {
                    parts.push(InterpPart::Str(std::mem::take(&mut cur)));
                }
                // `{← e}` is `{(← e)}`, as in Lean.
                let t = inner.trim_start();
                let inner = if t.starts_with('←') || t.starts_with("<-") {
                    format!("({inner})")
                } else {
                    inner
                };
                let mut p = Parser::new(&inner).map_err(|e| ParseError { pos, msg: e.msg })?;
                let e = p.term().map_err(|e| ParseError {
                    pos,
                    msg: format!("in interpolation: {}", e.msg),
                })?;
                parts.push(InterpPart::Expr(e));
            } else {
                cur.push(c);
                i += 1;
            }
        }
        if !cur.is_empty() {
            parts.push(InterpPart::Str(cur));
        }
        Ok(Expr {
            pos,
            kind: ExprKind::Interp(parts),
        })
    }

    // ---- tactics ------------------------------------------------------

    /// Tactics on one line separated by `;`, or one per line at one column.
    fn tactic_seq(&mut self) -> PResult<Vec<Tactic>> {
        let first = self.raw().pos;
        if !self.visible_at(0) {
            return self.err("expected a tactic");
        }
        let col = first.col;
        let mut out = Vec::new();
        loop {
            let f = Frame {
                min_col: col + 1,
                exc_col: Some(col),
                start: Some(self.i),
            };
            let start_line = self.raw().pos.line;
            let t = self.with_frame(f, |p| p.tactic_then())?;
            out.push(t);
            if self.with_frame(f, |p| Ok(p.eat_sym(";")))? {
                continue;
            }
            let t = self.raw();
            if t.tok != Tok::Eof
                && t.pos.col == col
                && t.pos.line > start_line
                && t.pos.col >= self.frame().min_col
                && !matches!(t.tok, Tok::Sym("|"))
            {
                continue;
            }
            break;
        }
        Ok(out)
    }

    fn tactic_then(&mut self) -> PResult<Tactic> {
        let mut t = self.tactic()?;
        while self.is_sym("<;>") {
            let pos = self.pos();
            self.next();
            let u = self.tactic()?;
            t = Tactic {
                kind: TacticKind::Then(Box::new(t), Box::new(u)),
                pos,
            };
        }
        Ok(t)
    }

    fn tac_names(&mut self) -> Vec<String> {
        let mut names = Vec::new();
        loop {
            match self.peek().clone() {
                Tok::Sym("_") => {
                    self.next();
                    names.push("_".into());
                }
                Tok::Ident(s) if !KEYWORDS.contains(&s.as_str()) && s != "at" => {
                    self.next();
                    names.push(s);
                }
                _ => break,
            }
        }
        names
    }

    fn tac_at(&mut self) -> PResult<Option<String>> {
        let mut locs = self.tac_ats()?;
        if locs.len() > 1 {
            return self.err("this tactic takes one location");
        }
        Ok(locs.pop().unwrap_or(None))
    }

    /// `at h₁ h₂ ⊢`: the locations, `None` for the goal; no `at` is the goal.
    fn tac_ats(&mut self) -> PResult<Vec<Option<String>>> {
        if !self.eat_kw("at") {
            return Ok(vec![None]);
        }
        if self.eat_sym("*") {
            return Ok(vec![Some("*".into())]);
        }
        let mut locs = Vec::new();
        loop {
            if self.eat_sym("⊢") {
                locs.push(None);
            } else if let Tok::Ident(n) = self.peek().clone() {
                if KEYWORDS.contains(&n.as_str()) {
                    break;
                }
                self.next();
                locs.push(Some(n));
            } else {
                break;
            }
        }
        if locs.is_empty() {
            return self.err("expected a hypothesis or `⊢` after `at`");
        }
        Ok(locs)
    }

    /// One tactic per location: in order; with `lenient`, each may fail
    /// (as `simp at h ⊢` does where it makes no progress).
    fn at_each(
        &self,
        locs: Vec<Option<String>>,
        lenient: bool,
        pos: Pos,
        mut mk: impl FnMut(Option<String>) -> TacticKind,
    ) -> TacticKind {
        if locs.len() == 1 && locs[0].as_deref() == Some("*") {
            return TacticKind::AtAll(
                Box::new(Tactic {
                    kind: mk(Some("*".into())),
                    pos,
                }),
                Box::new(Tactic {
                    kind: mk(None),
                    pos,
                }),
            );
        }
        if locs.len() == 1 {
            return mk(locs.into_iter().next().unwrap());
        }
        let ts = locs
            .into_iter()
            .map(|l| {
                let t = Tactic { kind: mk(l), pos };
                if lenient {
                    Tactic {
                        kind: TacticKind::Try(vec![t]),
                        pos,
                    }
                } else {
                    t
                }
            })
            .collect();
        TacticKind::Paren(ts)
    }

    fn rw_rules(&mut self) -> PResult<Vec<RwRule>> {
        self.expect_sym("[")?;
        let mut rules = Vec::new();
        if self.eat_sym("]") {
            return Ok(rules);
        }
        loop {
            let rev = if self.is_larrow() {
                self.next();
                true
            } else {
                false
            };
            let e = self.term()?;
            rules.push(RwRule { rev, e });
            if self.eat_sym(",") {
                continue;
            }
            self.expect_sym("]")?;
            return Ok(rules);
        }
    }

    fn tac_alts(&mut self) -> PResult<Vec<TacAlt>> {
        let mut alts = Vec::new();
        while self.is_sym("|") {
            let pos = self.pos();
            self.next();
            self.eat_sym(".");
            // `| @step x y z h₁ h₂ ih₁ ih₂`: the names cover the implicit
            // fields too (kept as an `@` before the constructor's name).
            let at = self.eat_sym("@");
            let ctor = self.ident()?;
            let ctor = if at { format!("@{ctor}") } else { ctor };
            let names = self.tac_names();
            if !self.is_fatarrow() {
                return self.err(format!("expected `=>`, found {}", self.describe()));
            }
            self.next();
            let tacs = self.tactic_seq()?;
            alts.push(TacAlt {
                ctor,
                names,
                tacs,
                pos,
            });
        }
        Ok(alts)
    }

    fn rpat(&mut self) -> PResult<RPat> {
        let mut alts = vec![self.rpat_atom()?];
        while self.eat_sym("|") {
            alts.push(self.rpat_atom()?);
        }
        Ok(if alts.len() == 1 {
            alts.pop().unwrap()
        } else {
            RPat::Alts(alts)
        })
    }

    fn rpat_atom(&mut self) -> PResult<RPat> {
        // `-` drops the component (as `_`; Lean clears it).
        if self.eat_sym("_") || self.eat_sym("-") {
            return Ok(RPat::Name("_".into()));
        }
        if self.eat_sym("⟨") {
            let mut items = Vec::new();
            if !self.is_sym("⟩") {
                loop {
                    items.push(self.rpat()?);
                    if !self.eat_sym(",") {
                        break;
                    }
                }
            }
            self.expect_sym("⟩")?;
            return Ok(RPat::Tuple(items));
        }
        if self.eat_sym("(") {
            let p = self.rpat()?;
            self.expect_sym(")")?;
            return Ok(p);
        }
        Ok(RPat::Name(self.ident()?))
    }

    fn tactic(&mut self) -> PResult<Tactic> {
        let pos = self.pos();
        let k = |kind| Ok(Tactic { kind, pos });
        if self.eat_sym("·") || self.eat_sym(".") {
            let tacs = self.tactic_seq()?;
            return k(TacticKind::Focus(tacs));
        }
        if self.eat_sym("(") {
            let tacs = self.tactic_seq()?;
            self.expect_sym(")")?;
            return k(TacticKind::Paren(tacs));
        }
        let name = match self.peek().clone() {
            Tok::Ident(s) => s,
            _ => return self.err(format!("expected a tactic, found {}", self.describe())),
        };
        self.next();
        match name.as_str() {
            "intro" => {
                // `intro x ⟨a, b⟩`: a pattern is a fresh name taken apart
                // with `obtain`.
                let mut seq = Vec::new();
                let mut names = self.tac_names();
                let mut n = 0;
                while self.is_sym("⟨") {
                    let p = self.rpat_atom()?;
                    let tmp = format!("x✝{n}");
                    n += 1;
                    names.push(tmp.clone());
                    seq.push(Tactic {
                        kind: TacticKind::Intro(std::mem::take(&mut names)),
                        pos,
                    });
                    seq.push(Tactic {
                        kind: TacticKind::Obtain(
                            p,
                            Expr {
                                pos,
                                kind: ExprKind::Ident(tmp, None),
                            },
                        ),
                        pos,
                    });
                    names = self.tac_names();
                }
                if seq.is_empty() {
                    k(TacticKind::Intro(names))
                } else {
                    if !names.is_empty() {
                        seq.push(Tactic {
                            kind: TacticKind::Intro(names),
                            pos,
                        });
                    }
                    k(TacticKind::Paren(seq))
                }
            }
            // `rintro x ⟨a, b⟩ (h | h)`: `intro` and `rcases` for each pattern.
            "rintro" => {
                let mut seq = Vec::new();
                let mut n = 0;
                while self.is_sym("⟨")
                    || self.is_sym("(")
                    || self.is_sym("_")
                    || matches!(self.peek(), Tok::Ident(_))
                {
                    if let Tok::Ident(_) = self.peek() {
                        let names = self.tac_names();
                        if names.is_empty() {
                            break;
                        }
                        seq.push(Tactic {
                            kind: TacticKind::Intro(names),
                            pos,
                        });
                        continue;
                    }
                    let p = self.rpat_atom()?;
                    if let RPat::Name(x) = &p {
                        seq.push(Tactic {
                            kind: TacticKind::Intro(vec![x.clone()]),
                            pos,
                        });
                        continue;
                    }
                    let tmp = format!("x✝r{n}");
                    n += 1;
                    seq.push(Tactic {
                        kind: TacticKind::Intro(vec![tmp.clone()]),
                        pos,
                    });
                    seq.push(Tactic {
                        kind: TacticKind::Obtain(
                            p,
                            Expr {
                                pos,
                                kind: ExprKind::Ident(tmp, None),
                            },
                        ),
                        pos,
                    });
                }
                if seq.is_empty() {
                    return self.err("`rintro` needs a pattern");
                }
                k(TacticKind::Paren(seq))
            }
            "intros" => k(TacticKind::Intros),
            "exact" => k(TacticKind::Exact(self.term()?)),
            "run_tac" => k(TacticKind::RunTac(self.term()?)),
            "apply" => k(TacticKind::Apply(self.term()?)),
            // `funext x y`: `apply funext; intro x`, for each name.
            "funext" => {
                let mut names = self.tac_names();
                if names.is_empty() {
                    names.push("x✝funext".into());
                }
                let mut seq = Vec::new();
                for x in names {
                    seq.push(Tactic {
                        kind: TacticKind::Apply(Expr {
                            pos,
                            kind: ExprKind::Ident("funext".into(), None),
                        }),
                        pos,
                    });
                    seq.push(Tactic {
                        kind: TacticKind::Intro(vec![x]),
                        pos,
                    });
                }
                k(TacticKind::Paren(seq))
            }
            "refine" => k(TacticKind::Refine(self.term()?)),
            // `let x : T := v`: `refine let x : T := v; ?_`, so that `x`
            // keeps its value in the goal's context.
            "let" => {
                self.no_let_rec()?;
                let name = self.ident()?;
                let binders = self.binder_groups(true)?;
                let ty = if self.eat_sym(":") {
                    Some(Box::new(self.term()?))
                } else {
                    None
                };
                self.expect_sym(":=")?;
                let val = self.term()?;
                let hole = Expr {
                    pos,
                    kind: ExprKind::NamedHole("_".into()),
                };
                k(TacticKind::Refine(Expr {
                    pos,
                    kind: ExprKind::Let(name, binders, ty, Box::new(val), Box::new(hole)),
                }))
            }
            "rfl" => k(TacticKind::Rfl),
            "trace_state" => k(TacticKind::TraceState),
            "assumption" => k(TacticKind::Assumption),
            "cc" => k(TacticKind::Cc),
            "constructor" => k(TacticKind::Constructor),
            "trivial" => k(TacticKind::Trivial),
            "contradiction" => k(TacticKind::Contradiction),
            "exfalso" => k(TacticKind::Exfalso),
            "left" => k(TacticKind::Left),
            "right" => k(TacticKind::Right),
            "decide" => k(TacticKind::Decide),
            "omega" => k(TacticKind::Omega),
            "linarith" | "nlinarith" => {
                let nl = name == "nlinarith";
                let mut extra = Vec::new();
                if self.eat_sym("[") {
                    if !self.is_sym("]") {
                        loop {
                            extra.push(self.term()?);
                            if !self.eat_sym(",") {
                                break;
                            }
                        }
                    }
                    self.expect_sym("]")?;
                }
                if nl {
                    k(TacticKind::Nlinarith(extra))
                } else {
                    k(TacticKind::Linarith(extra))
                }
            }
            "ring" => k(TacticKind::Ring),
            "positivity" => k(TacticKind::Positivity),
            "field_simp" => {
                let mut extra = Vec::new();
                if self.eat_sym("[") {
                    if !self.is_sym("]") {
                        loop {
                            extra.push(self.term()?);
                            if !self.eat_sym(",") {
                                break;
                            }
                        }
                    }
                    self.expect_sym("]")?;
                }
                k(TacticKind::FieldSimp(extra))
            }
            // `grind [f, …]`: unfold the names everywhere, then close the
            // goal with the deciders, splitting `if`s (three deep) and
            // `∧`/`↔` goals first when needed. A fixed search, not Lean's
            // e-matching engine.
            "grind" => {
                let mut names = Vec::new();
                if self.eat_sym("[") {
                    if !self.is_sym("]") {
                        loop {
                            names.push(self.ident()?);
                            if !self.eat_sym(",") {
                                break;
                            }
                        }
                    }
                    self.expect_sym("]")?;
                }
                k(grind_tactic(self, names, pos))
            }
            // `simp_all`: `simp` at every hypothesis and the goal, then the
            // hypotheses close it (congruence closure, contradiction,
            // linear arithmetic).
            "simp_all" => {
                let rules = if self.is_sym("[") {
                    self.rw_rules()?
                } else {
                    vec![]
                };
                let t = |kind| Tactic { kind, pos };
                let simp = self.at_each(vec![Some("*".into())], true, pos, |at| TacticKind::Simp {
                    only: false,
                    rules: rules.clone(),
                    at,
                });
                k(TacticKind::Paren(vec![
                    t(TacticKind::Try(vec![t(simp)])),
                    t(TacticKind::First(vec![
                        vec![t(TacticKind::Rfl)],
                        vec![t(TacticKind::Assumption)],
                        vec![t(TacticKind::Contradiction)],
                        vec![t(TacticKind::Cc)],
                        vec![t(TacticKind::Omega)],
                        vec![t(TacticKind::Decide)],
                    ])),
                ]))
            }
            // `ac_rfl`: equal up to associativity and commutativity; `ring`
            // and `omega` decide that for the number types.
            "ac_rfl" => {
                let t = |kind| Tactic { kind, pos };
                k(TacticKind::First(vec![
                    vec![t(TacticKind::Rfl)],
                    vec![t(TacticKind::Ring)],
                    vec![t(TacticKind::Omega)],
                ]))
            }
            // `norm_num [rules]`: closes numeric goals by evaluation or the
            // arithmetic deciders, else simplifies with the rules.
            "norm_num" => {
                let rules = if self.is_sym("[") {
                    self.rw_rules()?
                } else {
                    vec![]
                };
                let t = |kind| Tactic { kind, pos };
                // Cheap deciders first: `decide` on a goal with variables
                // can spend the whole step budget.
                let mut alts = vec![
                    vec![t(TacticKind::Omega)],
                    vec![t(TacticKind::Linarith(vec![]))],
                    vec![t(TacticKind::Positivity)],
                    vec![t(TacticKind::Ring)],
                    vec![t(TacticKind::Decide)],
                    vec![t(TacticKind::Rfl)],
                ];
                alts.push(vec![t(TacticKind::Simp {
                    only: false,
                    rules,
                    at: None,
                })]);
                k(TacticKind::First(alts))
            }
            "skip" => k(TacticKind::Skip),
            "sat_decide" => k(TacticKind::SatDecide),
            "bool_decide" => k(TacticKind::BoolDecide),
            "bv_decide" => k(TacticKind::BvDecide),
            "smt" => k(TacticKind::Smt),
            "fail" => {
                let msg = match self.peek().clone() {
                    Tok::Str(m) if self.visible_at(0) => {
                        self.next();
                        m
                    }
                    _ => "`fail`".to_string(),
                };
                k(TacticKind::Fail(msg))
            }
            "split" => k(TacticKind::Split),
            "generalize" => {
                let name = match (self.peek().clone(), self.peek_at(1).clone()) {
                    (Tok::Ident(n), Tok::Sym(":")) => {
                        self.next();
                        self.next();
                        Some(n)
                    }
                    _ => None,
                };
                let e = Box::new(self.expr(51)?);
                self.expect_sym("=")?;
                let x = self.ident()?;
                let at: Vec<String> = self.tac_ats()?.into_iter().flatten().collect();
                k(TacticKind::Generalize(name, *e, x, at))
            }
            "by_cases" => {
                // `by_cases h : p` or `by_cases p`
                let name = match (self.peek().clone(), self.peek_at(1).clone()) {
                    (Tok::Ident(n), Tok::Sym(":")) => {
                        self.next();
                        self.next();
                        Some(n)
                    }
                    _ => None,
                };
                k(TacticKind::ByCases(name, self.term()?))
            }
            "exists" => {
                let mut es = vec![self.term()?];
                while self.eat_sym(",") {
                    es.push(self.term()?);
                }
                k(TacticKind::Exists(es))
            }
            // `match x, h with | p, h' => tactics`: the term `match` with
            // `by` blocks for arms (each arm sees its own `h'`).
            "match" => {
                let mut discrs = Vec::new();
                loop {
                    discrs.push(self.term()?);
                    if !self.eat_sym(",") {
                        break;
                    }
                }
                self.expect_kw("with")?;
                let mut arms = Vec::new();
                while self.is_sym("|") {
                    let apos = self.pos();
                    self.next();
                    let pats = self.no_layout_until_arrow()?;
                    if !self.is_fatarrow() {
                        return self.err(format!("expected `=>`, found {}", self.describe()));
                    }
                    self.next();
                    let tacs = self.indented(apos.col + 1, |p| p.tactic_seq())?;
                    arms.push(Arm {
                        pats,
                        rhs: Expr {
                            pos: apos,
                            kind: ExprKind::By(tacs),
                        },
                        pos: apos,
                    });
                }
                if arms.is_empty() {
                    return self.err("expected `|`");
                }
                k(TacticKind::Exact(Expr {
                    pos,
                    kind: ExprKind::Match(discrs, None, arms),
                }))
            }
            "cases" => {
                // `cases h : e with …`: `generalize h : e = x✝`, then the
                // cases of `x✝`; each case keeps `h : e = c …`.
                let named = match (self.peek().clone(), self.peek_at(1).clone()) {
                    (Tok::Ident(n), Tok::Sym(":")) if !KEYWORDS.contains(&n.as_str()) => {
                        self.next();
                        self.next();
                        Some(n)
                    }
                    _ => None,
                };
                let e = self.term()?;
                let alts = if self.eat_kw("with") {
                    self.tac_alts()?
                } else {
                    vec![]
                };
                match named {
                    None => k(TacticKind::Cases(e, alts)),
                    Some(h) => {
                        let x = "x✝cases".to_string();
                        let var = Expr {
                            pos,
                            kind: ExprKind::Ident(x.clone(), None),
                        };
                        k(TacticKind::Paren(vec![
                            Tactic {
                                kind: TacticKind::Generalize(Some(h), e, x, vec![]),
                                pos,
                            },
                            Tactic {
                                kind: TacticKind::Cases(var, alts),
                                pos,
                            },
                        ]))
                    }
                }
            }
            "induction" => {
                let x = self.ident()?;
                // `generalizing a b`: `revert a b`, the induction, and
                // `intro a b` first in each case, so that the hypotheses
                // of induction hold for every `a`, `b`.
                let mut gen = Vec::new();
                if matches!(self.peek(), Tok::Ident(s) if s == "generalizing") {
                    self.next();
                    while let Tok::Ident(n) = self.peek().clone() {
                        if KEYWORDS.contains(&n.as_str()) {
                            break;
                        }
                        self.next();
                        gen.push(n);
                    }
                    if gen.is_empty() {
                        return self.err("expected names after `generalizing`");
                    }
                }
                let mut alts = if self.eat_kw("with") {
                    self.tac_alts()?
                } else {
                    vec![]
                };
                if gen.is_empty() {
                    k(TacticKind::Induction(x, alts))
                } else {
                    let t = |kind| Tactic { kind, pos };
                    for a in alts.iter_mut() {
                        a.tacs.insert(0, t(TacticKind::Intro(gen.clone())));
                    }
                    let mut seq = vec![
                        t(TacticKind::Revert(gen.clone())),
                        t(TacticKind::Induction(x, alts.clone())),
                    ];
                    if alts.is_empty() {
                        seq.push(t(TacticKind::AllGoals(vec![t(TacticKind::Intro(gen))])));
                    }
                    k(TacticKind::Paren(seq))
                }
            }
            "rcases" => {
                let e = self.term()?;
                self.expect_kw("with")?;
                let p = self.rpat()?;
                k(TacticKind::Obtain(p, e))
            }
            "obtain" => {
                let p = self.rpat()?;
                // `obtain ⟨x, h⟩ : T := e` is `obtain ⟨x, h⟩ := (e : T)`.
                let ty = if self.is_sym(":") {
                    self.expect_sym(":")?;
                    Some(self.term()?)
                } else {
                    None
                };
                self.expect_sym(":=")?;
                let e = self.term()?;
                let e = match ty {
                    Some(t) => Expr {
                        pos: e.pos,
                        kind: ExprKind::Ascribe(Box::new(e), Box::new(t)),
                    },
                    None => e,
                };
                k(TacticKind::Obtain(p, e))
            }
            // `rwa [h] at h'`: `rw`, then `assumption`.
            "rwa" => {
                let rules = self.rw_rules()?;
                let at = self.tac_at()?;
                k(TacticKind::Paren(vec![
                    Tactic {
                        kind: TacticKind::Rw(rules, at),
                        pos,
                    },
                    Tactic {
                        kind: TacticKind::Assumption,
                        pos,
                    },
                ]))
            }
            "rw" | "rewrite" => {
                let rules = self.rw_rules()?;
                let locs = self.tac_ats()?;
                k(self.at_each(locs, false, pos, |at| TacticKind::Rw(rules.clone(), at)))
            }
            "simp" => {
                let only = self.eat_kw("only");
                let rules = if self.is_sym("[") {
                    self.rw_rules()?
                } else {
                    vec![]
                };
                let locs = self.tac_ats()?;
                k(self.at_each(locs, true, pos, |at| TacticKind::Simp {
                    only,
                    rules: rules.clone(),
                    at,
                }))
            }
            "unfold" => {
                let names = self.tac_names();
                if names.is_empty() {
                    return self.err("`unfold` needs a name");
                }
                // `unfold f at h₁ h₂ ⊢`: each location in turn (#37).
                let locs = self.tac_ats()?;
                k(self.at_each(locs, true, pos, |at| TacticKind::Unfold(names.clone(), at)))
            }
            "have" | "haveI" => {
                // `have ⟨a, b⟩ := e` is `obtain ⟨a, b⟩ := e`.
                if self.is_sym("⟨") {
                    let p = self.rpat()?;
                    self.expect_sym(":=")?;
                    let e = self.term()?;
                    return k(TacticKind::Obtain(p, e));
                }
                let n = match self.peek().clone() {
                    Tok::Ident(s) if !KEYWORDS.contains(&s.as_str()) => {
                        self.next();
                        Some(s)
                    }
                    _ => None,
                };
                let ty = if self.eat_sym(":") {
                    Some(self.term()?)
                } else {
                    None
                };
                self.expect_sym(":=")?;
                let v = self.term()?;
                k(TacticKind::Have(n, ty, v))
            }
            "show" => k(TacticKind::Show(self.term()?)),
            "subst" => k(TacticKind::Subst(self.ident()?)),
            "specialize" => k(TacticKind::Specialize(self.term()?)),
            "revert" => k(TacticKind::Revert(self.tac_names())),
            "clear" => k(TacticKind::Clear(self.tac_names())),
            "first" => {
                let mut alts = Vec::new();
                while self.eat_sym("|") {
                    alts.push(self.tactic_seq()?);
                }
                if alts.is_empty() {
                    return self.err("`first` needs `| tac` alternatives");
                }
                k(TacticKind::First(alts))
            }
            "try" => k(TacticKind::Try(self.tactic_seq()?)),
            "repeat" => k(TacticKind::Repeat(self.tactic_seq()?)),
            "all_goals" => k(TacticKind::AllGoals(self.tactic_seq()?)),
            "conv" => {
                // `conv in p => …` is `conv => pattern p; …`.
                let pat = if self.is_kw("in") {
                    self.next();
                    Some(self.term()?)
                } else {
                    None
                };
                if !self.is_fatarrow() {
                    return self.err("expected `=>` after `conv`");
                }
                self.next();
                let mut seq = self.tactic_seq()?;
                if let Some(p) = pat {
                    seq.insert(
                        0,
                        Tactic {
                            kind: TacticKind::ConvPattern(p),
                            pos,
                        },
                    );
                }
                k(TacticKind::Conv(seq))
            }
            "ext" => {
                let mut names = self.tac_names();
                if names.is_empty() {
                    names.push("x✝ext".into());
                }
                k(TacticKind::ConvExt(names))
            }
            "pattern" => k(TacticKind::ConvPattern(self.term()?)),
            "lhs" => k(TacticKind::ConvPath(ConvStep::Lhs)),
            "rhs" => k(TacticKind::ConvPath(ConvStep::Rhs)),
            "arg" => match self.peek().clone() {
                Tok::Num(n) => {
                    self.next();
                    let i: usize = n.to_string().parse().unwrap_or(0);
                    if i == 0 {
                        return self.err("`arg` counts from 1");
                    }
                    k(TacticKind::ConvPath(ConvStep::Arg(i)))
                }
                _ => self.err("expected a number after `arg`"),
            },
            // `enter [1, 2]` is `arg 1; arg 2`.
            "enter" => {
                self.expect_sym("[")?;
                let mut steps = Vec::new();
                loop {
                    match self.peek().clone() {
                        Tok::Num(n) => {
                            self.next();
                            let i: usize = n.to_string().parse().unwrap_or(0);
                            if i == 0 {
                                return self.err("`enter` counts from 1");
                            }
                            steps.push(Tactic {
                                kind: TacticKind::ConvPath(ConvStep::Arg(i)),
                                pos,
                            });
                        }
                        _ => return self.err("expected a number in `enter [...]`"),
                    }
                    if !self.eat_sym(",") {
                        break;
                    }
                }
                self.expect_sym("]")?;
                k(TacticKind::Paren(steps))
            }
            "next" => {
                let names = self.tac_names();
                if !self.is_fatarrow() {
                    return self.err("expected `=>` after `next`");
                }
                self.next();
                k(TacticKind::Next(names, self.tactic_seq()?))
            }
            "calc" => {
                let mut steps = Vec::new();
                loop {
                    let rel = self.term()?;
                    self.expect_sym(":=")?;
                    // The proof ends where a later line starts the next `_` step.
                    let line = self.raw().pos.line;
                    let mut j = self.i;
                    while j + 1 < self.toks.len() && self.toks[j].pos.line == line {
                        j += 1;
                    }
                    let next_col = match &self.toks[j].tok {
                        Tok::Sym("_") => Some(self.toks[j].pos.col),
                        Tok::Ident(s) if s == "_" => Some(self.toks[j].pos.col),
                        _ => None,
                    };
                    let prf = match next_col {
                        Some(c) => {
                            let f = Frame {
                                min_col: c + 1,
                                exc_col: None,
                                start: Some(self.i),
                            };
                            self.with_frame(f, |p| p.term())?
                        }
                        None => self.term()?,
                    };
                    steps.push((rel, prf));
                    let more = matches!(self.peek(), Tok::Ident(s) if s == "_") || self.is_sym("_");
                    if !more {
                        break;
                    }
                }
                k(TacticKind::Calc(steps))
            }
            _ => match Some(crate::notation::lookup_macros(&name, "tactic"))
                .filter(|v| !v.is_empty())
            {
                Some(ms) => {
                    self.expand_macros(ms, pos)?;
                    self.expansions += 1;
                    let r = self.tactic();
                    self.expansions -= 1;
                    r
                }
                None => Err(ParseError {
                    pos,
                    msg: format!("unknown tactic `{name}`"),
                }),
            },
        }
    }

    /// The next token at bracket depth 0 that reads `w`, on or after the
    /// current one.
    fn find_word(&self, w: &str) -> Option<usize> {
        let mut depth = 0i32;
        for (k, t) in self.toks.iter().enumerate().skip(self.i) {
            let t = &t.tok;
            match t {
                Tok::Eof => return None,
                Tok::Sym("(") | Tok::Sym("[") | Tok::Sym("{") | Tok::Sym("⟨") | Tok::Sym("`(") => {
                    depth += 1
                }
                Tok::Sym(")") | Tok::Sym("]") | Tok::Sym("}") | Tok::Sym("⟩") => {
                    if depth == 0 {
                        return None;
                    }
                    depth -= 1
                }
                _ if depth == 0 && tok_text(t).as_deref() == Some(w) => return Some(k),
                _ => {}
            }
        }
        None
    }

    /// Terms separated by commas, maybe none (a `xs:term,*` argument).
    fn term_list(&mut self) -> PResult<()> {
        if matches!(
            self.peek(),
            Tok::Eof | Tok::Sym(")") | Tok::Sym("]") | Tok::Sym("}") | Tok::Sym("⟩")
        ) {
            return Ok(());
        }
        loop {
            self.term()?;
            if !self.is_sym(",") {
                return Ok(());
            }
            self.next();
        }
    }

    // ---- syntax categories ----------------------------------------------------

    /// A `syntax` rule of category `term` at the current token: parses it,
    /// picks the first `macro_rules` alternative that matches and puts its
    /// expansion in place. `false` (nothing read) when no rule parses.
    fn expand_syntax(&mut self, pos: Pos) -> PResult<bool> {
        if self.expansions >= 64 {
            return self.err("a `syntax` rule expands without end");
        }
        let start = self.i;
        let node = match self.syn_parse_cat("term", false, 0) {
            Ok(n) => n,
            Err(_) => {
                self.i = start;
                return Ok(false);
            }
        };
        let end = self.i;
        let mut binds = Vec::new();
        let Some(m) = crate::notation::syn_macros().into_iter().find(|m| {
            binds.clear();
            crate::notation::syn_match(&m.pattern, &node, &mut binds)
        }) else {
            self.i = start;
            return self.err("no `macro_rules` alternative matches this syntax");
        };
        // The expansion, in parentheses, on the line of the use.
        let mut flat: Vec<Token> = vec![Token {
            tok: Tok::Sym("("),
            pos,
            space_before: true,
            quoted: false,
        }];
        let mut j = 0;
        while j < m.body.len() {
            let t = &m.body[j];
            if let (Tok::Sym("$"), Some(Tok::Ident(x))) =
                (&t.tok, m.body.get(j + 1).map(|t| &t.tok))
            {
                if let Some((_, ts)) = binds.iter().find(|(y, _)| y == x) {
                    flat.extend(ts.iter().cloned());
                    j += 2;
                    // `$x:cat` in the body: the annotation is dropped.
                    if matches!(m.body.get(j).map(|t| &t.tok), Some(Tok::Sym(":")))
                        && matches!(m.body.get(j + 1).map(|t| &t.tok), Some(Tok::Ident(c)) if crate::notation::is_cat(c))
                    {
                        j += 2;
                    }
                    continue;
                }
            }
            flat.push(t.clone());
            j += 1;
        }
        flat.push(Token {
            tok: Tok::Sym(")"),
            pos,
            space_before: true,
            quoted: false,
        });
        let mut col = pos.col;
        let out: Vec<Token> = flat
            .into_iter()
            .map(|t| {
                let len = tok_text(&t.tok).map_or(1, |w| w.chars().count() as u32);
                let p = Pos {
                    line: pos.line,
                    col,
                };
                col += len + 1;
                Token {
                    pos: p,
                    space_before: true,
                    quoted: false,
                    ..t
                }
            })
            .collect();
        self.toks.splice(start..end, out);
        self.i = start;
        Ok(true)
    }

    /// Syntax of category `cat`: a rule that does not start with `cat`,
    /// then rules that do (left recursion), as long as one applies. In a
    /// pattern (`pat`), `$x` stands for an argument.
    fn syn_parse_cat(
        &mut self,
        cat: &str,
        pat: bool,
        min: u32,
    ) -> PResult<crate::notation::SynNode> {
        use crate::notation::{SynItem, SynNode};
        let rules = crate::notation::syn_rules();
        let start = self.i;
        let mut order: Vec<usize> = (0..rules.len()).filter(|&r| rules[r].cat == cat).collect();
        order.sort_by_key(|&r| std::cmp::Reverse(rules[r].items.len()));
        let left_rec =
            |r: usize| matches!(rules[r].items.first(), Some(SynItem::Cat(c, _)) if c == cat);
        let mut node = None;
        let mut best: Option<ParseError> = None;
        // `$x` in a pattern: any syntax of the category.
        if pat && self.is_sym("$") && matches!(self.peek_at(1), Tok::Ident(_)) {
            self.next();
            let x = self.ident_any()?;
            let mut ann = None;
            if self.is_sym(":") && matches!(self.peek_at(1), Tok::Ident(_)) {
                self.next();
                ann = Some(self.ident_any()?);
            }
            node = Some(SynNode {
                rule: usize::MAX,
                kids: vec![crate::notation::SynKid::Var(x, ann)],
                toks: vec![],
            });
        }
        let mut node_prec = 1024;
        for &r in order
            .iter()
            .filter(|&&r| !left_rec(r) && node.is_none() && rules[r].prec >= min)
        {
            self.i = start;
            match self.syn_items(&rules[r].items[..], pat) {
                Ok(kids) => {
                    node = Some(SynNode {
                        rule: r,
                        kids,
                        toks: self.toks[start..self.i].to_vec(),
                    });
                    node_prec = rules[r].prec;
                    break;
                }
                Err(e) => {
                    if best
                        .as_ref()
                        .is_none_or(|b| (e.pos.line, e.pos.col) > (b.pos.line, b.pos.col))
                    {
                        best = Some(e);
                    }
                }
            }
        }
        let Some(mut node) = node else {
            self.i = start;
            return Err(best.unwrap_or_else(|| ParseError {
                pos: self.pos(),
                msg: format!("expected syntax of category `{cat}`"),
            }));
        };
        loop {
            let save = self.i;
            let mut grown = false;
            for &r in order.iter().filter(|&&r| {
                left_rec(r)
                    && rules[r].prec >= min
                    && matches!(rules[r].items.first(), Some(SynItem::Cat(_, q)) if *q <= node_prec)
            }) {
                self.i = save;
                if let Ok(kids) = self.syn_items(&rules[r].items[1..], pat) {
                    let mut all = vec![crate::notation::SynKid::Node(node.clone())];
                    all.extend(kids);
                    node = SynNode {
                        rule: r,
                        kids: all,
                        toks: self.toks[start..self.i].to_vec(),
                    };
                    node_prec = rules[r].prec;
                    grown = true;
                    break;
                }
            }
            if !grown {
                self.i = save;
                return Ok(node);
            }
        }
    }

    fn syn_items(
        &mut self,
        items: &[crate::notation::SynItem],
        pat: bool,
    ) -> PResult<Vec<crate::notation::SynKid>> {
        use crate::notation::{SynItem, SynKid};
        let mut kids = Vec::new();
        for (n, it) in items.iter().enumerate() {
            match it {
                SynItem::Lit(ws) => {
                    for w in ws {
                        if tok_text(&self.raw().tok).as_deref() != Some(w.as_str()) {
                            return self.err(format!("expected `{w}`, found {}", self.describe()));
                        }
                        self.next();
                    }
                }
                SynItem::Cat(c, q) => {
                    let builtin = matches!(c.as_str(), "num" | "ident" | "str" | "term");
                    if pat
                        && builtin
                        && self.is_sym("$")
                        && matches!(self.peek_at(1), Tok::Ident(_))
                    {
                        self.next();
                        let x = self.ident_any()?;
                        if self.is_sym(":") && matches!(self.peek_at(1), Tok::Ident(_)) {
                            self.next();
                            self.next();
                        }
                        kids.push(SynKid::Var(x, None));
                        continue;
                    }
                    let s = self.i;
                    match c.as_str() {
                        "num" | "ident" | "str" => {
                            let ok = matches!(
                                (c.as_str(), &self.raw().tok),
                                ("num", Tok::Num(_))
                                    | ("ident", Tok::Ident(_))
                                    | ("str", Tok::Str(_))
                            );
                            if !ok {
                                return self
                                    .err(format!("expected a `{c}`, found {}", self.describe()));
                            }
                            self.next();
                            kids.push(SynKid::Leaf(self.toks[s..self.i].to_vec()));
                        }
                        "term" => {
                            // Up to the next keyword of the rule, hidden while parsing.
                            let stop = match items.get(n + 1) {
                                Some(SynItem::Lit(ws)) => self.find_word(&ws[0]),
                                Some(SynItem::Cat(..)) | None => None,
                            };
                            let r = if let Some(k) = stop {
                                let saved = std::mem::replace(&mut self.toks[k].tok, Tok::Eof);
                                let r = self.term().map(|_| ());
                                self.toks[k].tok = saved;
                                r
                            } else {
                                self.postfix().map(|_| ())
                            };
                            r?;
                            kids.push(SynKid::Leaf(self.toks[s..self.i].to_vec()));
                        }
                        _ => kids.push(SynKid::Node(self.syn_parse_cat(c, pat, *q)?)),
                    }
                }
            }
        }
        Ok(kids)
    }

    /// The first of the alternatives `ms` (the longest first) whose
    /// arguments parse; if none does, the error that got furthest.
    fn expand_macros(&mut self, ms: Vec<crate::notation::Macro>, pos: Pos) -> PResult<()> {
        let start = self.i;
        let mut best: Option<ParseError> = None;
        for m in ms {
            match self.expand_macro(m, pos) {
                Ok(()) => return Ok(()),
                Err(e) => {
                    self.i = start;
                    let later = |a: &ParseError, b: &ParseError| {
                        (a.pos.line, a.pos.col) > (b.pos.line, b.pos.col)
                    };
                    if best.as_ref().is_none_or(|b| later(&e, b)) {
                        best = Some(e);
                    }
                }
            }
        }
        Err(best.expect("an alternative"))
    }

    /// The macro `m`, whose name was just read at `pos`: reads its
    /// arguments and puts `( body )` with them substituted in place of the
    /// call, to be parsed next. A term macro's arguments are single
    /// arguments (`dbl x + 1` is `(dbl x) + 1`).
    fn expand_macro(&mut self, m: crate::notation::Macro, pos: Pos) -> PResult<()> {
        if self.expansions >= 64 {
            return self.err(format!("macro `{}` expands without end", m.name));
        }
        let call = self.i - 1;
        let mut args: Vec<Vec<Token>> = Vec::new();
        for (n, (lit, kind)) in m.params.iter().enumerate() {
            if kind == "lit" {
                if tok_text(&self.raw().tok).as_deref() != Some(lit.as_str()) {
                    return self.err(format!(
                        "expected `{lit}` (macro `{}`), found {}",
                        m.name,
                        self.describe()
                    ));
                }
                self.next();
                args.push(Vec::new());
                continue;
            }
            // Before a keyword of the macro: everything up to it, at
            // bracket depth 0 (the keyword is hidden while parsing).
            let stop = match m.params.get(n + 1) {
                Some((l, k)) if k == "lit" => self.find_word(l),
                _ => None,
            };
            let start = self.i;
            if let Some(k) = stop {
                let saved = std::mem::replace(&mut self.toks[k].tok, Tok::Eof);
                let r = match kind.as_str() {
                    "tactic" => self.tactic().map(|_| ()),
                    "tacticSeq" => self.tactic_seq().map(|_| ()),
                    "term,*" => self.term_list(),
                    _ => self.term().map(|_| ()),
                };
                self.toks[k].tok = saved;
                r?;
                if self.i != k {
                    return self.err(format!(
                        "expected `{}` (macro `{}`)",
                        m.params[n + 1].0,
                        m.name
                    ));
                }
                args.push(self.toks[start..self.i].to_vec());
                continue;
            }
            match kind.as_str() {
                "term,*" => {
                    self.term_list()?;
                }
                "term" if m.precs.get(n).copied().flatten().is_some() => {
                    self.expr(m.precs[n].unwrap())?;
                }
                "term" if m.cat == "term" => {
                    self.postfix()?;
                }
                "term" => {
                    self.term()?;
                }
                "tactic" => {
                    self.tactic()?;
                }
                "tacticSeq" => {
                    self.tactic_seq()?;
                }
                "ident" => {
                    self.ident_any()?;
                }
                _ => match self.next() {
                    Tok::Num(_) => {}
                    t => return self.err(format!("expected a number, found {}", describe(&t))),
                },
            }
            args.push(self.toks[start..self.i].to_vec());
        }
        let end = self.i;
        // The body keeps its layout, moved to the call.
        let first = m.body.first().map(|t| t.pos).unwrap_or(pos);
        let moved = |p: Pos| Pos {
            line: pos.line + (p.line - first.line),
            col: (p.col + pos.col + 1).saturating_sub(first.col).max(1),
        };
        let tok = |tok: Tok, pos: Pos| Token {
            tok,
            pos,
            space_before: true,
            quoted: false,
        };
        let mut out = vec![tok(Tok::Sym("("), pos)];
        // Columns taken by arguments on the current body line push the
        // body's later tokens on that line to the right.
        let mut shift = 0u32;
        let mut shift_line = 0u32;
        let mut j = 0;
        while j < m.body.len() {
            let t = &m.body[j];
            if t.pos.line != shift_line {
                shift = 0;
                shift_line = t.pos.line;
            }
            let at = |p: Pos, shift: u32| {
                let q = moved(p);
                Pos {
                    line: q.line,
                    col: q.col + shift,
                }
            };
            // `"$h"` with `h` an `ident` parameter: the name as a string
            // (for `run_tac` programs, which take hypotheses by name).
            if let Tok::Str(lit) = &t.tok {
                if let Some(x) = lit.strip_prefix('$') {
                    if let Some(k) = m.params.iter().position(|(p, kd)| p == x && kd == "ident") {
                        if let [Token {
                            tok: Tok::Ident(name),
                            ..
                        }] = &args[k][..]
                        {
                            out.push(tok(Tok::Str(name.clone()), at(t.pos, shift)));
                            j += 1;
                            continue;
                        }
                    }
                }
            }
            if let (Tok::Sym("$"), Some(Tok::Ident(x))) =
                (&t.tok, m.body.get(j + 1).map(|t| &t.tok))
            {
                if let Some(k) = m.params.iter().position(|(p, kd)| p == x && kd != "lit") {
                    let wrap = ["term", "tactic", "tacticSeq"].contains(&m.params[k].1.as_str());
                    let here = at(t.pos, shift);
                    let mut col = here.col;
                    if wrap {
                        out.push(tok(Tok::Sym("("), here));
                        col += 1;
                    }
                    // The argument keeps its own layout, moved here.
                    let a0 = args[k].first().map(|a| a.pos).unwrap_or(here);
                    let mut end = Pos {
                        line: here.line,
                        col,
                    };
                    for a in &args[k] {
                        let p = Pos {
                            line: here.line + (a.pos.line - a0.line),
                            col: (a.pos.col + col).saturating_sub(a0.col).max(1),
                        };
                        let len = tok_text(&a.tok).map_or(1, |w| w.chars().count() as u32);
                        end = Pos {
                            line: p.line,
                            col: p.col + len + 1,
                        };
                        out.push(Token {
                            pos: p,
                            ..a.clone()
                        });
                    }
                    if wrap {
                        out.push(tok(Tok::Sym(")"), end));
                        end.col += 2;
                    }
                    // `$x` took 1 + len(x) columns in the body.
                    let used = 1 + x.chars().count() as u32;
                    if end.line == here.line {
                        shift += end.col.saturating_sub(here.col + used);
                    }
                    j += 2;
                    continue;
                }
            }
            out.push(Token {
                pos: at(t.pos, shift),
                ..t.clone()
            });
            j += 1;
        }
        let last = out.last().map(|t| t.pos).unwrap_or(pos);
        out.push(tok(
            Tok::Sym(")"),
            Pos {
                line: last.line,
                col: last.col + 1,
            },
        ));
        self.toks.splice(call..end, out);
        self.i = call;
        Ok(())
    }

    // ---- do blocks ------------------------------------------------------------

    /// Statements at one column, or a single line of `;`-separated statements.
    fn do_block(&mut self) -> PResult<Vec<DoStmt>> {
        let first = self.raw().pos;
        if !self.visible_at(0) {
            return self.err("expected a statement after `do`");
        }
        let col = first.col;
        let mut stmts = Vec::new();
        loop {
            let f = Frame {
                min_col: col + 1,
                exc_col: Some(col),
                start: Some(self.i),
            };
            let start_line = self.raw().pos.line;
            let s = self.with_frame(f, |p| p.do_stmt())?;
            stmts.push(s);
            // Next statement: `;`, or a token at exactly `col` on a new line.
            if self.with_frame(f, |p| Ok(p.eat_sym(";")))? {
                continue;
            }
            let t = self.raw();
            if t.tok != Tok::Eof
                && t.pos.col == col
                && t.pos.line > start_line
                && t.pos.col >= self.frame().min_col
            {
                continue;
            }
            break;
        }
        // `let pat ← e | alt`: the statements after it are its first arm.
        for k in (0..stmts.len()).rev() {
            if let DoStmt::Match { arms, .. } = &stmts[k] {
                if arms.first().is_some_and(|a| a.1.is_empty()) {
                    let mut rest = stmts.split_off(k + 1);
                    if rest.is_empty() {
                        rest.push(DoStmt::Expr(Expr {
                            pos: first,
                            kind: ExprKind::App(
                                Box::new(Expr {
                                    pos: first,
                                    kind: ExprKind::Ident("pure".into(), None),
                                }),
                                vec![Arg::Pos(Expr {
                                    pos: first,
                                    kind: ExprKind::Ident("Unit.unit".into(), None),
                                })],
                            ),
                        }));
                    }
                    if let DoStmt::Match { arms, .. } = &mut stmts[k] {
                        arms[0].1 = rest;
                    }
                }
            }
        }
        Ok(stmts)
    }

    /// `let pat ← e | alt` or `let pat := e | alt` (leeos #10): a `match`
    /// whose first arm, left empty here, `do_block` fills with the rest of
    /// the block; `alt` runs when `e`'s result does not match. `None` (and
    /// nothing consumed) when the statement is not of this form.
    fn try_let_else(&mut self, pos: Pos) -> PResult<Option<DoStmt>> {
        let (i0, frames0, pending0) = (self.i, self.frames.len(), self.pending.len());
        let (ntd0, eic0) = (self.no_trailing_do, self.else_if_col);
        let attempt = (|| -> PResult<Option<DoStmt>> {
            let pat = self.pattern()?;
            let lift = if self.is_larrow() {
                true
            } else if self.is_sym(":=") {
                false
            } else {
                return Ok(None);
            };
            self.next();
            let val = self.term()?;
            if !self.eat_sym("|") {
                return Ok(None);
            }
            let alt = self.do_stmt()?;
            let discr = if lift {
                Expr {
                    pos: val.pos,
                    kind: ExprKind::Lift(Box::new(val)),
                }
            } else {
                val
            };
            Ok(Some(DoStmt::Match {
                discrs: vec![discr],
                arms: vec![
                    (vec![pat], Vec::new(), pos),
                    (vec![Pattern::Wild(pos)], vec![alt], pos),
                ],
                pos,
            }))
        })();
        match attempt {
            Ok(Some(st)) => Ok(Some(st)),
            _ => {
                self.i = i0;
                self.frames.truncate(frames0);
                self.pending.truncate(pending0);
                self.no_trailing_do = ntd0;
                self.else_if_col = eic0;
                Ok(None)
            }
        }
    }

    fn do_stmt(&mut self) -> PResult<DoStmt> {
        let pos = self.pos();
        if self.is_kw("let") {
            self.next();
            self.no_let_rec()?;
            let mutable = self.eat_kw("mut");
            if !mutable {
                if let Some(st) = self.try_let_else(pos)? {
                    return Ok(st);
                }
            }
            if self.is_sym("⟨") || self.is_sym("(") {
                let pat = self.pattern_atom()?;
                if self.is_larrow() {
                    self.next();
                    let val = self.term()?;
                    return Ok(DoStmt::Bind {
                        pat,
                        ty: None,
                        val,
                        pos,
                    });
                }
                self.expect_sym(":=")?;
                let val = self.term()?;
                // `let ⟨a, b⟩ := e` as a pure bind
                return Ok(DoStmt::Bind {
                    pat,
                    ty: None,
                    val: Expr {
                        pos,
                        kind: ExprKind::App(
                            Box::new(Expr {
                                pos,
                                kind: ExprKind::Ident("pure".into(), None),
                            }),
                            vec![Arg::Pos(val)],
                        ),
                    },
                    pos,
                });
            }
            let name = self.ident()?;
            // `let f (x : T) : R := v`: a local function, `fun (x : T) => (v : R)`.
            let binders = if mutable {
                Vec::new()
            } else {
                self.binder_groups(true)?
            };
            if !binders.is_empty() {
                let ty = if self.eat_sym(":") {
                    Some(self.term()?)
                } else {
                    None
                };
                self.expect_sym(":=")?;
                let mut val = self.term()?;
                if let Some(t) = ty {
                    val = Expr {
                        pos,
                        kind: ExprKind::Ascribe(Box::new(val), Box::new(t)),
                    };
                }
                return Ok(DoStmt::Let {
                    name,
                    ty: None,
                    val: Expr {
                        pos,
                        kind: ExprKind::Lam(binders, Box::new(val)),
                    },
                    mutable,
                    pos,
                });
            }
            let ty = if self.eat_sym(":") {
                Some(self.term()?)
            } else {
                None
            };
            if self.is_larrow() {
                self.next();
                let val = self.term()?;
                if mutable {
                    // `let mut x ← e`: bind, then a mutable let
                    return Ok(DoStmt::Bind {
                        pat: Pattern::Var(name, pos),
                        ty,
                        val,
                        pos,
                    });
                }
                return Ok(DoStmt::Bind {
                    pat: Pattern::Var(name, pos),
                    ty,
                    val,
                    pos,
                });
            }
            self.expect_sym(":=")?;
            let val = self.term()?;
            return Ok(DoStmt::Let {
                name,
                ty,
                val,
                mutable,
                pos,
            });
        }
        // `while c do body` and `repeat body`: a `for` over `Loop.mk`, which
        // runs until `break` (leeos #5). Only at the start of a statement,
        // and not when the word is assigned or bound (`while := …`).
        let loop_word = |p: &Self, w: &str| {
            p.is_kw(w)
                && !matches!(
                    p.peek_at(1),
                    Tok::Sym(":=") | Tok::Sym("←") | Tok::Sym("<-")
                )
        };
        if loop_word(self, "while") || loop_word(self, "repeat") {
            let is_while = self.is_kw("while");
            self.next();
            let cond = if is_while {
                let saved = std::mem::replace(&mut self.no_trailing_do, true);
                let c = self.term();
                self.no_trailing_do = saved;
                let c = c?;
                self.expect_kw("do")?;
                Some(c)
            } else {
                None
            };
            let body = self.do_block()?;
            let body = match cond {
                Some(cond) => vec![DoStmt::If {
                    cond,
                    then: body,
                    els: Some(vec![DoStmt::Break(pos)]),
                    pos,
                }],
                None => body,
            };
            return Ok(DoStmt::For {
                pat: Pattern::Wild(pos),
                coll: Expr {
                    pos,
                    kind: ExprKind::Ident("Loop.mk".into(), None),
                },
                body,
                pos,
            });
        }
        if let Tok::Ident(n) = self.peek().clone() {
            if !KEYWORDS.contains(&n.as_str()) {
                if matches!(self.peek_at(1), Tok::Sym("←") | Tok::Sym("<-")) {
                    self.next();
                    self.next();
                    let val = self.term()?;
                    return Ok(DoStmt::Bind {
                        pat: Pattern::Var(n, pos),
                        ty: None,
                        val,
                        pos,
                    });
                }
                if matches!(self.peek_at(1), Tok::Sym(":=")) {
                    self.next();
                    self.next();
                    let val = self.term()?;
                    return Ok(DoStmt::Assign { name: n, val, pos });
                }
            }
        }
        if self.is_kw("break") {
            self.next();
            return Ok(DoStmt::Break(pos));
        }
        if self.is_kw("continue") {
            self.next();
            return Ok(DoStmt::Continue(pos));
        }
        if self.is_kw("return") {
            self.next();
            let e = if self.starts_arg()
                || self.at_binder_group()
                || self.is_sym("-")
                || self.is_sym("!")
                || self.is_sym("¬")
                || self.is_kw("if")
                || self.is_kw("match")
            {
                Some(self.term()?)
            } else {
                None
            };
            return Ok(DoStmt::Return(e, pos));
        }
        if self.is_kw("if") {
            // `else if` chains: the inner `if` lines up with the outer one.
            let col = self.else_if_col.take().unwrap_or(pos.col);
            self.next();
            let ex = Frame {
                min_col: self.frame().min_col.max(col + 1),
                exc_col: Some(col),
                start: None,
            };
            let cond = self.with_frame(ex, |p| p.term())?;
            self.with_frame(ex, |p| p.expect_kw("then"))?;
            let then = self.with_frame(ex, |p| p.do_branch())?;
            let els = if self.with_frame(ex, |p| Ok(p.is_kw("else")))? {
                let else_line = self.raw().pos.line;
                self.with_frame(ex, |p| {
                    p.next();
                    Ok(())
                })?;
                // `… else` ending a line, the rest at the `if`'s column: the
                // rest of the block is the `else` branch (leeos #6).
                let t = self.raw();
                if t.tok != Tok::Eof && t.pos.line > else_line && t.pos.col == col {
                    let f = Frame {
                        min_col: col,
                        exc_col: None,
                        start: None,
                    };
                    Some(self.with_frame(f, |p| p.do_block())?)
                } else if self.is_kw("if") {
                    self.else_if_col = Some(col);
                    Some(vec![self.do_stmt()?])
                } else {
                    Some(self.do_branch()?)
                }
            } else {
                None
            };
            return Ok(DoStmt::If {
                cond,
                then,
                els,
                pos,
            });
        }
        if self.is_kw("unless") {
            self.next();
            let saved = std::mem::replace(&mut self.no_trailing_do, true);
            let cond = self.term();
            self.no_trailing_do = saved;
            let cond = cond?;
            self.expect_kw("do")?;
            let body = self.do_block()?;
            let neg = Expr {
                pos,
                kind: ExprKind::UnOp("!", Box::new(cond)),
            };
            return Ok(DoStmt::If {
                cond: neg,
                then: body,
                els: None,
                pos,
            });
        }
        if self.is_kw("for") {
            self.next();
            let pat = self.pattern()?;
            self.expect_kw("in")?;
            // `for x in ← e do`: the result of running `e`, as `(← e)` (leeos #15).
            let lift = if self.is_larrow() {
                self.next();
                true
            } else {
                false
            };
            let saved = std::mem::replace(&mut self.no_trailing_do, true);
            let coll = self.term();
            self.no_trailing_do = saved;
            let mut coll = coll?;
            if lift {
                coll = Expr {
                    pos: coll.pos,
                    kind: ExprKind::Lift(Box::new(coll)),
                };
            }
            self.expect_kw("do")?;
            let body = self.do_block()?;
            return Ok(DoStmt::For {
                pat,
                coll,
                body,
                pos,
            });
        }
        if self.is_kw("match") {
            self.next();
            let mut discrs = Vec::new();
            loop {
                // `match ← e with`: the result of running `e`, as `(← e)`.
                if self.is_larrow() {
                    let lpos = self.pos();
                    self.next();
                    let e = self.term()?;
                    discrs.push(Expr {
                        pos: lpos,
                        kind: ExprKind::Lift(Box::new(e)),
                    });
                } else {
                    discrs.push(self.term()?);
                }
                if !self.eat_sym(",") {
                    break;
                }
            }
            self.expect_kw("with")?;
            let mut arms = Vec::new();
            while self.is_sym("|") {
                let apos = self.pos();
                self.next();
                let pats = self.no_layout_until_arrow()?;
                if !self.is_fatarrow() {
                    return self.err(format!("expected `=>`, found {}", self.describe()));
                }
                self.next();
                let body = self.indented(apos.col + 1, |p| p.do_branch())?;
                arms.push((pats, body, apos));
            }
            return Ok(DoStmt::Match { discrs, arms, pos });
        }
        Ok(DoStmt::Expr(self.term()?))
    }

    /// The branch of an `if` or arm in a `do` block: `do …`, statements on
    /// new lines, or one statement on the same line.
    fn do_branch(&mut self) -> PResult<Vec<DoStmt>> {
        if self.eat_kw("do") {
            return self.do_block();
        }
        let prev_line = self.toks[self.i.saturating_sub(1)].pos.line;
        if self.raw().pos.line > prev_line {
            let col = self.raw().pos.col;
            return self.indented(col, |p| p.do_block());
        }
        Ok(vec![self.do_stmt()?])
    }

    // ---- declarations -----------------------------------------------------------

    pub fn at_eof(&self) -> bool {
        self.raw().tok == Tok::Eof
    }

    pub fn decl(&mut self) -> PResult<Decl> {
        // Declarations start at column 1, and their bodies are indented.
        let pos = self.pos();
        let mut mods = Modifiers {
            private: false,
            protected: false,
            attrs: vec![],
            termination: None,
            decreasing: None,
            ..Default::default()
        };
        self.with_frame(
            Frame {
                min_col: 0,
                exc_col: None,
                start: None,
            },
            |p| {
                loop {
                    if p.is_sym("@") && matches!(p.peek_at(1), Tok::Sym("[")) {
                        p.next();
                        p.next();
                        while let Tok::Ident(a) = p.peek().clone() {
                            p.next();
                            let mut a = a;
                            // attribute arguments, e.g. `@[hls pipeline]`
                            while let Tok::Ident(x) | Tok::Str(x) = p.peek().clone() {
                                a.push(' ');
                                a.push_str(&x);
                                p.next();
                            }
                            mods.attrs.push(a);
                            if !p.eat_sym(",") {
                                break;
                            }
                        }
                        p.expect_sym("]")?;
                    } else if p.eat_kw("private") {
                        mods.private = true;
                    } else if p.eat_kw("protected") {
                        mods.protected = true;
                    } else if matches!(p.peek(), Tok::Ident(w) if w == "scoped")
                        && matches!(p.peek_at(1), Tok::Ident(w) if w == "instance")
                    {
                        // `scoped instance`: only while its namespace is open.
                        p.next();
                        mods.attrs.push("scoped".into());
                    } else if p.eat_kw("noncomputable") {
                        // Lee compiles only what `main` reaches: nothing to do.
                    } else {
                        break;
                    }
                }
                Ok(())
            },
        )?;
        self.with_frame(
            Frame {
                min_col: 2,
                exc_col: None,
                start: None,
            },
            |p| p.decl_body(pos, mods),
        )
    }

    fn decl_body(&mut self, pos: Pos, mods: Modifiers) -> PResult<Decl> {
        let kw = match self.raw().tok.clone() {
            Tok::Ident(s) => s,
            Tok::Sym("#") => {
                self.next();
                let cmd = self.ident_any()?;
                if cmd == "init_quot" {
                    let e = Expr {
                        pos,
                        kind: ExprKind::Hole,
                    };
                    return Ok(Decl::Command(cmd, e, pos));
                }
                let e = self.term()?;
                return Ok(Decl::Command(cmd, e, pos));
            }
            t => return self.err(format!("expected a declaration, found {}", describe(&t))),
        };
        self.next();
        match kw.as_str() {
            "declare_syntax_cat" => {
                let c = self.ident_any()?;
                crate::notation::declare_cat(&c);
                Ok(Decl::Macro(pos))
            }
            "syntax" => {
                use crate::notation::SynItem;
                // `syntax:65 …`, and `arith:66` for a category argument.
                let prec_num = |p: &mut Self| -> PResult<u32> {
                    match p.next() {
                        Tok::Num(k) => k.parse::<u32>().map_err(|_| ParseError {
                            pos: p.pos(),
                            msg: "a precedence must be a small number".into(),
                        }),
                        _ => unreachable!(),
                    }
                };
                let mut prec = 1024;
                if self.is_sym(":") && matches!(self.peek_at(1), Tok::Num(_)) {
                    self.next();
                    prec = prec_num(self)?;
                }
                let mut items = Vec::new();
                loop {
                    match self.raw().tok.clone() {
                        Tok::Str(w) => {
                            self.next();
                            let ws: Vec<String> = match lex(&w) {
                                Ok(ts) => ts.iter().filter_map(|t| tok_text(&t.tok)).collect(),
                                Err(_) => vec![],
                            };
                            if ws.is_empty() {
                                return self.err(format!("a `syntax` keyword cannot be \"{w}\""));
                            }
                            items.push(SynItem::Lit(ws));
                        }
                        Tok::Ident(c) if !self.is_sym(":") => {
                            if !crate::notation::is_cat(&c) {
                                return self.err(format!(
                                    "unknown syntax category `{c}` (declare it with `declare_syntax_cat {c}`)"
                                ));
                            }
                            self.next();
                            let mut q = 0;
                            if self.is_sym(":") && matches!(self.peek_at(1), Tok::Num(_)) {
                                self.next();
                                q = prec_num(self)?;
                            }
                            items.push(SynItem::Cat(c, q));
                        }
                        _ => break,
                    }
                }
                self.expect_sym(":")?;
                let cat = self.ident_any()?;
                if cat != "term" && !crate::notation::is_cat(&cat) {
                    return self.err(format!("unknown syntax category `{cat}`"));
                }
                if items.is_empty() {
                    return self.err("a `syntax` rule needs at least one part");
                }
                if cat == "term" && !matches!(items.first(), Some(SynItem::Lit(_))) {
                    return self
                        .err("a `syntax` rule of category `term` must start with a keyword");
                }
                crate::notation::add_syn_rule(crate::notation::SynRule { cat, prec, items });
                Ok(Decl::Macro(pos))
            }
            "macro_rules" => {
                let mut n = 0;
                while self.eat_sym("|") {
                    self.expect_sym("`(")?;
                    let pattern = self.syn_parse_cat("term", true, 0)?;
                    self.expect_sym(")")?;
                    self.expect_sym("=>")?;
                    self.expect_sym("`(")?;
                    let mut depth = 1;
                    let mut body = Vec::new();
                    loop {
                        let t = self.toks[self.i].clone();
                        match t.tok {
                            Tok::Eof => return self.err("unclosed `macro_rules` body"),
                            Tok::Sym("(") | Tok::Sym("`(") => depth += 1,
                            Tok::Sym(")") => {
                                depth -= 1;
                                if depth == 0 {
                                    self.next();
                                    break;
                                }
                            }
                            _ => {}
                        }
                        body.push(t);
                        self.i += 1;
                    }
                    crate::notation::add_syn_macro(crate::notation::SynMacro { pattern, body });
                    n += 1;
                }
                if n == 0 {
                    return self.err("expected `| `(pattern) => `(expansion)` after `macro_rules`");
                }
                Ok(Decl::Macro(pos))
            }
            "macro" => {
                let name = match self.next() {
                    Tok::Str(s) => s,
                    t => {
                        return self.err(format!(
                            "expected the macro's name as a string, found {}",
                            describe(&t)
                        ))
                    }
                };
                let mut params = Vec::new();
                let mut precs = Vec::new();
                loop {
                    // A keyword between parameters: `"and"`.
                    if let Tok::Str(w) = self.raw().tok.clone() {
                        let ok = matches!(lex(&w).as_deref(), Ok([t, e]) if tok_text(&t.tok).as_deref() == Some(w.as_str()) && e.tok == Tok::Eof);
                        if !ok {
                            return self.err(format!(
                                "a macro keyword must be one name or symbol, not \"{w}\""
                            ));
                        }
                        self.next();
                        params.push((w, "lit".to_string()));
                        precs.push(None);
                        continue;
                    }
                    if !(matches!(self.raw().tok, Tok::Ident(_))
                        && matches!(
                            self.toks.get(self.i + 1).map(|t| &t.tok),
                            Some(Tok::Sym(":"))
                        ))
                    {
                        break;
                    }
                    let x = self.ident_any()?;
                    self.expect_sym(":")?;
                    let mut kind = self.ident_any()?;
                    if !["term", "ident", "num", "tactic", "tacticSeq"].contains(&kind.as_str()) {
                        return self.err(format!(
                            "a macro parameter is a `term`, `ident`, `num`, `tactic` or `tacticSeq`, not `{kind}`"
                        ));
                    }
                    // `xs:term,*`: terms separated by commas, substituted
                    // as they are written (`[$xs]`).
                    if kind == "term"
                        && self.is_sym(",")
                        && matches!(self.peek_at(1), Tok::Sym("*"))
                    {
                        self.next();
                        self.next();
                        kind = "term,*".to_string();
                    }
                    // `x:term:65`: the argument is parsed at that precedence.
                    let prec = if kind == "term"
                        && self.is_sym(":")
                        && matches!(self.peek_at(1), Tok::Num(_))
                    {
                        self.next();
                        match self.next() {
                            Tok::Num(k) => {
                                Some(k.to_string().parse::<u32>().map_err(|_| ParseError {
                                    pos: self.pos(),
                                    msg: "a precedence must be a small number".into(),
                                })?)
                            }
                            _ => unreachable!(),
                        }
                    } else {
                        None
                    };
                    params.push((x, kind));
                    precs.push(prec);
                }
                self.expect_sym(":")?;
                let cat = self.ident_any()?;
                if cat != "tactic" && cat != "term" {
                    return self.err("a macro is a `tactic` or a `term`");
                }
                self.expect_sym("=>")?;
                self.expect_sym("`(")?;
                if cat == "tactic" {
                    if self.ident_any()? != "tactic" {
                        return self.err("expected `(tactic| …)");
                    }
                    self.expect_sym("|")?;
                }
                let mut depth = 1;
                let mut body = Vec::new();
                loop {
                    let t = self.toks[self.i].clone();
                    match t.tok {
                        Tok::Eof => return self.err("unclosed macro body"),
                        Tok::Sym("(") | Tok::Sym("`(") => depth += 1,
                        Tok::Sym(")") => {
                            depth -= 1;
                            if depth == 0 {
                                self.next();
                                break;
                            }
                        }
                        _ => {}
                    }
                    body.push(t);
                    self.i += 1;
                }
                if body.is_empty() {
                    return self.err("empty macro body");
                }
                crate::notation::register_macro(crate::notation::Macro {
                    name,
                    cat,
                    params,
                    precs,
                    body,
                });
                Ok(Decl::Macro(pos))
            }
            "notation" => {
                // `notation:65 x " ⊞ " y => body`: an infix operator whose
                // meaning is an expression over its operands.
                self.expect_sym(":")?;
                let prec = match self.next() {
                    Tok::Num(n) => n.parse::<u32>().map_err(|_| ParseError {
                        pos,
                        msg: "bad precedence".into(),
                    })?,
                    t => return self.err(format!("expected a precedence, found {}", describe(&t))),
                };
                let x = self.ident()?;
                let sym = match self.next() {
                    Tok::Str(s) => s.trim().to_string(),
                    t => {
                        return self.err(format!(
                            "expected the operator as a string, found {}",
                            describe(&t)
                        ))
                    }
                };
                if sym.is_empty()
                    || sym
                        .chars()
                        // Superscripts such as `⁻¹` are symbols.
                        .any(|c| {
                            c.is_alphanumeric() && !"⁰¹²³⁴⁵⁶⁷⁸⁹".contains(c) || c.is_whitespace()
                        })
                {
                    return self.err(format!("an operator is made of symbols, not `{sym}`"));
                }
                // Known to the lexer at once, even if the body is not on
                // this line (the file is scanned line by line first).
                crate::notation::register(&sym, prec, false, "");
                let y = self.ident()?;
                if x == y {
                    return self.err("the two operands need different names");
                }
                self.expect_sym("=>")?;
                let body = self.term()?;
                crate::notation::register_notation(&sym, prec, &x, &y, body);
                Ok(Decl::Macro(pos))
            }
            "infixl" | "infixr" | "infix" | "prefix" | "postfix" => {
                self.expect_sym(":")?;
                let prec = match self.next() {
                    // `max`: the operand is an argument (`√x`, `√(a + b)`)
                    Tok::Ident(m) if m == "max" => 1024,
                    Tok::Num(n) => n.parse::<u32>().map_err(|_| ParseError {
                        pos,
                        msg: "bad precedence".into(),
                    })?,
                    t => return self.err(format!("expected a precedence, found {}", describe(&t))),
                };
                let sym = match self.next() {
                    Tok::Str(s) => s.trim().to_string(),
                    t => {
                        return self.err(format!(
                            "expected the operator as a string, found {}",
                            describe(&t)
                        ))
                    }
                };
                if sym.is_empty()
                    || sym
                        .chars()
                        // Superscripts such as `⁻¹` are symbols.
                        .any(|c| {
                            c.is_alphanumeric() && !"⁰¹²³⁴⁵⁶⁷⁸⁹".contains(c) || c.is_whitespace()
                        })
                {
                    return self.err(format!("an operator is made of symbols, not `{sym}`"));
                }
                self.expect_sym("=>")?;
                let func = self.ident()?;
                let right = kw == "infixr";
                let prefix = kw == "prefix";
                let postfix = kw == "postfix";
                if postfix {
                    crate::notation::register_postfix(&sym, prec, &func);
                } else if prefix {
                    crate::notation::register_prefix(&sym, prec, &func);
                } else {
                    crate::notation::register(&sym, prec, right, &func);
                }
                Ok(Decl::Infix {
                    sym,
                    prec,
                    right,
                    prefix,
                    postfix,
                    func,
                    pos,
                })
            }
            "def" | "theorem" | "abbrev" | "example" | "opaque" => {
                let kind = match kw.as_str() {
                    "def" => DefKind::Def,
                    "theorem" => DefKind::Theorem,
                    "abbrev" => DefKind::Abbrev,
                    "opaque" => DefKind::Opaque,
                    _ => DefKind::Example,
                };
                self.def_rest(kind, pos, mods)
            }
            "partial" => {
                self.expect_kw("def")?;
                self.def_rest(DefKind::Partial, pos, mods)
            }
            "instance" => self.def_rest(DefKind::Instance, pos, mods),
            "axiom" => {
                let name = self.ident()?;
                let lparams = self.level_params()?;
                let binders = self.binder_groups(false)?;
                self.expect_sym(":")?;
                let ty = self.term()?;
                Ok(Decl::Axiom {
                    name,
                    lparams,
                    binders,
                    ty,
                    mods,
                    pos,
                })
            }
            "inductive" => {
                let name = self.ident()?;
                let lparams = self.level_params()?;
                let binders = self.binder_groups(false)?;
                let ty = if self.eat_sym(":") {
                    Some(self.term()?)
                } else {
                    None
                };
                self.eat_kw("where");
                let mut ctors = Vec::new();
                while self.is_sym("|") {
                    let cpos = self.pos();
                    self.next();
                    let cname = self.ident()?;
                    let cbinders = self.binder_groups(false)?;
                    let cty = if self.eat_sym(":") {
                        Some(self.term()?)
                    } else {
                        None
                    };
                    ctors.push(Ctor {
                        name: cname,
                        binders: cbinders,
                        ty: cty,
                        pos: cpos,
                    });
                }
                let deriving = self.deriving()?;
                Ok(Decl::Inductive {
                    name,
                    lparams,
                    binders,
                    ty,
                    ctors,
                    deriving,
                    mods,
                    pos,
                })
            }
            "structure" | "class" => {
                let is_class = kw == "class";
                let name = self.ident()?;
                let lparams = self.level_params()?;
                let binders = self.binder_groups(false)?;
                let mut extends = Vec::new();
                if self.eat_kw("extends") {
                    loop {
                        extends.push(self.expr(51)?);
                        if !self.eat_sym(",") {
                            break;
                        }
                    }
                }
                let ty = if self.eat_sym(":") {
                    Some(self.term()?)
                } else {
                    None
                };
                let mut ctor = None;
                let mut fields = Vec::new();
                if self.eat_kw("where") {
                    if matches!(self.peek(), Tok::Ident(_))
                        && matches!(self.peek_at(1), Tok::Sym("::"))
                    {
                        ctor = Some(self.ident()?);
                        self.next();
                    }
                    while let Tok::Ident(fname) = self.peek().clone() {
                        if fname == "deriving" {
                            break;
                        }
                        let fpos = self.pos();
                        let fcol = fpos.col;
                        self.next();
                        let mut names = vec![fname];
                        while let Tok::Ident(n) = self.peek().clone() {
                            if KEYWORDS.contains(&n.as_str()) {
                                break;
                            }
                            names.push(n);
                            self.next();
                        }
                        let fbinders = self.binder_groups(false)?;
                        self.expect_sym(":")?;
                        let fty = self.indented(fcol + 1, |p| p.term())?;
                        let default = if self.eat_sym(":=") {
                            Some(self.indented(fcol + 1, |p| p.term())?)
                        } else {
                            None
                        };
                        for n in names {
                            fields.push(Field {
                                name: n,
                                binders: fbinders.clone(),
                                ty: fty.clone(),
                                default: default.clone(),
                                pos: fpos,
                            });
                        }
                    }
                }
                let deriving = self.deriving()?;
                Ok(Decl::Structure {
                    is_class,
                    name,
                    lparams,
                    binders,
                    extends,
                    ty,
                    ctor,
                    fields,
                    deriving,
                    mods,
                    pos,
                })
            }
            "mutual" => {
                let mut ds = Vec::new();
                self.with_frame(
                    Frame {
                        min_col: 0,
                        exc_col: None,
                        start: None,
                    },
                    |p| {
                        while !p.is_kw("end") {
                            if p.at_eof() {
                                return p.err("expected `end` to close `mutual`");
                            }
                            ds.push(p.decl()?);
                        }
                        p.next();
                        Ok(())
                    },
                )?;
                Ok(Decl::Mutual(ds, pos))
            }
            "namespace" => Ok(Decl::Namespace(self.ident()?, pos)),
            "section" => {
                let n = if let Tok::Ident(_) = self.peek() {
                    Some(self.ident()?)
                } else {
                    None
                };
                Ok(Decl::Section(n, pos))
            }
            "end" => {
                let n = if let Tok::Ident(_) = self.peek() {
                    Some(self.ident()?)
                } else {
                    None
                };
                Ok(Decl::End(n, pos))
            }
            "open" => {
                let mut ns = Vec::new();
                while matches!(self.peek(), Tok::Ident(s) if !KEYWORDS.contains(&s.as_str())) {
                    ns.push(self.ident()?);
                }
                // `open X (a b)`: only those names, as aliases (like `export`).
                let d = if ns.len() == 1 && self.is_sym("(") {
                    self.next();
                    let mut names = Vec::new();
                    while let Tok::Ident(_) = self.peek() {
                        names.push(self.ident()?);
                    }
                    self.expect_sym(")")?;
                    Decl::Export(ns.pop().unwrap(), names, pos)
                } else {
                    Decl::Open(ns, pos)
                };
                // `open X in d`: for the one declaration `d`, as a section.
                if self.eat_kw("in") {
                    let inner = self.decl()?;
                    self.pending.push(d);
                    self.pending.push(inner);
                    self.pending.push(Decl::End(None, pos));
                    return Ok(Decl::Section(None, pos));
                }
                Ok(d)
            }
            "export" => {
                let ns = self.ident()?;
                self.expect_sym("(")?;
                let mut names = Vec::new();
                while let Tok::Ident(_) = self.peek() {
                    names.push(self.ident()?);
                }
                self.expect_sym(")")?;
                Ok(Decl::Export(ns, names, pos))
            }
            "universe" => {
                let mut ns = Vec::new();
                while let Tok::Ident(_) = self.peek() {
                    ns.push(self.ident()?);
                }
                self.universes.extend(ns.iter().cloned());
                Ok(Decl::Universe(ns, pos))
            }
            "attribute" => {
                // `attribute [instance] f g` (leemath).
                self.expect_sym("[")?;
                let mut attrs = Vec::new();
                while let Tok::Ident(a) = self.peek().clone() {
                    self.next();
                    attrs.push(a);
                    if !self.eat_sym(",") {
                        break;
                    }
                }
                self.expect_sym("]")?;
                let mut names = Vec::new();
                while matches!(self.peek(), Tok::Ident(s) if !KEYWORDS.contains(&s.as_str()))
                    && self.toks[self.i].pos.line == pos.line
                {
                    names.push(self.ident()?);
                }
                if names.is_empty() {
                    return self.err("`attribute [...]` needs a name");
                }
                Ok(Decl::Attribute(attrs, names, pos))
            }
            "variable" => Ok(Decl::Variable(self.binder_groups(false)?, pos)),
            "import" => Ok(Decl::Import(self.ident()?, pos)),
            other => Err(ParseError {
                pos,
                msg: format!("expected a declaration, found `{other}`"),
            }),
        }
    }

    fn ident_any(&mut self) -> PResult<String> {
        match self.next() {
            Tok::Ident(s) => Ok(s),
            t => self.err(format!("expected a name, found {}", describe(&t))),
        }
    }

    fn deriving(&mut self) -> PResult<Vec<String>> {
        // Possibly at column 1 under the declaration, like `termination_by`.
        if !matches!(&self.toks[self.i].tok, Tok::Ident(w) if w == "deriving") {
            return Ok(Vec::new());
        }
        let col = self.toks[self.i].pos.col;
        self.i += 1;
        let f = Frame {
            min_col: col + 1,
            exc_col: None,
            start: Some(self.i),
        };
        self.with_frame(f, |p| {
            let mut out = Vec::new();
            loop {
                out.push(p.ident()?);
                if !p.eat_sym(",") {
                    break;
                }
            }
            Ok(out)
        })
    }

    fn def_rest(&mut self, kind: DefKind, pos: Pos, mut mods: Modifiers) -> PResult<Decl> {
        // `instance (priority := low) …`
        if kind == DefKind::Instance
            && matches!(self.peek(), Tok::Sym(s) if *s == "(")
            && matches!(self.peek_at(1), Tok::Ident(s) if s == "priority")
        {
            self.next();
            self.next();
            self.expect_sym(":=")?;
            let prio = match self.next() {
                Tok::Ident(s) if s == "low" => 100,
                Tok::Ident(s) if s == "mid" => 500,
                Tok::Ident(s) if s == "default" => 1000,
                Tok::Ident(s) if s == "high" => 10000,
                Tok::Num(n) => n.parse::<u32>().map_err(|_| ParseError {
                    pos,
                    msg: "priority out of range".into(),
                })?,
                _ => {
                    return Err(ParseError {
                        pos,
                        msg: "a priority is `low`, `mid`, `default`, `high` or a number".into(),
                    })
                }
            };
            self.expect_sym(")")?;
            mods.attrs.push(format!("priority {prio}"));
        }
        // `instance : C α` has no name; `example` neither.
        let name = if kind == DefKind::Example
            || (kind == DefKind::Instance
                && !matches!(self.peek(), Tok::Ident(s) if !KEYWORDS.contains(&s.as_str())))
        {
            String::new()
        } else {
            self.ident()?
        };
        let lparams = self.level_params()?;
        let sig_start = self.pos();
        let binders = self.binder_groups(false)?;
        let sig_end = self.pos();
        let ty = if self.eat_sym(":") {
            Some(self.term()?)
        } else {
            None
        };
        // Contracts: `requires [h :] P`, `ensures Q` (about `result`).
        loop {
            let req = self.is_kw("requires");
            if !req && !self.is_kw("ensures") {
                break;
            }
            self.next();
            let mut name = None;
            if req {
                if let (Tok::Ident(n), Tok::Sym(":")) =
                    (&self.toks[self.i].tok, &self.toks[self.i + 1].tok)
                {
                    if !KEYWORDS.contains(&n.as_str()) {
                        name = Some(n.clone());
                        self.i += 2;
                    }
                }
            }
            let start = self.pos();
            let expr = self.term()?;
            let end = self.toks[self.i].pos;
            let c = Clause {
                name,
                expr,
                start,
                end,
            };
            if req {
                mods.requires.push(c);
            } else {
                mods.ensures.push(c);
            }
            mods.sig = Some((sig_start, sig_end));
        }
        let mut unfold = Vec::new();
        if self.eat_kw("unfolding") {
            while let Tok::Ident(n) = self.peek().clone() {
                if KEYWORDS.contains(&n.as_str()) {
                    break;
                }
                self.next();
                unfold.push(n);
            }
        }
        let body = if self.eat_sym(":=") {
            DefBody::Expr(self.term()?)
        } else if self.is_sym("|") {
            DefBody::Arms(self.arms()?)
        } else if kind != DefKind::Opaque && self.is_kw("where") {
            // `instance : C α where f := …` and `def x : S where f := …`:
            // a structure instance.
            let wpos = self.pos();
            self.next();
            let mut fields = Vec::new();
            while let Tok::Ident(n) = self.peek().clone() {
                let fcol = self.pos().col;
                self.next();
                let fbinders = self.binder_groups(true)?;
                let v = if self.is_sym("|") {
                    let arms = self.arms()?;
                    Expr {
                        pos: wpos,
                        kind: ExprKind::LamMatch(arms),
                    }
                } else {
                    self.expect_sym(":=")?;
                    self.indented(fcol + 1, |p| p.term())?
                };
                let v = if fbinders.is_empty() {
                    v
                } else {
                    Expr {
                        pos: wpos,
                        kind: ExprKind::Lam(fbinders, Box::new(v)),
                    }
                };
                fields.push((n, v));
            }
            DefBody::Expr(Expr {
                pos: wpos,
                kind: ExprKind::StructInst(None, fields, None),
            })
        } else if kind == DefKind::Opaque {
            DefBody::Expr(Expr {
                pos,
                kind: ExprKind::Hole,
            })
        } else {
            return self.err(format!("expected `:=` or `|`, found {}", self.describe()));
        };
        self.termination(&mut mods)?;
        let mut wheres = Vec::new();
        // `where` may sit at column 1, under the declaration.
        let raw_where = matches!(&self.toks[self.i].tok, Tok::Ident(w) if w == "where");
        if raw_where && !self.is_kw("where") {
            self.i += 1;
        }
        if raw_where || self.eat_kw("where") {
            if self.is_kw("where") {
                self.next();
            }
            while let Tok::Ident(_) = self.peek() {
                let wpos = self.pos();
                let n = self.ident()?;
                let wcol = wpos.col;
                let d = self.indented(wcol, |p| {
                    let lparams = p.level_params()?;
                    let binders = p.binder_groups(false)?;
                    let ty = if p.eat_sym(":") {
                        Some(p.term()?)
                    } else {
                        None
                    };
                    let body = if p.eat_sym(":=") {
                        DefBody::Expr(p.indented(wcol + 1, |q| q.term())?)
                    } else {
                        DefBody::Arms(p.arms()?)
                    };
                    Ok(Decl::Def {
                        // Helpers of a `partial def` are partial too.
                        kind: if kind == DefKind::Partial {
                            DefKind::Partial
                        } else {
                            DefKind::Def
                        },
                        name: n,
                        lparams,
                        binders,
                        ty,
                        unfold: vec![],
                        body,
                        wheres: vec![],
                        mods: Modifiers {
                            private: false,
                            protected: false,
                            attrs: vec![],
                            termination: None,
                            decreasing: None,
                            ..Default::default()
                        },
                        pos: wpos,
                    })
                })?;
                wheres.push(d);
            }
        }
        self.termination(&mut mods)?;
        Ok(Decl::Def {
            kind,
            name,
            lparams,
            binders,
            ty,
            unfold,
            body,
            wheres,
            mods,
            pos,
        })
    }

    /// `termination_by [x y =>] e` and `decreasing_by tactics`, possibly at
    /// column 1 under the declaration.
    fn termination(&mut self, mods: &mut Modifiers) -> PResult<()> {
        loop {
            let raw = match &self.toks[self.i].tok {
                Tok::Ident(w)
                    if w == "termination_by" || w == "decreasing_by" || w == "ensures_by" =>
                {
                    w.clone()
                }
                _ => return Ok(()),
            };
            let col = self.toks[self.i].pos.col;
            self.i += 1;
            let f = Frame {
                min_col: col + 1,
                exc_col: None,
                start: Some(self.i),
            };
            if raw == "termination_by" {
                let r = self.with_frame(f, |p| {
                    // `x y =>` binds the last arguments.
                    let mut j = p.i;
                    let mut names = Vec::new();
                    while let Tok::Ident(n) = &p.toks[j].tok {
                        if KEYWORDS.contains(&n.as_str()) {
                            break;
                        }
                        names.push(n.clone());
                        j += 1;
                    }
                    if matches!(p.toks[j].tok, Tok::Sym("=>")) && p.visible_at(j - p.i) {
                        p.i = j + 1;
                    } else {
                        names.clear();
                    }
                    Ok((names, p.term()?))
                })?;
                mods.termination = Some(r);
            } else if raw == "ensures_by" {
                // Checked when `f.spec` is elaborated; kept as source text.
                let start = self.pos();
                self.with_frame(f, |p| p.tactic_seq())?;
                let end = self.toks[self.i].pos;
                mods.ensures_by = Some((start, end));
            } else {
                let t = self.with_frame(f, |p| p.tactic_seq())?;
                mods.decreasing = Some(t);
            }
        }
    }
}

fn tuple_pattern(ps: Vec<Pattern>, pos: Pos) -> Pattern {
    let mut it = ps.into_iter().rev();
    let mut r = it.next().unwrap();
    for p in it {
        r = Pattern::Ctor("Prod.mk".into(), vec![p, r], pos);
    }
    r
}

fn describe(t: &Tok) -> String {
    match t {
        Tok::Ident(s) => format!("`{s}`"),
        Tok::Num(n) => format!("`{n}`"),
        Tok::Sci(..) => "a decimal number".into(),
        Tok::Str(_) => "a string".into(),
        Tok::Char(_) => "a character".into(),
        Tok::Sym(s) => format!("`{s}`"),
        Tok::DotBrace => "`.{`".into(),
        Tok::Eof => "the end of the input".into(),
    }
}

/// `(· + 1)` is `fun x => x + 1`.
fn cdot_to_lambda(e: Expr) -> Expr {
    fn has_cdot(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Cdot => true,
            ExprKind::App(f, args) => {
                has_cdot(f)
                    || args
                        .iter()
                        .any(|a| matches!(a, Arg::Pos(x) | Arg::Named(_, x) if has_cdot(x)))
            }
            ExprKind::BinOp(_, a, b) => has_cdot(a) || has_cdot(b),
            ExprKind::UnOp(_, a) | ExprKind::Proj(a, _) => has_cdot(a),
            _ => false,
        }
    }
    fn replace(e: Expr, n: &mut usize) -> Expr {
        let pos = e.pos;
        let kind = match e.kind {
            ExprKind::Cdot => {
                *n += 1;
                ExprKind::Ident(format!("_c{n}"), None)
            }
            ExprKind::App(f, args) => {
                let f = replace(*f, n);
                let args = args
                    .into_iter()
                    .map(|a| match a {
                        Arg::Pos(x) => Arg::Pos(replace(x, n)),
                        Arg::Named(s, x) => Arg::Named(s, replace(x, n)),
                    })
                    .collect();
                ExprKind::App(Box::new(f), args)
            }
            ExprKind::BinOp(op, a, b) => {
                let a = replace(*a, n);
                let b = replace(*b, n);
                ExprKind::BinOp(op, Box::new(a), Box::new(b))
            }
            ExprKind::UnOp(op, a) => ExprKind::UnOp(op, Box::new(replace(*a, n))),
            ExprKind::Proj(a, f) => ExprKind::Proj(Box::new(replace(*a, n)), f),
            k => k,
        };
        Expr { pos, kind }
    }
    if !has_cdot(&e) {
        return e;
    }
    let pos = e.pos;
    let mut n = 0;
    let body = replace(e, &mut n);
    let binders = (1..=n)
        .map(|i| Binder {
            name: format!("_c{i}"),
            ty: None,
            kind: BinderKind::Explicit,
            mult: Mult::Many,
            pos,
        })
        .collect();
    Expr {
        pos,
        kind: ExprKind::Lam(binders, Box::new(body)),
    }
}

/// Parses a whole file.
/// The text of a name or symbol token.
fn tok_text(t: &Tok) -> Option<String> {
    match t {
        Tok::Ident(s) => Some(s.clone()),
        Tok::Sym(s) => Some(s.to_string()),
        _ => None,
    }
}

/// The text of an interpolated expression is source as written, except
/// that inside the outer string a `\"` stands for `"`.
/// A tactic sequence written as text (what `run_tac` evaluates to).
pub fn parse_tactics(src: &str) -> PResult<Vec<Tactic>> {
    let mut p = Parser::new(src)?;
    let t = p.tactic_seq()?;
    if !p.at_eof() {
        return p.err("unexpected text after the tactics");
    }
    Ok(t)
}

pub fn parse_file(src: &str) -> PResult<Vec<Decl>> {
    // Operators declared in this file, before lexing it.
    for line in src.lines() {
        // `infixl:65`, also `infixl : 65`.
        if ["infixl", "infixr", "infix", "prefix", "postfix", "notation"]
            .iter()
            .any(|k| {
                line.strip_prefix(k)
                    .is_some_and(|r| r.trim_start().starts_with(':'))
            })
        {
            if let Ok(mut p) = Parser::new(line) {
                let _ = p.decl();
            }
        }
    }
    let mut p = Parser::new(src)?;
    let mut out = Vec::new();
    while !p.at_eof() {
        if p.raw().pos.col != 1 {
            return p.err("a declaration must start at the beginning of a line");
        }
        out.push(p.decl()?);
        out.append(&mut p.pending);
        if !p.at_eof() && p.raw().pos.col != 1 {
            return p.err(format!(
                "unexpected {} (a declaration's continuation lines must be indented; this line starts a new one?)",
                describe(&p.raw().tok)
            ));
        }
    }
    Ok(out)
}

/// The expansion of `grind [names]`.
fn grind_tactic(p: &Parser, names: Vec<String>, pos: Pos) -> TacticKind {
    let t = |kind| Tactic { kind, pos };
    let basic = || {
        t(TacticKind::First(vec![
            vec![t(TacticKind::Rfl)],
            vec![t(TacticKind::Assumption)],
            vec![t(TacticKind::Contradiction)],
            vec![t(TacticKind::Linarith(vec![]))],
            vec![t(TacticKind::Omega)],
            vec![t(TacticKind::Ring)],
            vec![t(TacticKind::Positivity)],
            vec![t(TacticKind::Cc)],
            // Products of facts, last: the costliest.
            vec![t(TacticKind::Nlinarith(vec![]))],
        ]))
    };
    // `∧` goals, after introducing hypotheses.
    let and = || {
        t(TacticKind::First(vec![
            vec![basic()],
            vec![t(TacticKind::Then(
                Box::new(t(TacticKind::Constructor)),
                Box::new(basic()),
            ))],
        ]))
    };
    let imp = || {
        t(TacticKind::First(vec![
            vec![and()],
            vec![t(TacticKind::Intros), and()],
        ]))
    };
    // `↔`: both directions.
    let closer = || {
        t(TacticKind::First(vec![
            vec![imp()],
            vec![t(TacticKind::Then(
                Box::new(t(TacticKind::Constructor)),
                Box::new(imp()),
            ))],
        ]))
    };
    let mut c = closer();
    for _ in 0..3 {
        c = t(TacticKind::First(vec![
            vec![closer()],
            vec![t(TacticKind::Then(
                Box::new(t(TacticKind::Split)),
                Box::new(c),
            ))],
        ]));
    }
    let mut steps = Vec::new();
    if !names.is_empty() {
        let unfold = p.at_each(vec![Some("*".into())], true, pos, |at| {
            TacticKind::Unfold(names.clone(), at)
        });
        steps.push(t(TacticKind::Try(vec![t(unfold)])));
    }
    steps.push(c);
    TacticKind::Paren(steps)
}
