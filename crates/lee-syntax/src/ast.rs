//! The surface syntax tree.

pub use crate::lexer::Pos;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderKind {
    Explicit,
    Implicit,
    Instance,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mult {
    Zero,
    One,
    Many,
}

#[derive(Clone, Debug)]
pub struct Binder {
    pub name: String,
    pub ty: Option<Expr>,
    pub kind: BinderKind,
    pub mult: Mult,
    pub pos: Pos,
}

#[derive(Clone, Debug)]
pub enum Level {
    Num(u32),
    Name(String),
    Succ(Box<Level>, u32),
    Max(Box<Level>, Box<Level>),
    IMax(Box<Level>, Box<Level>),
    Hole,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub pos: Pos,
    pub kind: ExprKind,
}

#[derive(Clone, Debug)]
pub enum Arg {
    Pos(Expr),
    Named(String, Expr),
}

#[derive(Clone, Debug)]
pub enum Pattern {
    /// A variable, or a constructor without arguments (resolved later).
    Var(String, Pos),
    Wild(Pos),
    Ctor(String, Vec<Pattern>, Pos),
    Num(String, Pos),
    /// `p + k`
    Add(Box<Pattern>, String, Pos),
    Str(String, Pos),
    Char(char, Pos),
    /// `⟨p, q⟩`
    Anon(Vec<Pattern>, Pos),
    /// `x@p`
    As(String, Box<Pattern>, Pos),
    /// `.(e)`: an inaccessible pattern.
    Inaccessible(Box<Expr>),
}

impl Pattern {
    pub fn pos(&self) -> Pos {
        match self {
            Pattern::Var(_, p)
            | Pattern::Wild(p)
            | Pattern::Ctor(_, _, p)
            | Pattern::Num(_, p)
            | Pattern::Add(_, _, p)
            | Pattern::Str(_, p)
            | Pattern::Char(_, p)
            | Pattern::Anon(_, p)
            | Pattern::As(_, _, p) => *p,
            Pattern::Inaccessible(e) => e.pos,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Arm {
    pub pats: Vec<Pattern>,
    pub rhs: Expr,
    pub pos: Pos,
}

#[derive(Clone, Debug)]
pub enum DoStmt {
    /// `let x := e` or `let x : T := e`, or with `mut`
    Let {
        name: String,
        ty: Option<Expr>,
        val: Expr,
        mutable: bool,
        pos: Pos,
    },
    /// `let x ← e` / `x ← e`
    Bind {
        pat: Pattern,
        ty: Option<Expr>,
        val: Expr,
        pos: Pos,
    },
    /// `x := e` for a `mut` variable
    Assign {
        name: String,
        val: Expr,
        pos: Pos,
    },
    /// An action.
    Expr(Expr),
    /// `if c then … else …` as a statement, `unless c do …`
    If {
        cond: Expr,
        then: Vec<DoStmt>,
        els: Option<Vec<DoStmt>>,
        pos: Pos,
    },
    /// `for x in xs do …`
    For {
        pat: Pattern,
        coll: Expr,
        body: Vec<DoStmt>,
        pos: Pos,
    },
    /// `match` as a statement
    Match {
        discrs: Vec<Expr>,
        arms: Vec<(Vec<Pattern>, Vec<DoStmt>, Pos)>,
        pos: Pos,
    },
    Return(Option<Expr>, Pos),
    /// `break` and `continue` in a `for` body
    Break(Pos),
    Continue(Pos),
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Ident(String, Option<Vec<Level>>),
    /// `@f`: all arguments explicit.
    Explicit(String, Option<Vec<Level>>),
    Num(String),
    Str(String),
    Char(char),
    Sort(Level),
    /// `Type u` = `Sort (u+1)`
    Type(Option<Level>),
    Prop,
    Hole,
    /// `?x`
    NamedHole(String),
    App(Box<Expr>, Vec<Arg>),
    Lam(Vec<Binder>, Box<Expr>),
    /// `fun | p => e | …`
    LamMatch(Vec<Arm>),
    Pi(Vec<Binder>, Box<Expr>),
    Arrow(Box<Expr>, Box<Expr>),
    Let(String, Vec<Binder>, Option<Box<Expr>>, Box<Expr>, Box<Expr>),
    /// `let ⟨a, b⟩ := e; body`
    LetPat(Pattern, Box<Expr>, Box<Expr>),
    Have(Option<String>, Box<Expr>, Box<Expr>, Box<Expr>),
    Show(Box<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    /// `if h : c then t else e`
    IfH(String, Box<Expr>, Box<Expr>, Box<Expr>),
    Match(Vec<Expr>, Option<Box<Expr>>, Vec<Arm>),
    /// `⟨a, b, c⟩`
    Anon(Vec<Expr>),
    /// `{ x := a, y := b }` or `{ s with x := a }`, with an optional type
    StructInst(Option<Box<Expr>>, Vec<(String, Expr)>, Option<Box<Expr>>),
    /// `e.f` or `e.1`
    Proj(Box<Expr>, String),
    BinOp(&'static str, Box<Expr>, Box<Expr>),
    UnOp(&'static str, Box<Expr>),
    /// `(e : T)`
    Ascribe(Box<Expr>, Box<Expr>),
    /// `∃ x y, p`
    Exists(Vec<Binder>, Box<Expr>),
    /// `[a, b, c]`
    List(Vec<Expr>),
    /// `(a, b)`
    Tuple(Vec<Expr>),
    Do(Vec<DoStmt>),
    /// `.ctor args` with the type from the expected type
    DotIdent(String),
    /// `·` in `(· + 1)`
    Cdot,
    /// `by tac`
    By(Vec<Tactic>),
    /// A hole left by a tactic (`cases`): elaborated as a new goal.
    TacHole(usize),
    /// `e ▸ h`
    Subst(Box<Expr>, Box<Expr>),
    /// `$"interp {x}"` is not supported; `s!"…"` is
    Interp(Vec<InterpPart>),
    /// `(← e)` in a `do` block: `e` runs before the statement.
    Lift(Box<Expr>),
}

#[derive(Clone, Debug)]
pub enum InterpPart {
    Str(String),
    Expr(Expr),
}

#[derive(Clone, Debug)]
pub struct Ctor {
    pub name: String,
    pub binders: Vec<Binder>,
    pub ty: Option<Expr>,
    pub pos: Pos,
}

#[derive(Clone, Debug)]
pub struct Field {
    pub name: String,
    pub binders: Vec<Binder>,
    pub ty: Expr,
    pub default: Option<Expr>,
    pub pos: Pos,
}

#[derive(Clone, Debug)]
pub enum DefBody {
    Expr(Expr),
    Arms(Vec<Arm>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefKind {
    Def,
    Abbrev,
    Theorem,
    Partial,
    Instance,
    Example,
    Opaque,
}

/// A contract clause: `requires [h :] P` or `ensures Q`, kept as the source
/// text between `start` and `end` (the elaborator generates `f.spec` from it).
#[derive(Clone, Debug)]
pub struct Clause {
    pub name: Option<String>,
    pub expr: Expr,
    pub start: Pos,
    pub end: Pos,
}

#[derive(Clone, Debug, Default)]
pub struct Modifiers {
    pub private: bool,
    pub protected: bool,
    pub attrs: Vec<String>,
    /// `termination_by x y => e`: the names bound to the last arguments,
    /// and the measure.
    pub termination: Option<(Vec<String>, Expr)>,
    /// `decreasing_by tactics`.
    pub decreasing: Option<Vec<Tactic>>,
    /// `requires` clauses: hypotheses of `f.spec`.
    pub requires: Vec<Clause>,
    /// `ensures` clauses about `result`, the value of `f`.
    pub ensures: Vec<Clause>,
    /// `ensures_by tactics`: the source span of the tactics proving `f.spec`.
    pub ensures_by: Option<(Pos, Pos)>,
    /// With a contract: the source span of the binders.
    pub sig: Option<(Pos, Pos)>,
}

#[derive(Clone, Debug)]
pub enum Decl {
    /// `infixl:65 " ⊕ " => f`, `infixr`, `infix`, `prefix`
    Infix {
        sym: String,
        prec: u32,
        right: bool,
        prefix: bool,
        postfix: bool,
        func: String,
        pos: Pos,
    },
    Def {
        kind: DefKind,
        name: String,
        lparams: Vec<String>,
        binders: Vec<Binder>,
        ty: Option<Expr>,
        unfold: Vec<String>,
        body: DefBody,
        wheres: Vec<Decl>,
        mods: Modifiers,
        pos: Pos,
    },
    Axiom {
        name: String,
        lparams: Vec<String>,
        binders: Vec<Binder>,
        ty: Expr,
        mods: Modifiers,
        pos: Pos,
    },
    Inductive {
        name: String,
        lparams: Vec<String>,
        binders: Vec<Binder>,
        ty: Option<Expr>,
        ctors: Vec<Ctor>,
        deriving: Vec<String>,
        mods: Modifiers,
        pos: Pos,
    },
    Structure {
        is_class: bool,
        name: String,
        lparams: Vec<String>,
        binders: Vec<Binder>,
        extends: Vec<Expr>,
        ty: Option<Expr>,
        ctor: Option<String>,
        fields: Vec<Field>,
        deriving: Vec<String>,
        mods: Modifiers,
        pos: Pos,
    },
    Mutual(Vec<Decl>, Pos),
    Namespace(String, Pos),
    Section(Option<String>, Pos),
    End(Option<String>, Pos),
    Open(Vec<String>, Pos),
    /// `export NS (a b)`: `a` and `b` name `NS.a` and `NS.b` everywhere.
    Export(String, Vec<String>, Pos),
    /// `attribute [instance, simp] f g`: attributes given after the fact.
    Attribute(Vec<String>, Vec<String>, Pos),
    Universe(Vec<String>, Pos),
    Variable(Vec<Binder>, Pos),
    Import(String, Pos),
    /// `macro "name" … : tactic => …`: registered while parsing.
    Macro(Pos),
    /// `#eval e`, `#check e`, `#print n`
    Command(String, Expr, Pos),
}

impl Decl {
    pub fn pos(&self) -> Pos {
        match self {
            Decl::Def { pos, .. }
            | Decl::Axiom { pos, .. }
            | Decl::Inductive { pos, .. }
            | Decl::Structure { pos, .. }
            | Decl::Mutual(_, pos)
            | Decl::Namespace(_, pos)
            | Decl::Section(_, pos)
            | Decl::End(_, pos)
            | Decl::Open(_, pos)
            | Decl::Export(_, _, pos)
            | Decl::Attribute(_, _, pos)
            | Decl::Universe(_, pos)
            | Decl::Variable(_, pos)
            | Decl::Import(_, pos)
            | Decl::Macro(pos)
            | Decl::Infix { pos, .. }
            | Decl::Command(_, _, pos) => *pos,
        }
    }
}

/// A step of a `conv` path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConvStep {
    Lhs,
    Rhs,
    Arg(usize),
}

/// A tactic (M8). Tactics build proof terms; the kernel checks the result.
#[derive(Clone, Debug)]
pub struct Tactic {
    pub kind: TacticKind,
    pub pos: Pos,
}

#[derive(Clone, Debug)]
pub struct TacAlt {
    pub ctor: String,
    pub names: Vec<String>,
    pub tacs: Vec<Tactic>,
    pub pos: Pos,
}

/// A rewrite rule: `e` or `← e`.
#[derive(Clone, Debug)]
pub struct RwRule {
    pub rev: bool,
    pub e: Expr,
}

#[derive(Clone, Debug)]
pub enum TacticKind {
    Intro(Vec<String>),
    Intros,
    Exact(Expr),
    /// `run_tac f`: `f : Meta.Goal → String` is evaluated on the goal and
    /// the text it returns runs as tactics.
    RunTac(Expr),
    Apply(Expr),
    Refine(Expr),
    Rfl,
    /// `trace_state`: print the goals (leemath #53).
    TraceState,
    Assumption,
    /// `cc`: congruence closure over the equality hypotheses.
    Cc,
    Constructor,
    Trivial,
    Contradiction,
    Exfalso,
    Left,
    Right,
    Decide,
    Omega,
    /// `linarith [e₁, …]`: linear arithmetic over `Rat`.
    Linarith(Vec<Expr>),
    /// An equation of commutative semiring terms over `Nat` (`Std.Ring`).
    Ring,
    /// `positivity`: `0 < e`, `0 ≤ e` from sign facts about products
    Positivity,
    /// `field_simp [hs]`: an equation over `Rat` with `a⁻¹`s (and `a ≠ 0`
    /// among the hypotheses) to a polynomial identity for `ring`.
    FieldSimp(Vec<Expr>),
    /// `conv => path… tactics`: rewrite only at the subterm the path picks
    Conv(Vec<Tactic>),
    /// Inside `conv`: `lhs`, `rhs`, `arg i` (explicit arguments, from 1)
    ConvPath(ConvStep),
    /// In `conv`: `ext x` goes under `fun x => …` (outside `conv`: `funext x`).
    ConvExt(Vec<String>),
    /// In `conv`: `pattern p` (and `conv in p => …`) goes to the first
    /// subterm that `p` matches.
    ConvPattern(Expr),
    /// `nlinarith [facts]`: `linarith` with products of pairs of facts
    Nlinarith(Vec<Expr>),
    Exists(Vec<Expr>),
    Cases(Expr, Vec<TacAlt>),
    Induction(String, Vec<TacAlt>),
    /// `obtain pat := e`, `rcases e with pat`
    Obtain(RPat, Expr),
    Rw(Vec<RwRule>, Option<String>),
    Simp {
        only: bool,
        rules: Vec<RwRule>,
        at: Option<String>,
    },
    Unfold(Vec<String>, Option<String>),
    Have(Option<String>, Option<Expr>, Expr),
    Show(Expr),
    Subst(String),
    Specialize(Expr),
    Revert(Vec<String>),
    Clear(Vec<String>),
    /// `· tacs`
    Focus(Vec<Tactic>),
    /// `t <;> u`
    Then(Box<Tactic>, Box<Tactic>),
    First(Vec<Vec<Tactic>>),
    Try(Vec<Tactic>),
    /// `… at *`: the tactic at each hypothesis (location `*` in it), then
    /// at the goal; each may fail.
    AtAll(Box<Tactic>, Box<Tactic>),
    Repeat(Vec<Tactic>),
    AllGoals(Vec<Tactic>),
    /// `next x y => tacs`: names the inaccessible locals of the goal
    Next(Vec<String>, Vec<Tactic>),
    /// `(tacs)`
    Paren(Vec<Tactic>),
    Skip,
    /// `sat_decide`: `∀ a, Sat.evalF a F = false` by a certificate.
    SatDecide,
    /// `bool_decide`: `∀ a, Sat.evalB a e = true` (or `evalB a x = evalB a y`)
    /// by Tseitin encoding and a certificate.
    BoolDecide,
    /// `bv_decide`: an equation of `Bool`, `Bits n` or `List Bool` values,
    /// bit by bit through `bool_decide`'s encoding.
    BvDecide,
    /// `smt`: an external SMT solver (z3) refutes the negated goal; the
    /// goal becomes an axiom of the declaration.
    Smt,
    /// `fail "why"`: always fails with the message.
    Fail(String),
    /// `split`: cases on the first `if` in the goal
    Split,
    /// `by_cases h : p`
    ByCases(Option<String>, Expr),
    /// `generalize h : e = x at h₁ h₂`: `e` becomes the new variable `x`
    /// in the goal and in `h₁ h₂`, with `h : e = x`.
    Generalize(Option<String>, Expr, String, Vec<String>),
    /// `calc a = b := p _ = c := q`
    Calc(Vec<(Expr, Expr)>),
}

/// rcases patterns: `x`, `_`, `⟨p, q⟩`, `p | q`.
#[derive(Clone, Debug)]
pub enum RPat {
    Name(String),
    Tuple(Vec<RPat>),
    Alts(Vec<RPat>),
}

impl TacticKind {
    /// The tactic with its location `*` set to `h`.
    pub fn at_loc(&self, h: &str) -> TacticKind {
        let set = |at: &Option<String>| match at {
            Some(x) if x == "*" => Some(h.to_string()),
            a => a.clone(),
        };
        match self {
            TacticKind::Rw(r, at) => TacticKind::Rw(r.clone(), set(at)),
            TacticKind::Simp { only, rules, at } => TacticKind::Simp {
                only: *only,
                rules: rules.clone(),
                at: set(at),
            },
            TacticKind::Unfold(n, at) => TacticKind::Unfold(n.clone(), set(at)),
            k => k.clone(),
        }
    }
}
