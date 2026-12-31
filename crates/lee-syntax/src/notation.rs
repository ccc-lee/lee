//! User-defined infix operators: `infixl:65 " ⊕ " => f`.
//!
//! An operator is known from the moment its file is parsed on (the parser
//! scans a file for them before lexing it), so it also works in the files
//! that import that file. Like Lean's notation, it is global.

use std::sync::Mutex;

#[derive(Clone, Debug)]
pub struct Infix {
    pub sym: &'static str,
    pub prec: u32,
    pub right: bool,
    /// `prefix`: one operand, after the symbol.
    pub prefix: bool,
    /// `postfix`: one operand, before the symbol.
    pub postfix: bool,
    pub func: String,
    /// `notation:N x " sym " y => body`: the operands' names and the body
    /// (`func` is then unused).
    pub body: Option<(String, String, crate::ast::Expr)>,
}

static INFIX: Mutex<Vec<Infix>> = Mutex::new(Vec::new());

/// Adds or replaces the infix operator `sym`.
pub fn register(sym: &str, prec: u32, right: bool, func: &str) {
    add(sym, prec, right, false, false, func)
}

/// Adds or replaces the postfix operator `sym`.
pub fn register_postfix(sym: &str, prec: u32, func: &str) {
    add(sym, prec, false, false, true, func)
}

/// Adds or replaces the prefix operator `sym`.
pub fn register_prefix(sym: &str, prec: u32, func: &str) {
    add(sym, prec, false, true, false, func)
}

fn add(sym: &str, prec: u32, right: bool, prefix: bool, postfix: bool, func: &str) {
    let mut v = INFIX.lock().unwrap();
    if let Some(i) = v
        .iter_mut()
        .find(|i| i.sym == sym && i.prefix == prefix && i.postfix == postfix)
    {
        i.prec = prec;
        i.right = right;
        i.func = func.to_string();
        i.body = None;
        return;
    }
    let sym: &'static str = Box::leak(sym.to_string().into_boxed_str());
    v.push(Infix {
        sym,
        prec,
        right,
        prefix,
        postfix,
        func: func.to_string(),
        body: None,
    });
}

/// Adds or replaces the infix notation `sym`: `x sym y` means `body` with
/// `x` and `y` bound to the operands.
pub fn register_notation(sym: &str, prec: u32, x: &str, y: &str, body: crate::ast::Expr) {
    add(sym, prec, false, false, false, "");
    let mut v = INFIX.lock().unwrap();
    if let Some(i) = v
        .iter_mut()
        .find(|i| i.sym == sym && !i.prefix && !i.postfix)
    {
        i.body = Some((x.to_string(), y.to_string(), body));
    }
}

/// The infix operator `sym`.
pub fn lookup(sym: &str) -> Option<Infix> {
    INFIX
        .lock()
        .unwrap()
        .iter()
        .find(|i| i.sym == sym && !i.prefix && !i.postfix)
        .cloned()
}

/// The postfix operator `sym`.
pub fn lookup_postfix(sym: &str) -> Option<Infix> {
    INFIX
        .lock()
        .unwrap()
        .iter()
        .find(|i| i.sym == sym && i.postfix)
        .cloned()
}

/// The prefix operator `sym`.
pub fn lookup_prefix(sym: &str) -> Option<Infix> {
    INFIX
        .lock()
        .unwrap()
        .iter()
        .find(|i| i.sym == sym && i.prefix)
        .cloned()
}

/// The longest operator that `rest` starts with.
/// Whether `cs` starts with the characters of `sym`.
pub fn chars_start_with(cs: &[char], sym: &str) -> bool {
    sym.chars().enumerate().all(|(k, c)| cs.get(k) == Some(&c))
}

/// The longest user operator at the start of `cs` (no allocation: the
/// lexer asks at every symbol).
pub fn longest_prefix_chars(cs: &[char]) -> Option<&'static str> {
    let first = *cs.first()?;
    INFIX
        .lock()
        .unwrap()
        .iter()
        .map(|i| i.sym)
        .filter(|s| s.starts_with(first) && chars_start_with(cs, s))
        .max_by_key(|s| s.chars().count())
}

pub fn longest_prefix(rest: &str) -> Option<&'static str> {
    INFIX
        .lock()
        .unwrap()
        .iter()
        .map(|i| i.sym)
        .filter(|s| rest.starts_with(*s))
        .max_by_key(|s| s.chars().count())
}

/// A macro: `macro "name" x:term : tactic => `(tactic| exact $x)`, or
/// `macro "dbl" x:term : term => `($x + $x)`.
#[derive(Clone, Debug)]
pub struct Macro {
    pub name: String,
    /// `tactic` or `term`.
    pub cat: String,
    /// Parameter names and kinds (`term`, `ident`, `num`, …; `lit` for a
    /// keyword).
    pub params: Vec<(String, String)>,
    /// A `term` parameter's precedence (`x:term:65`), else `None`.
    pub precs: Vec<Option<u32>>,
    /// The expansion, with `$x` for parameter `x`.
    pub body: Vec<crate::lexer::Token>,
}

static MACROS: Mutex<Vec<Macro>> = Mutex::new(Vec::new());

/// The keywords and parameter kinds of a macro: two macros of one name
/// and shape are the same macro.
fn shape(m: &Macro) -> Vec<String> {
    m.params
        .iter()
        .map(|(x, k)| {
            if k == "lit" {
                format!("\"{x}")
            } else {
                k.clone()
            }
        })
        .collect()
}

/// Adds the macro `m`, replacing one of the same name, category and shape.
/// Macros of one name with different shapes are alternatives
/// (`"sum" x:term` and `"sum" x:term "with" y:term`).
pub fn register_macro(m: Macro) {
    let mut v = MACROS.lock().unwrap();
    let sh = shape(&m);
    v.retain(|x| x.name != m.name || x.cat != m.cat || shape(x) != sh);
    v.push(m);
}

/// The alternatives named `name`, the longest first.
pub fn lookup_macros(name: &str, cat: &str) -> Vec<Macro> {
    let mut v: Vec<Macro> = MACROS
        .lock()
        .unwrap()
        .iter()
        .filter(|m| m.name == name && m.cat == cat)
        .cloned()
        .collect();
    v.sort_by_key(|m| std::cmp::Reverse(m.params.len()));
    v
}

/// One part of a `syntax` rule: keyword tokens, or a category (`term`,
/// `num`, `ident`, `str` or one from `declare_syntax_cat`).
#[derive(Clone, Debug, PartialEq)]
pub enum SynItem {
    Lit(Vec<String>),
    /// A category and the least precedence of what it accepts there
    /// (`arith:61`; 0 when not given).
    Cat(String, u32),
}

/// `syntax ITEMS : CAT`.
#[derive(Clone, Debug)]
pub struct SynRule {
    pub cat: String,
    /// `syntax:60 …` (the highest, 1024, when not given).
    pub prec: u32,
    pub items: Vec<SynItem>,
}

/// A parsed piece of syntax: the rule, its category arguments in order,
/// and the tokens it covers.
#[derive(Clone, Debug)]
pub struct SynNode {
    pub rule: usize,
    pub kids: Vec<SynKid>,
    pub toks: Vec<crate::lexer::Token>,
}

#[derive(Clone, Debug)]
pub enum SynKid {
    Node(SynNode),
    /// A `term`, `num`, `ident` or `str`: its tokens.
    Leaf(Vec<crate::lexer::Token>),
    /// In a `macro_rules` pattern: `$x`, or `$x:c` (only syntax of
    /// category `c`, or of the rule `syntax c : …`).
    Var(String, Option<String>),
}

/// `macro_rules | `(PATTERN) => `(BODY)`.
#[derive(Clone, Debug)]
pub struct SynMacro {
    pub pattern: SynNode,
    pub body: Vec<crate::lexer::Token>,
}

static CATS: Mutex<Vec<String>> = Mutex::new(Vec::new());
static SYN_RULES: Mutex<Vec<SynRule>> = Mutex::new(Vec::new());
static SYN_MACROS: Mutex<Vec<SynMacro>> = Mutex::new(Vec::new());

pub fn declare_cat(c: &str) {
    let mut v = CATS.lock().unwrap();
    if !v.iter().any(|x| x == c) {
        v.push(c.to_string());
    }
}

pub fn is_cat(c: &str) -> bool {
    matches!(c, "term" | "num" | "ident" | "str") || CATS.lock().unwrap().iter().any(|x| x == c)
}

pub fn add_syn_rule(r: SynRule) {
    SYN_RULES.lock().unwrap().push(r);
}

pub fn syn_rules() -> Vec<SynRule> {
    SYN_RULES.lock().unwrap().clone()
}

/// Whether a `term` rule starts with the keyword `w`.
pub fn starts_term_syntax(w: &str) -> bool {
    SYN_RULES
        .lock()
        .unwrap()
        .iter()
        .any(|r| r.cat == "term" && matches!(r.items.first(), Some(SynItem::Lit(ws)) if ws[0] == w))
}

pub fn add_syn_macro(m: SynMacro) {
    SYN_MACROS.lock().unwrap().push(m);
}

pub fn syn_macros() -> Vec<SynMacro> {
    SYN_MACROS.lock().unwrap().clone()
}

/// Matches `node` against `pat`, binding the pattern's variables.
pub fn syn_match(
    pat: &SynNode,
    node: &SynNode,
    out: &mut Vec<(String, Vec<crate::lexer::Token>)>,
) -> bool {
    if pat.rule == usize::MAX {
        if let [SynKid::Var(x, ann)] = &pat.kids[..] {
            let rules = SYN_RULES.lock().unwrap();
            let ok = match (ann, rules.get(node.rule)) {
                (None, _) => true,
                (Some(c), Some(r)) => {
                    &r.cat == c || matches!(&r.items[..], [SynItem::Cat(d, _)] if d == c)
                }
                (Some(_), None) => false,
            };
            if ok {
                out.push((x.clone(), node.toks.clone()));
            }
            return ok;
        }
    }
    if pat.rule != node.rule || pat.kids.len() != node.kids.len() {
        return false;
    }
    pat.kids.iter().zip(&node.kids).all(|(p, k)| match (p, k) {
        (SynKid::Var(..), SynKid::Node(n)) => {
            let var = SynNode {
                rule: usize::MAX,
                kids: vec![p.clone()],
                toks: vec![],
            };
            syn_match(&var, n, out)
        }
        (SynKid::Var(x, _), SynKid::Leaf(t)) => {
            out.push((x.clone(), t.clone()));
            true
        }
        (SynKid::Node(p), SynKid::Node(n)) => syn_match(p, n, out),
        (SynKid::Leaf(a), SynKid::Leaf(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.tok == y.tok)
        }
        _ => false,
    })
}
