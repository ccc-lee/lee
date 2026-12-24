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
