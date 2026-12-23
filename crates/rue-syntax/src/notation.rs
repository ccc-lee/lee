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
    pub func: String,
}

static INFIX: Mutex<Vec<Infix>> = Mutex::new(Vec::new());

/// Adds or replaces the operator `sym`.
pub fn register(sym: &str, prec: u32, right: bool, func: &str) {
    let mut v = INFIX.lock().unwrap();
    if let Some(i) = v.iter_mut().find(|i| i.sym == sym) {
        i.prec = prec;
        i.right = right;
        i.func = func.to_string();
        return;
    }
    let sym: &'static str = Box::leak(sym.to_string().into_boxed_str());
    v.push(Infix {
        sym,
        prec,
        right,
        func: func.to_string(),
    });
}

pub fn lookup(sym: &str) -> Option<Infix> {
    INFIX.lock().unwrap().iter().find(|i| i.sym == sym).cloned()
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
