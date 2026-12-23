//! Runtime values.

use rue_core::bignum::BigNat;
use std::rc::Rc;

#[derive(Clone)]
pub enum Value {
    /// A type, a proof, or an unused argument.
    Erased,
    Nat(u64),
    Big(Rc<BigNat>),
    /// A constructor without fields.
    Tag(u32),
    Ctor(Rc<CtorVal>),
    Closure(Rc<Closure>),
    /// A function applied to too few arguments.
    Pap(Rc<Pap>),
    /// `Array.mk xs`, stored as a vector: updated in place when unshared.
    Array(Rc<Vec<Value>>),
    /// `String.mk cs`, stored as UTF-8.
    Str(Rc<String>),
}

pub struct CtorVal {
    pub tag: u32,
    pub fields: Vec<Value>,
}

pub struct Closure {
    pub code: u32,
    pub env: Vec<Value>,
}

pub struct Pap {
    pub f: Value,
    pub args: Vec<Value>,
}

/// Long lists would otherwise be freed recursively and overflow the stack.
impl Drop for CtorVal {
    fn drop(&mut self) {
        let mut stack = std::mem::take(&mut self.fields);
        while let Some(v) = stack.pop() {
            if let Value::Ctor(rc) = v {
                if let Ok(mut c) = Rc::try_unwrap(rc) {
                    stack.append(&mut c.fields);
                }
            }
        }
    }
}

impl Value {
    pub fn nat(n: BigNat) -> Value {
        match n.to_u64() {
            Some(k) => Value::Nat(k),
            None => Value::Big(Rc::new(n)),
        }
    }

    pub fn ctor(tag: u32, fields: Vec<Value>) -> Value {
        if fields.is_empty() {
            Value::Tag(tag)
        } else {
            Value::Ctor(Rc::new(CtorVal { tag, fields }))
        }
    }

    pub fn bool(b: bool) -> Value {
        Value::Tag(b as u32)
    }

    pub fn to_big(&self) -> Option<BigNat> {
        match self {
            Value::Nat(n) => Some(BigNat::from_u64(*n)),
            Value::Big(b) => Some((**b).clone()),
            _ => None,
        }
    }

    /// The constructor index and fields, viewing numbers as `zero`/`succ`.
    pub fn view(&self) -> Option<(u32, Vec<Value>)> {
        match self {
            Value::Tag(t) => Some((*t, vec![])),
            Value::Ctor(c) => Some((c.tag, c.fields.clone())),
            Value::Nat(0) => Some((0, vec![])),
            Value::Nat(n) => Some((1, vec![Value::Nat(n - 1)])),
            Value::Big(b) => Some((1, vec![Value::nat(b.sub(&BigNat::from_u64(1)))])),
            Value::Array(a) => Some((0, vec![Value::list(a.to_vec())])),
            Value::Str(st) => Some((0, vec![Value::char_list(st)])),
            _ => None,
        }
    }

    /// `String.mk (data : List Char)` with `Char.mk (val : Nat)`.
    pub fn to_string_value(&self) -> Option<String> {
        if let Value::Str(s) = self {
            return Some(s.to_string());
        }
        let (_, f) = self.view()?;
        let mut out = String::new();
        let mut cur = f.first()?.clone();
        loop {
            match cur.view()? {
                (0, _) => return Some(out),
                (1, cf) if cf.len() == 2 => {
                    let (_, ch) = cf[0].view()?;
                    let Value::Nat(code) = ch.first()? else {
                        return None;
                    };
                    out.push(char::from_u32(*code as u32).unwrap_or('\u{fffd}'));
                    cur = cf[1].clone();
                }
                _ => return None,
            }
        }
    }

    /// The elements of a list value.
    pub fn list_items(&self) -> Option<Vec<Value>> {
        let mut out = Vec::new();
        let mut cur = self.clone();
        loop {
            match cur.view()? {
                (0, _) => return Some(out),
                (1, mut f) if f.len() == 2 => {
                    let tail = f.pop().unwrap();
                    out.push(f.pop().unwrap());
                    cur = tail;
                }
                _ => return None,
            }
        }
    }

    /// An array: `Value::Array`, or `Array.mk xs` built as a constructor.
    pub fn into_array(self) -> Option<Rc<Vec<Value>>> {
        match self {
            Value::Array(a) => Some(a),
            v => {
                let (0, f) = v.view()? else { return None };
                Some(Rc::new(f.first()?.list_items()?))
            }
        }
    }

    pub fn string(s: &str) -> Value {
        Value::Str(Rc::new(s.to_string()))
    }

    /// The characters of `s` as a `List Char` value.
    pub fn char_list(s: &str) -> Value {
        let mut l = Value::Tag(0);
        for c in s.chars().rev() {
            let ch = Value::ctor(0, vec![Value::Nat(c as u64)]);
            l = Value::ctor(1, vec![ch, l]);
        }
        l
    }

    /// A `Char` value as a Rust char.
    pub fn to_char(&self) -> Option<char> {
        let (_, f) = self.view()?;
        match f.first()? {
            Value::Nat(n) => char::from_u32(*n as u32),
            _ => None,
        }
    }

    pub fn list(items: Vec<Value>) -> Value {
        let mut l = Value::Tag(0);
        for v in items.into_iter().rev() {
            l = Value::ctor(1, vec![v, l]);
        }
        l
    }
}
