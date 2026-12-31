//! The binary form of a cache entry: names, levels and terms each in a
//! table, every distinct subterm once (the printed `.core` form repeats
//! shared subterms and can be hundreds of times larger), integers as
//! varints. A node refers only to earlier nodes, so reading needs no
//! recursion; any malformed input reads as `None`.

use lee_core::bignum::BigNat;
use lee_core::expr::{Binder, BinderInfo, Kind, Mult};
use lee_core::{Expr, Level, Name};
use std::collections::HashMap;
use std::rc::Rc;

pub const MAGIC: &[u8] = b"LEEC\x01";

/// One cached declaration.
pub struct Entry {
    pub name: Name,
    pub theorem: bool,
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub value: Expr,
    pub runtime: Option<Expr>,
    pub unfold: Vec<Name>,
}

#[derive(Default)]
struct Writer {
    out: Vec<u8>,
    names: HashMap<Name, u64>,
    name_tab: Vec<u8>,
    nnames: u64,
    levels: HashMap<Level, u64>,
    level_tab: Vec<u8>,
    nlevels: u64,
    exprs: HashMap<Expr, u64>,
    expr_tab: Vec<u8>,
    nexprs: u64,
}

fn varint(out: &mut Vec<u8>, mut n: u64) {
    loop {
        let b = (n & 0x7f) as u8;
        n >>= 7;
        if n == 0 {
            out.push(b);
            return;
        }
        out.push(b | 0x80);
    }
}

fn bytes(out: &mut Vec<u8>, b: &[u8]) {
    varint(out, b.len() as u64);
    out.extend_from_slice(b);
}

impl Writer {
    fn name(&mut self, n: &Name) -> u64 {
        if let Some(&i) = self.names.get(n) {
            return i;
        }
        bytes(&mut self.name_tab, n.as_bytes());
        let i = self.nnames;
        self.nnames += 1;
        self.names.insert(n.clone(), i);
        i
    }

    fn level(&mut self, l: &Level) -> Option<u64> {
        if let Some(&i) = self.levels.get(l) {
            return Some(i);
        }
        let mut rec = Vec::new();
        match l {
            Level::Zero => rec.push(0),
            Level::Succ(a) => {
                let a = self.level(a)?;
                rec.push(1);
                varint(&mut rec, a);
            }
            Level::Max(a, b) | Level::IMax(a, b) => {
                let (a, b) = (self.level(a)?, self.level(b)?);
                rec.push(if matches!(l, Level::Max(..)) { 2 } else { 3 });
                varint(&mut rec, a);
                varint(&mut rec, b);
            }
            Level::Param(n) => {
                let n = self.name(n);
                rec.push(4);
                varint(&mut rec, n);
            }
            Level::MVar(_) => return None,
        }
        self.level_tab.extend_from_slice(&rec);
        let i = self.nlevels;
        self.nlevels += 1;
        self.levels.insert(l.clone(), i);
        Some(i)
    }

    fn binder(&mut self, rec: &mut Vec<u8>, b: &Binder) {
        let n = self.name(&b.name);
        varint(rec, n);
        let m = match b.mult {
            Mult::Zero => 0,
            Mult::One => 1,
            Mult::Many => 2,
        };
        let i = match b.info {
            BinderInfo::Default => 0,
            BinderInfo::Implicit => 1,
            BinderInfo::Instance => 2,
        };
        rec.push(m * 3 + i);
    }

    /// Post-order with an explicit stack (terms can be deep).
    fn expr(&mut self, root: &Expr) -> Option<u64> {
        let mut stack: Vec<(Expr, bool)> = vec![(root.clone(), false)];
        while let Some((e, ready)) = stack.pop() {
            if self.exprs.contains_key(&e) {
                continue;
            }
            let kids: Vec<&Expr> = match e.kind() {
                Kind::App(f, a) => vec![f, a],
                Kind::Lam(_, t, b) | Kind::Pi(_, t, b) => vec![t, b],
                Kind::Let(_, t, v, b) => vec![t, v, b],
                Kind::Proj(_, _, x) => vec![x],
                _ => vec![],
            };
            if !ready {
                stack.push((e.clone(), true));
                for k in kids.into_iter().rev() {
                    if !self.exprs.contains_key(k) {
                        stack.push((k.clone(), false));
                    }
                }
                continue;
            }
            let ix = |w: &Writer, k: &Expr| w.exprs[k];
            let mut rec = Vec::new();
            match e.kind() {
                Kind::BVar(i) => {
                    rec.push(0);
                    varint(&mut rec, *i as u64);
                }
                Kind::Sort(l) => {
                    let l = self.level(l)?;
                    rec.push(1);
                    varint(&mut rec, l);
                }
                Kind::Const(n, ls) => {
                    let n = self.name(n);
                    let mut li = Vec::new();
                    for l in ls.iter() {
                        li.push(self.level(l)?);
                    }
                    rec.push(2);
                    varint(&mut rec, n);
                    varint(&mut rec, li.len() as u64);
                    for l in li {
                        varint(&mut rec, l);
                    }
                }
                Kind::App(f, a) => {
                    rec.push(3);
                    varint(&mut rec, ix(self, f));
                    varint(&mut rec, ix(self, a));
                }
                Kind::Lam(b, t, body) | Kind::Pi(b, t, body) => {
                    rec.push(if matches!(e.kind(), Kind::Lam(..)) {
                        4
                    } else {
                        5
                    });
                    self.binder(&mut rec, b);
                    varint(&mut rec, ix(self, t));
                    varint(&mut rec, ix(self, body));
                }
                Kind::Let(n, t, v, body) => {
                    let n = self.name(n);
                    rec.push(6);
                    varint(&mut rec, n);
                    varint(&mut rec, ix(self, t));
                    varint(&mut rec, ix(self, v));
                    varint(&mut rec, ix(self, body));
                }
                Kind::Nat(n) => {
                    rec.push(7);
                    bytes(&mut rec, n.to_string().as_bytes());
                }
                Kind::Proj(s, i, x) => {
                    let s = self.name(s);
                    rec.push(8);
                    varint(&mut rec, s);
                    varint(&mut rec, *i as u64);
                    varint(&mut rec, ix(self, x));
                }
                Kind::FVar(_) | Kind::MVar(_) => return None,
            }
            self.expr_tab.extend_from_slice(&rec);
            let i = self.nexprs;
            self.nexprs += 1;
            self.exprs.insert(e, i);
        }
        self.exprs.get(root).copied()
    }
}

/// The entries' binary form; `None` if a term is not closed-and-final
/// (free or meta variables), which never happens for checked declarations.
pub fn encode(entries: &[Entry]) -> Option<Vec<u8>> {
    let mut w = Writer::default();
    let mut body = Vec::new();
    varint(&mut body, entries.len() as u64);
    for en in entries {
        let n = w.name(&en.name);
        varint(&mut body, n);
        body.push(en.theorem as u8 | (en.runtime.is_some() as u8) << 1);
        varint(&mut body, en.lparams.len() as u64);
        for p in &en.lparams {
            let p = w.name(p);
            varint(&mut body, p);
        }
        let t = w.expr(&en.ty)?;
        varint(&mut body, t);
        let v = w.expr(&en.value)?;
        varint(&mut body, v);
        if let Some(rt) = &en.runtime {
            let r = w.expr(rt)?;
            varint(&mut body, r);
        }
        varint(&mut body, en.unfold.len() as u64);
        for u in &en.unfold {
            let u = w.name(u);
            varint(&mut body, u);
        }
    }
    let mut out = MAGIC.to_vec();
    for (count, tab) in [
        (w.nnames, &w.name_tab),
        (w.nlevels, &w.level_tab),
        (w.nexprs, &w.expr_tab),
    ] {
        varint(&mut out, count);
        bytes(&mut out, tab);
    }
    out.extend_from_slice(&body);
    w.out = out;
    Some(w.out)
}

struct Reader<'a> {
    b: &'a [u8],
    i: usize,
}

impl Reader<'_> {
    fn byte(&mut self) -> Option<u8> {
        let x = *self.b.get(self.i)?;
        self.i += 1;
        Some(x)
    }
    fn varint(&mut self) -> Option<u64> {
        let mut n = 0u64;
        for shift in (0..64).step_by(7) {
            let b = self.byte()?;
            n |= ((b & 0x7f) as u64).checked_shl(shift)?;
            if b & 0x80 == 0 {
                return Some(n);
            }
        }
        None
    }
    fn usize(&mut self) -> Option<usize> {
        usize::try_from(self.varint()?).ok()
    }
    fn bytes(&mut self) -> Option<&[u8]> {
        let n = self.usize()?;
        let end = self.i.checked_add(n)?;
        let s = self.b.get(self.i..end)?;
        self.i = end;
        Some(s)
    }
    fn index<'t, T>(&mut self, tab: &'t [T]) -> Option<&'t T> {
        tab.get(self.usize()?)
    }
}

pub fn decode(b: &[u8]) -> Option<Vec<Entry>> {
    let rest = b.strip_prefix(MAGIC)?;
    let mut r = Reader { b: rest, i: 0 };
    // Names.
    let nn = r.usize()?;
    let tab = r.bytes()?;
    let mut t = Reader { b: tab, i: 0 };
    let mut names: Vec<Name> = Vec::with_capacity(nn.min(tab.len()));
    for _ in 0..nn {
        names.push(std::str::from_utf8(t.bytes()?).ok()?.into());
    }
    if t.i != tab.len() {
        return None;
    }
    // Levels.
    let nl = r.usize()?;
    let tab = r.bytes()?;
    let mut t = Reader { b: tab, i: 0 };
    let mut levels: Vec<Level> = Vec::with_capacity(nl.min(tab.len()));
    for _ in 0..nl {
        let l = match t.byte()? {
            0 => Level::Zero,
            1 => Level::Succ(Rc::new(t.index(&levels)?.clone())),
            k @ (2 | 3) => {
                let a = Rc::new(t.index(&levels)?.clone());
                let b = Rc::new(t.index(&levels)?.clone());
                if k == 2 {
                    Level::Max(a, b)
                } else {
                    Level::IMax(a, b)
                }
            }
            4 => Level::Param(t.index(&names)?.clone()),
            _ => return None,
        };
        levels.push(l);
    }
    if t.i != tab.len() {
        return None;
    }
    // Terms.
    let ne = r.usize()?;
    let tab = r.bytes()?;
    let mut t = Reader { b: tab, i: 0 };
    let mut exprs: Vec<Expr> = Vec::with_capacity(ne.min(tab.len()));
    for _ in 0..ne {
        let e = match t.byte()? {
            0 => Expr::bvar(u32::try_from(t.varint()?).ok()?),
            1 => Expr::sort(t.index(&levels)?.clone()),
            2 => {
                let n = t.index(&names)?.clone();
                let k = t.usize()?;
                let mut ls = Vec::with_capacity(k.min(levels.len()));
                for _ in 0..k {
                    ls.push(t.index(&levels)?.clone());
                }
                Expr::cnst(n, ls)
            }
            3 => {
                let f = t.index(&exprs)?.clone();
                Expr::app(f, t.index(&exprs)?.clone())
            }
            k @ (4 | 5) => {
                let name = t.index(&names)?.clone();
                let mi = t.byte()?;
                let mult = match mi / 3 {
                    0 => Mult::Zero,
                    1 => Mult::One,
                    2 => Mult::Many,
                    _ => return None,
                };
                let info = match mi % 3 {
                    0 => BinderInfo::Default,
                    1 => BinderInfo::Implicit,
                    _ => BinderInfo::Instance,
                };
                let b = Binder { name, mult, info };
                let ty = t.index(&exprs)?.clone();
                let body = t.index(&exprs)?.clone();
                if k == 4 {
                    Expr::lam(b, ty, body)
                } else {
                    Expr::pi(b, ty, body)
                }
            }
            6 => {
                let n = t.index(&names)?.clone();
                let ty = t.index(&exprs)?.clone();
                let v = t.index(&exprs)?.clone();
                Expr::let_(n, ty, v, t.index(&exprs)?.clone())
            }
            7 => Expr::nat(BigNat::parse(std::str::from_utf8(t.bytes()?).ok()?)?),
            8 => {
                let s = t.index(&names)?.clone();
                let i = u32::try_from(t.varint()?).ok()?;
                Expr::proj(s, i, t.index(&exprs)?.clone())
            }
            _ => return None,
        };
        exprs.push(e);
    }
    if t.i != tab.len() {
        return None;
    }
    // Entries.
    let k = r.usize()?;
    let mut out = Vec::new();
    for _ in 0..k {
        let name = r.index(&names)?.clone();
        let flags = r.byte()?;
        if flags > 3 {
            return None;
        }
        let np = r.usize()?;
        let mut lparams = Vec::new();
        for _ in 0..np {
            lparams.push(r.index(&names)?.clone());
        }
        let ty = r.index(&exprs)?.clone();
        let value = r.index(&exprs)?.clone();
        let runtime = if flags & 2 != 0 {
            Some(r.index(&exprs)?.clone())
        } else {
            None
        };
        let nu = r.usize()?;
        let mut unfold = Vec::new();
        for _ in 0..nu {
            unfold.push(r.index(&names)?.clone());
        }
        out.push(Entry {
            name,
            theorem: flags & 1 != 0,
            lparams,
            ty,
            value,
            runtime,
            unfold,
        });
    }
    if r.i != rest.len() {
        return None;
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> Entry {
        let u: Name = "u".into();
        let lu = Level::Param(u.clone());
        let ty = Expr::sort(Level::succ(lu.clone()));
        let shared = Expr::app(Expr::cnst("List".into(), vec![lu.clone()]), Expr::bvar(0));
        let mut b = Binder::new("x");
        b.info = BinderInfo::Implicit;
        b.mult = Mult::Zero;
        let value = Expr::lam(
            b,
            ty.clone(),
            Expr::app(
                Expr::app(Expr::cnst("f".into(), vec![]), shared.clone()),
                Expr::let_(
                    "y".into(),
                    shared.clone(),
                    Expr::nat(BigNat::parse("123456789012345678901234567890").unwrap()),
                    Expr::proj("Prod".into(), 1, shared),
                ),
            ),
        );
        Entry {
            name: "A.b".into(),
            theorem: false,
            lparams: vec![u],
            ty: Expr::pi(Binder::new("x"), ty.clone(), ty),
            value: value.clone(),
            runtime: Some(value),
            unfold: vec!["List.append".into()],
        }
    }

    #[test]
    fn round_trip() {
        let e = sample();
        let b = encode(std::slice::from_ref(&e)).unwrap();
        let d = decode(&b).unwrap();
        assert_eq!(d.len(), 1);
        let d = &d[0];
        assert_eq!(d.name, e.name);
        assert!(!d.theorem);
        assert_eq!(d.lparams, e.lparams);
        assert!(d.ty == e.ty && d.value == e.value);
        assert!(d.runtime.as_ref() == e.runtime.as_ref());
        assert_eq!(d.unfold, e.unfold);
    }

    #[test]
    fn garbage_reads_as_none() {
        let b = encode(&[sample()]).unwrap();
        for n in 0..b.len() {
            assert!(decode(&b[..n]).is_none(), "prefix {n}");
        }
        let mut extra = b.clone();
        extra.push(0);
        assert!(decode(&extra).is_none());
        // Flipping any byte never panics.
        for i in 0..b.len() {
            let mut c = b.clone();
            c[i] ^= 0xff;
            let _ = decode(&c);
        }
        assert!(decode(b"LEEC\x01\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff").is_none());
    }

    #[test]
    fn open_terms_are_not_encoded() {
        let mut e = sample();
        e.value = Expr::fvar(3);
        assert!(encode(&[e]).is_none());
    }
}
