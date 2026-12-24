//! Arbitrary-precision natural numbers for `Nat` literals.
//!
//! Part of the trusted base: the kernel computes `Nat.add` and friends on
//! literals with these functions, so each must agree with its definition in
//! the prelude on every input. `tests` compares them against the prelude's
//! definitions evaluated without acceleration.

use std::cmp::Ordering;
use std::fmt;

/// A natural number, as little-endian base-2³² limbs with no trailing zero limb.
#[derive(Clone, PartialEq, Eq, Hash, Default)]
pub struct BigNat {
    limbs: Vec<u32>,
}

impl BigNat {
    pub fn zero() -> Self {
        BigNat { limbs: Vec::new() }
    }

    pub fn from_u64(n: u64) -> Self {
        let mut b = BigNat {
            limbs: vec![n as u32, (n >> 32) as u32],
        };
        b.trim();
        b
    }

    /// The number modulo 2⁶⁴.
    pub fn low_u64(&self) -> u64 {
        let l = |i: usize| self.limbs.get(i).copied().unwrap_or(0) as u64;
        l(0) | (l(1) << 32)
    }

    pub fn to_u64(&self) -> Option<u64> {
        match self.limbs.len() {
            0 => Some(0),
            1 => Some(self.limbs[0] as u64),
            2 => Some(self.limbs[0] as u64 | ((self.limbs[1] as u64) << 32)),
            _ => None,
        }
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    /// Number of significant bits.
    pub fn bits(&self) -> u64 {
        match self.limbs.last() {
            None => 0,
            Some(&top) => (self.limbs.len() as u64 - 1) * 32 + (32 - top.leading_zeros() as u64),
        }
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        if s.is_empty() || !s.bytes().all(|c| c.is_ascii_digit()) {
            return None;
        }
        let mut r = BigNat::zero();
        for chunk in s.as_bytes().chunks(9) {
            let mut v: u32 = 0;
            for &c in chunk {
                v = v * 10 + (c - b'0') as u32;
            }
            r = r
                .mul_small(10u32.pow(chunk.len() as u32))
                .add(&BigNat::from_u64(v as u64));
        }
        Some(r)
    }

    fn mul_small(&self, m: u32) -> Self {
        let mut out = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry: u64 = 0;
        for &l in &self.limbs {
            let v = l as u64 * m as u64 + carry;
            out.push(v as u32);
            carry = v >> 32;
        }
        out.push(carry as u32);
        let mut r = BigNat { limbs: out };
        r.trim();
        r
    }

    /// Divides by a small number, returning quotient and remainder.
    fn divmod_small(&self, d: u32) -> (Self, u32) {
        assert!(d != 0);
        let mut out = vec![0u32; self.limbs.len()];
        let mut rem: u64 = 0;
        for i in (0..self.limbs.len()).rev() {
            let cur = (rem << 32) | self.limbs[i] as u64;
            out[i] = (cur / d as u64) as u32;
            rem = cur % d as u64;
        }
        let mut q = BigNat { limbs: out };
        q.trim();
        (q, rem as u32)
    }

    pub fn add(&self, o: &Self) -> Self {
        let n = self.limbs.len().max(o.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let a = *self.limbs.get(i).unwrap_or(&0) as u64;
            let b = *o.limbs.get(i).unwrap_or(&0) as u64;
            let v = a + b + carry;
            out.push(v as u32);
            carry = v >> 32;
        }
        out.push(carry as u32);
        let mut r = BigNat { limbs: out };
        r.trim();
        r
    }

    fn limbwise(&self, o: &Self, f: impl Fn(u32, u32) -> u32) -> Self {
        let n = self.limbs.len().max(o.limbs.len());
        let mut r = BigNat {
            limbs: (0..n)
                .map(|i| {
                    f(
                        *self.limbs.get(i).unwrap_or(&0),
                        *o.limbs.get(i).unwrap_or(&0),
                    )
                })
                .collect(),
        };
        r.trim();
        r
    }

    pub fn and(&self, o: &Self) -> Self {
        self.limbwise(o, |a, b| a & b)
    }

    pub fn or(&self, o: &Self) -> Self {
        self.limbwise(o, |a, b| a | b)
    }

    pub fn xor(&self, o: &Self) -> Self {
        self.limbwise(o, |a, b| a ^ b)
    }

    /// `self * 2^k`
    pub fn shl(&self, k: u64) -> Self {
        if self.is_zero() {
            return BigNat::zero();
        }
        let (w, b) = ((k / 32) as usize, (k % 32) as u32);
        let mut out = vec![0u32; w];
        let mut carry = 0u32;
        for &l in &self.limbs {
            out.push((l << b) | carry);
            carry = if b == 0 { 0 } else { l >> (32 - b) };
        }
        out.push(carry);
        let mut r = BigNat { limbs: out };
        r.trim();
        r
    }

    /// `self / 2^k`
    pub fn shr(&self, k: u64) -> Self {
        let w = (k / 32) as usize;
        if w >= self.limbs.len() {
            return BigNat::zero();
        }
        let b = (k % 32) as u32;
        let src = &self.limbs[w..];
        let mut out = Vec::with_capacity(src.len());
        for i in 0..src.len() {
            let lo = src[i] >> b;
            let hi = if b == 0 {
                0
            } else {
                src.get(i + 1).map_or(0, |h| h << (32 - b))
            };
            out.push(lo | hi);
        }
        let mut r = BigNat { limbs: out };
        r.trim();
        r
    }

    /// Truncated subtraction: `a - b = 0` when `b > a`, as `Nat.sub`.
    pub fn sub(&self, o: &Self) -> Self {
        if self.cmp(o) != Ordering::Greater {
            return BigNat::zero();
        }
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow = 0i64;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as i64;
            let b = *o.limbs.get(i).unwrap_or(&0) as i64;
            let mut v = a - b - borrow;
            if v < 0 {
                v += 1 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(v as u32);
        }
        let mut r = BigNat { limbs: out };
        r.trim();
        r
    }

    pub fn mul(&self, o: &Self) -> Self {
        if self.is_zero() || o.is_zero() {
            return BigNat::zero();
        }
        let mut out = vec![0u32; self.limbs.len() + o.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in o.limbs.iter().enumerate() {
                let v = out[i + j] as u64 + a as u64 * b as u64 + carry;
                out[i + j] = v as u32;
                carry = v >> 32;
            }
            let mut k = i + o.limbs.len();
            while carry != 0 {
                let v = out[k] as u64 + carry;
                out[k] = v as u32;
                carry = v >> 32;
                k += 1;
            }
        }
        let mut r = BigNat { limbs: out };
        r.trim();
        r
    }

    fn shl1(&self) -> Self {
        let mut out = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry = 0u32;
        for &l in &self.limbs {
            out.push((l << 1) | carry);
            carry = l >> 31;
        }
        out.push(carry);
        let mut r = BigNat { limbs: out };
        r.trim();
        r
    }

    fn bit(&self, i: u64) -> bool {
        let limb = (i / 32) as usize;
        limb < self.limbs.len() && (self.limbs[limb] >> (i % 32)) & 1 == 1
    }

    /// Quotient and remainder; division by zero gives `(0, self)`, as
    /// `Nat.div` and `Nat.mod`.
    pub fn divmod(&self, d: &Self) -> (Self, Self) {
        if d.is_zero() {
            return (BigNat::zero(), self.clone());
        }
        if d.limbs.len() == 1 {
            let (q, r) = self.divmod_small(d.limbs[0]);
            return (q, BigNat::from_u64(r as u64));
        }
        // Binary long division: slow but simple, and only used on large divisors.
        let mut q = vec![0u32; self.limbs.len()];
        let mut r = BigNat::zero();
        for i in (0..self.bits()).rev() {
            r = r.shl1();
            if self.bit(i) {
                r = r.add(&BigNat::from_u64(1));
            }
            if r.cmp(d) != Ordering::Less {
                r = r.sub(d);
                q[(i / 32) as usize] |= 1 << (i % 32);
            }
        }
        let mut q = BigNat { limbs: q };
        q.trim();
        (q, r)
    }

    /// `self ^ e`, or `None` when the result would exceed `max_bits` bits.
    pub fn pow(&self, e: &Self, max_bits: u64) -> Option<Self> {
        let mut result = BigNat::from_u64(1);
        if e.is_zero() {
            return Some(result);
        }
        if self.is_zero() || *self == BigNat::from_u64(1) {
            return Some(self.clone());
        }
        let e = e.to_u64()?;
        // bits(self^e) >= (bits(self) - 1) * e + 1
        if (self.bits() - 1).checked_mul(e)? >= max_bits {
            return None;
        }
        let mut base = self.clone();
        let mut e = e;
        while e > 0 {
            if e & 1 == 1 {
                result = result.mul(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base);
            }
            if result.bits() > max_bits {
                return None;
            }
        }
        Some(result)
    }
}

impl PartialOrd for BigNat {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl Ord for BigNat {
    fn cmp(&self, o: &Self) -> Ordering {
        self.limbs
            .len()
            .cmp(&o.limbs.len())
            .then_with(|| self.limbs.iter().rev().cmp(o.limbs.iter().rev()))
    }
}

impl fmt::Display for BigNat {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        let mut parts = Vec::new();
        let mut cur = self.clone();
        while !cur.is_zero() {
            let (q, r) = cur.divmod_small(1_000_000_000);
            parts.push(r);
            cur = q;
        }
        write!(f, "{}", parts.pop().unwrap())?;
        for p in parts.iter().rev() {
            write!(f, "{p:09}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for BigNat {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{self}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(s: &str) -> BigNat {
        BigNat::parse(s).unwrap()
    }

    #[test]
    fn roundtrip() {
        for s in [
            "0",
            "1",
            "4294967295",
            "4294967296",
            "123456789012345678901234567890",
        ] {
            assert_eq!(n(s).to_string(), s);
        }
    }

    #[test]
    fn arithmetic_matches_u128() {
        let vals: [u128; 9] = [
            0,
            1,
            2,
            7,
            4294967295,
            4294967296,
            1 << 40,
            18446744073709551615,
            98765432123456789,
        ];
        for &a in &vals {
            for &b in &vals {
                let (ba, bb) = (n(&a.to_string()), n(&b.to_string()));
                assert_eq!(ba.add(&bb).to_string(), (a + b).to_string());
                assert_eq!(ba.sub(&bb).to_string(), a.saturating_sub(b).to_string());
                if let Some(p) = a.checked_mul(b) {
                    assert_eq!(ba.mul(&bb).to_string(), p.to_string());
                }
                let (q, r) = ba.divmod(&bb);
                if b == 0 {
                    assert_eq!((q.to_string(), r.to_string()), ("0".into(), a.to_string()));
                } else {
                    assert_eq!(
                        (q.to_string(), r.to_string()),
                        ((a / b).to_string(), (a % b).to_string())
                    );
                }
                assert_eq!(ba.cmp(&bb), a.cmp(&b));
            }
        }
    }

    #[test]
    fn big_division() {
        let a = n("340282366920938463463374607431768211455"); // 2^128 - 1
        let b = n("18446744073709551617"); // 2^64 + 1
        let (q, r) = a.divmod(&b);
        assert_eq!(q.to_string(), "18446744073709551615");
        assert_eq!(r.to_string(), "0");
    }

    #[test]
    fn power() {
        assert_eq!(
            n("2").pow(&n("100"), 1 << 20).unwrap().to_string(),
            "1267650600228229401496703205376"
        );
        assert!(n("2").pow(&n("100"), 64).is_none());
        assert_eq!(n("0").pow(&n("0"), 8).unwrap().to_string(), "1");
    }
}
