// SPDX-License-Identifier: LGPL-2.1-or-later
// Copyright (c) Institut National de Recherche en Informatique et en Automatique
// (INRIA): the CompCert 3.17 sources this file is ported from.
// Copyright (c) 2026 Meta Platforms, Inc. and affiliates: the Rust port.
//
// MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file is a Rust port
// of the integer semantics used by `lib/Camlcoq.ml` (`pos_of_string`; Coq's
// BinInt semantics, not its code) of CompCert 3.17, written for
// csyntax2sexp-rs and changed since 2026-11-23 (the date of each change: the
// version history of the development repository). It is distributed solely
// under LGPL-2.1-or-later (the GNU Lesser General Public License, version 2.1
// or, at your option, any later version); the INRIA Non-Commercial License
// Agreement named in CompCert's original notices does not apply.

//! Minimal signed big integer (sign + little-endian u64 magnitude).
//! Needed for Coq `Z` values and for canonical identifier encodings
//! (`Camlcoq.pos_of_string`), which exceed 64 bits for long names.
//! Ported from the semantics of Coq's BinInt (LGPL), not from its code.

use std::cmp::Ordering;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BigInt {
    pub neg: bool,
    pub mag: Vec<u64>, // little-endian, no trailing zeros; empty = 0
    pub neg_is_zero: bool,
}

fn norm(mut mag: Vec<u64>) -> Vec<u64> {
    while mag.last() == Some(&0) {
        mag.pop();
    }
    mag
}

impl BigInt {
    pub fn zero() -> Self {
        BigInt { neg: false, mag: vec![], neg_is_zero: false }
    }
    pub fn one() -> Self {
        Self::from_i128(1)
    }
    pub fn from_i128(mut v: i128) -> Self {
        let neg = v < 0;
        if neg {
            v = v.wrapping_neg();
        }
        let mut mag = Vec::new();
        let mut u = v as u128;
        while u > 0 {
            mag.push(u as u64);
            u >>= 64;
        }
        BigInt { neg: neg && !mag.is_empty(), mag, neg_is_zero: false }
    }
    pub fn from_u128(v: u128) -> Self {
        let mut mag = Vec::new();
        let mut u = v;
        while u > 0 {
            mag.push(u as u64);
            u >>= 64;
        }
        BigInt { neg: false, mag, neg_is_zero: false }
    }
    pub fn is_zero(&self) -> bool {
        self.mag.is_empty()
    }
    pub fn is_one(&self) -> bool {
        self.mag.len() == 1 && self.mag[0] == 1 && !self.neg
    }
    pub fn signum(&self) -> i32 {
        if self.is_zero() {
            0
        } else if self.neg {
            -1
        } else {
            1
        }
    }
    fn cmp_mag(a: &[u64], b: &[u64]) -> Ordering {
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        for i in (0..a.len()).rev() {
            if a[i] != b[i] {
                return a[i].cmp(&b[i]);
            }
        }
        Ordering::Equal
    }
    fn add_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut out = Vec::with_capacity(a.len().max(b.len()) + 1);
        let mut carry = 0u128;
        for i in 0..a.len().max(b.len()) {
            let s = *a.get(i).unwrap_or(&0) as u128 + *b.get(i).unwrap_or(&0) as u128 + carry;
            out.push(s as u64);
            carry = s >> 64;
        }
        if carry > 0 {
            out.push(carry as u64);
        }
        norm(out)
    }
    fn sub_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
        // assumes |a| >= |b|
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0i128;
        for i in 0..a.len() {
            let mut d = a[i] as i128 - *b.get(i).unwrap_or(&0) as i128 - borrow;
            if d < 0 {
                d += 1i128 << 64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u64);
        }
        norm(out)
    }
    pub fn negated(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            BigInt { neg: !self.neg, mag: self.mag.clone(), neg_is_zero: false }
        }
    }
    pub fn add(&self, o: &Self) -> Self {
        if self.neg == o.neg {
            let mag = Self::add_mag(&self.mag, &o.mag);
            BigInt { neg: self.neg && !mag.is_empty(), mag, neg_is_zero: false }
        } else {
            match Self::cmp_mag(&self.mag, &o.mag) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => BigInt { neg: self.neg, mag: Self::sub_mag(&self.mag, &o.mag), neg_is_zero: false },
                Ordering::Less => BigInt { neg: o.neg, mag: Self::sub_mag(&o.mag, &self.mag), neg_is_zero: false },
            }
        }
    }
    pub fn sub(&self, o: &Self) -> Self {
        self.add(&o.negated())
    }
    pub fn mul(&self, o: &Self) -> Self {
        if self.is_zero() || o.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u64; self.mag.len() + o.mag.len()];
        for (i, &a) in self.mag.iter().enumerate() {
            let mut carry = 0u128;
            for (j, &b) in o.mag.iter().enumerate() {
                let s = out[i + j] as u128 + a as u128 * b as u128 + carry;
                out[i + j] = s as u64;
                carry = s >> 64;
            }
            let mut k = i + o.mag.len();
            while carry > 0 {
                let s = out[k] as u128 + carry;
                out[k] = s as u64;
                carry = s >> 64;
                k += 1;
            }
        }
        BigInt { neg: self.neg != o.neg, mag: norm(out), neg_is_zero: false }
    }
    /// Truncating division (C semantics), with remainder.
    pub fn divmod_trunc(&self, o: &Self) -> (Self, Self) {
        assert!(!o.is_zero(), "division by zero");
        if Self::cmp_mag(&self.mag, &o.mag) == Ordering::Less {
            return (Self::zero(), self.clone());
        }
        // Binary long division (simple, values here are small).
        let bits = self.bit_len();
        let mut quot = vec![0u64; self.mag.len()];
        let mut rem: Vec<u64> = Vec::new();
        for i in (0..bits).rev() {
            // rem = rem*2 + bit i of self
            let mut carry = self.test_bit(i) as u64;
            for limb in rem.iter_mut() {
                let nc = *limb >> 63;
                *limb = (*limb << 1) | carry;
                carry = nc;
            }
            if carry > 0 {
                rem.push(carry);
            }
            if Self::cmp_mag(&rem, &o.mag) != Ordering::Less {
                rem = Self::sub_mag(&rem, &o.mag);
                quot[i / 64] |= 1u64 << (i % 64);
            }
        }
        let q = BigInt { neg: self.neg != o.neg, mag: norm(quot), neg_is_zero: false };
        let r = BigInt { neg: self.neg, mag: norm(rem), neg_is_zero: false };
        let q = if q.is_zero() { Self::zero() } else { q };
        let r = if r.is_zero() { Self::zero() } else { r };
        (q, r)
    }
    pub fn bit_len(&self) -> usize {
        match self.mag.last() {
            None => 0,
            Some(&top) => (self.mag.len() - 1) * 64 + (64 - top.leading_zeros() as usize),
        }
    }
    pub fn test_bit(&self, i: usize) -> bool {
        self.mag.get(i / 64).map(|l| (l >> (i % 64)) & 1 == 1).unwrap_or(false)
    }
    /// `append_bits_pos nbits n p` of Camlcoq: `p * 2^nbits + (n mod 2^nbits)`.
    pub fn append_bits(&self, nbits: u32, n: u64) -> Self {
        self.shl(nbits).add(&Self::from_u128((n as u128) & ((1u128 << nbits) - 1)))
    }
    fn mul_small_pow2_1(&self) -> Self {
        // *2
        let mut out = Vec::with_capacity(self.mag.len() + 1);
        let mut carry = 0u64;
        for &l in &self.mag {
            out.push((l << 1) | carry);
            carry = l >> 63;
        }
        if carry > 0 {
            out.push(carry);
        }
        BigInt { neg: self.neg, mag: norm(out), neg_is_zero: false }
    }
    pub fn shl(&self, n: u32) -> Self {
        let mut r = self.clone();
        for _ in 0..n {
            r = r.mul_small_pow2_1();
        }
        r
    }
    pub fn to_u128(&self) -> Option<u128> {
        if self.neg || self.mag.len() > 2 {
            return None;
        }
        let lo = *self.mag.first().unwrap_or(&0) as u128;
        let hi = *self.mag.get(1).unwrap_or(&0) as u128;
        Some(lo | (hi << 64))
    }
    pub fn to_i128(&self) -> Option<i128> {
        if self.mag.len() > 2 {
            return None;
        }
        let lo = *self.mag.first().unwrap_or(&0) as u128;
        let hi = *self.mag.get(1).unwrap_or(&0) as u128;
        let u = lo | (hi << 64);
        if self.neg {
            if u <= (i128::MAX as u128) + 1 {
                Some((u as i128).wrapping_neg())
            } else {
                None
            }
        } else if u <= i128::MAX as u128 {
            Some(u as i128)
        } else {
            None
        }
    }
    pub fn to_u64(&self) -> Option<u64> {
        if self.neg || self.mag.len() > 1 {
            None
        } else {
            Some(*self.mag.first().unwrap_or(&0))
        }
    }
    pub fn parse_decimal(s: &str) -> Option<Self> {
        let (neg, digits) = match s.strip_prefix('-') {
            Some(r) => (true, r),
            None => (false, s.strip_prefix('+').unwrap_or(s)),
        };
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let mut r = Self::zero();
        for b in digits.bytes() {
            r = r.mul(&Self::from_i128(10)).add(&Self::from_i128((b - b'0') as i128));
        }
        Some(if neg { r.negated() } else { r })
    }
    pub fn to_decimal(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut mag = self.mag.clone();
        let mut digits = Vec::new();
        while !mag.is_empty() {
            // divide by 10^9
            let mut rem = 0u128;
            for i in (0..mag.len()).rev() {
                let cur = (rem << 64) | mag[i] as u128;
                mag[i] = (cur / 1_000_000_000u128) as u64;
                rem = cur % 1_000_000_000u128;
            }
            digits.push(rem as u32);
            while mag.last() == Some(&0) {
                mag.pop();
            }
        }
        let mut s = if self.neg { "-".to_string() } else { String::new() };
        for (i, d) in digits.iter().rev().enumerate() {
            if i == 0 {
                s.push_str(&d.to_string());
            } else {
                s.push_str(&format!("{:09}", d));
            }
        }
        s
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for BigInt {
    fn cmp(&self, o: &Self) -> Ordering {
        match (self.neg, o.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => Self::cmp_mag(&self.mag, &o.mag),
            (true, true) => Self::cmp_mag(&o.mag, &self.mag),
        }
    }
}
impl std::fmt::Display for BigInt {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.to_decimal())
    }
}

/// Canonical encoding of a name (`Camlcoq.pos_of_string`): the empty string
/// is 1; characters are appended (from last to first) as 6-bit codes
/// (0-9:0-9, a-z:10-35, A-Z:36-61, _:62, other: 63 then 8 bits) below the
/// terminating 1 bit.
pub fn pos_of_string(s: &str) -> BigInt {
    let mut acc = BigInt::one();
    for c in s.bytes().rev() {
        acc = match c {
            b'0'..=b'9' => append_bits(&acc, 6, (c - b'0') as u64),
            b'a'..=b'z' => append_bits(&acc, 6, (c - b'a' + 10) as u64),
            b'A'..=b'Z' => append_bits(&acc, 6, (c - b'A' + 36) as u64),
            b'_' => append_bits(&acc, 6, 62),
            _ => {
                let a = append_bits(&acc, 8, c as u64);
                append_bits(&a, 6, 63)
            }
        };
    }
    acc
}

fn append_bits(p: &BigInt, nbits: u32, n: u64) -> BigInt {
    p.append_bits(nbits, n)
}
