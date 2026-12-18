// SPDX-License-Identifier: LGPL-2.1-or-later
// Copyright (c) Institut National de Recherche en Informatique et en Automatique
// (INRIA): the CompCert 3.17 sources this file is ported from.
// Copyright (c) 2026 Meta Platforms, Inc. and affiliates: the Rust port.
//
// MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file is a Rust port
// of `cparser/Ceval.ml`, `cparser/Elab.ml` and `cfrontend/Cop.v` (and of our
// `tools/lgpl-exporter/CInitData.ml`) of CompCert 3.17, written for
// csyntax2sexp-rs and changed since 2026-11-25 (the date of each change: the
// version history of the development repository). It is distributed solely
// under LGPL-2.1-or-later (the GNU Lesser General Public License, version 2.1
// or, at your option, any later version); the INRIA Non-Commercial License
// Agreement named in CompCert's original notices does not apply.

//! Compile-time constants, the two evaluators of the reference:
//!
//! - `cparser/Ceval.ml` (`Ceval.integer_expr`): the integer constant
//!   expressions of Elab (enumerator values, array sizes, bit-field
//!   widths, `case` labels, `_Static_assert`, designator indices),
//!   over Elab's types: every operation is done at its Elab type
//!   (`EBinop`'s type: the usual arithmetic conversions, the promoted
//!   left operand of a shift, `int` for `&&` / `||`), its operands
//!   converted to it (`normalize_int`), the result converted to the
//!   expression's type; values are 64-bit; floats, variables, address
//!   operations, `,`, calls and assignments are not constants.
//! - `tools/lgpl-exporter/CInitData.ml` (`eval`): the values of global
//!   and static initializers, over the converted Csyntax expression,
//!   with Cop's semantics (`Cop.sem_cast`, `sem_unary_operation`,
//!   `sem_binary_operation`, `bool_val`) in the empty memory.
//!
//! Also `Ceval.is_constant_init` (Elab's check that the initializer of
//! a global or static variable is a constant expression).

use crate::ast::*;
use crate::big::BigInt;
use crate::parser::*;

// ---- Ceval: integer constant expressions over Elab's types ---------------

/// A `Ceval.value` (`WS` is folded into `S`).
#[derive(Clone, Copy, Debug)]
pub enum CV {
    I(i64),
    S,
}

/// The low 64 bits of `v`, as an `Int64`.
pub fn big_to_i64(v: &BigInt) -> i64 {
    u_payload(v, 64).to_u128().unwrap_or(0) as u64 as i64
}

/// Elab's integer kind of an rs integer type: (size in bytes, signed,
/// rank), `None` if not an integer type.  `_Bool` has size 1, rank 1.
fn ik(t: &Type) -> Option<(u32, bool, u32)> {
    match t {
        Type::Int(IntSize::IBool, _, _) => Some((1, false, 1)),
        Type::Int(IntSize::I8, g, _) => Some((1, *g == Sign::Signed, 2)),
        Type::Int(IntSize::I16, g, _) => Some((2, *g == Sign::Signed, 3)),
        Type::Int(IntSize::I32, g, _) => Some((4, *g == Sign::Signed, 4)),
        Type::Long(g, a) => Some((8, *g == Sign::Signed, if a.ekind { 6 } else { 5 })),
        _ => None,
    }
}

fn is_bool(t: &Type) -> bool {
    matches!(t, Type::Int(IntSize::IBool, _, _))
}

/// `Ceval.normalize_int`.
pub fn normalize_int(n: i64, t: &Type) -> i64 {
    if is_bool(t) {
        return (n != 0) as i64;
    }
    let (sz, signed) = match ik(t) {
        Some((sz, s, _)) => (sz, s),
        // pointers: `ptr_t_ikind` (unsigned long)
        None => (8, false),
    };
    let bits = sz * 8;
    if bits >= 64 {
        return n;
    }
    let a = 64 - bits;
    let p = n << a;
    if signed { p >> a } else { ((p as u64) >> a) as i64 }
}

/// `Cutil.unary_conversion` on integer types (the promotions); other
/// types unchanged but for decay and attributes.
pub fn unary_conversion(t: &Type) -> Type {
    match t {
        Type::Int(IntSize::IBool | IntSize::I8 | IntSize::I16, _, _) => t_int32(),
        Type::Int(..) | Type::Long(..) | Type::Float(..) => t.noattr(),
        Type::Array(el, _, _) => Type::Ptr(el.clone(), Attr::none()),
        Type::Fun(..) => Type::Ptr(Box::new(t.clone()), Attr::none()),
        Type::Ptr(el, _) => Type::Ptr(el.clone(), Attr::none()),
        t => t.clone(),
    }
}

/// `Cutil.binary_conversion` (integer types; a float type wins).
pub fn binary_conversion(t1: &Type, t2: &Type) -> Type {
    let t1 = unary_conversion(t1);
    let t2 = unary_conversion(t2);
    let fl = |t: &Type| matches!(t, Type::Float(..));
    if fl(&t1) || fl(&t2) {
        return usual_type(&t1, &t2);
    }
    let (Some((s1, g1, r1)), Some((s2, g2, r2))) = (ik(&t1), ik(&t2)) else {
        return t1;
    };
    if (s1, g1, r1) == (s2, g2, r2) {
        return t1;
    }
    if g1 == g2 {
        return if r1 >= r2 { t1 } else { t2 };
    }
    let (u, ru, su, s, rs, ss) = if !g1 { (t1, r1, s1, t2, r2, s2) } else { (t2, r2, s2, t1, r1, s1) };
    if ru >= rs {
        u
    } else if ss > su {
        s
    } else {
        // `unsigned_ikind_of` the signed type
        match s {
            Type::Long(_, a) => Type::Long(Sign::Unsigned, Attr { ekind: a.ekind, ..Attr::none() }),
            _ => t_uint(),
        }
    }
}

fn is_arith_t(t: &Type) -> bool {
    matches!(t, Type::Int(..) | Type::Long(..) | Type::Float(..))
}

/// `Ceval.cast`.
fn ccast(t: &Type, v: CV) -> Option<CV> {
    match (t, v) {
        (Type::Int(IntSize::IBool, _, _), v) => Some(CV::I(boolean_value(v) as i64)),
        (Type::Int(..) | Type::Long(..), CV::I(n)) => Some(CV::I(normalize_int(n, t))),
        (Type::Int(..) | Type::Long(..), CV::S) => {
            if ik(t).map(|(s, _, _)| s).unwrap_or(0) >= 8 {
                Some(v)
            } else {
                None
            }
        }
        (Type::Ptr(..), CV::I(n)) => Some(CV::I(n)),
        (Type::Array(..) | Type::Ptr(..), CV::S) => Some(v),
        _ => None,
    }
}

fn boolean_value(v: CV) -> bool {
    match v {
        CV::I(n) => n != 0,
        CV::S => true,
    }
}

fn is_signed_t(t: &Type) -> bool {
    ik(t).map(|(_, s, _)| s).unwrap_or(false)
}

fn int_bit_size(t: &Type) -> i64 {
    ik(t).map(|(s, _, _)| s as i64 * 8).unwrap_or(0)
}

/// `Ceval.int64_unsigned_div` / `_mod`.
fn udiv(n: i64, d: i64) -> i64 {
    ((n as u64) / (d as u64)) as i64
}
fn umod(n: i64, d: i64) -> i64 {
    ((n as u64) % (d as u64)) as i64
}

/// `Ceval.comparison`.
fn comparison(op: &str, ptraction: Option<bool>, tyop: &Type, v1: CV, v2: CV) -> Option<CV> {
    let b = match (v1, v2) {
        (CV::I(n1), CV::I(n2)) => {
            let c = if is_signed_t(tyop) { n1.cmp(&n2) } else { (n1 as u64).cmp(&(n2 as u64)) };
            use std::cmp::Ordering::*;
            match op {
                "==" => c == Equal,
                "!=" => c != Equal,
                "<" => c == Less,
                ">" => c == Greater,
                "<=" => c != Greater,
                ">=" => c != Less,
                _ => return None,
            }
        }
        (CV::S, CV::I(0)) | (CV::I(0), CV::S) => ptraction?,
        _ => return None,
    };
    Some(CV::I(b as i64))
}

impl Parser {
    /// `Ceval.integer_expr`: the value of an integer constant
    /// expression; an error (with `what`) if it is not one.
    pub fn integer_expr(&mut self, r: &Raw, what: &str) -> Result<BigInt, PErr> {
        match self.ce(r)? {
            Some((v, _)) => match ccast(&Type::Long(Sign::Signed, Attr::none()).with_kind(), v) {
                Some(CV::I(n)) => Ok(BigInt::from_i128(n as i128)),
                _ => Err(self.err(what)),
            },
            None => Err(self.err(what)),
        }
    }

    /// `Ceval.expr`: `Ok(None)` is `Notconst`; errors are Elab's.
    fn ce(&mut self, r: &Raw) -> Result<Option<(CV, Type)>, PErr> {
        macro_rules! tryc {
            ($e:expr) => {
                match $e? {
                    Some(x) => x,
                    None => return Ok(None),
                }
            };
        }
        Ok(match r {
            Raw::Int(v, suf) => {
                let t = int_const_type(v, suf, suf.hex);
                Some((CV::I(normalize_int(big_to_i64(v), &t)), t))
            }
            Raw::Char(v, k) => {
                let t = char_kind_type(*k);
                Some((CV::I(normalize_int(big_to_i64(v), &t)), t))
            }
            Raw::Float(..) => None,
            Raw::Ident(name, ident_pos) => { self.lookup_pos.set(*ident_pos);
                if self.lookup_var(name).is_none() {
                    if let Some(v) = self.enum_val(name) {
                        if let Some(cid) = self.enum_id_of(name) {
                            self.mark_ref(cid);
                        }
                        return Ok(Some((CV::I(big_to_i64(&v)), t_int32())));
                    }
                    if name != "__func__" {
                        return Err(self.err(format!("undeclared identifier `{}`", name)));
                    }
                }
                None
            }
            Raw::Str(b) => Some((CV::S, Type::Array(Box::new(t_char()), BigInt::from_i128(b.len() as i128 + 1), Attr::none()))),
            Raw::WideStr(c, k) => Some((CV::S, Type::Array(Box::new(char_kind_type(*k)), BigInt::from_i128(c.len() as i128 + 1), Attr::none()))),
            Raw::SizeofTy(ty) => {
                self.check_sizeof_type(ty)?;
                Some((CV::I(self.elab_sizeof_or(ty)? as i64), t_size()))
            }
            Raw::SizeofEx(e) => {
                // (Elab's type of the operand, as in `elab_rvalue`:
                // `u'a'` is an unsigned short there)
                let e: &Raw = match &**e {
                    Raw::Unary(op, inner) if op == "paren" => &**inner,
                    other => other,
                };
                self.sizeof_depth += 1;
                let ty = self.typeof_elab(e, |p, r| p.typeof_noeval(r));
                self.sizeof_depth -= 1;
                let ty = ty?;
                // `ESizeof ty`: the operand's type is referenced
                let mut tags = std::collections::HashSet::new();
                crate::type_tag_ids(&ty, &mut tags);
                for id in tags {
                    self.mark_ref(id);
                }
                self.check_sizeof_bitfield(e)?;
                self.check_sizeof_type(&ty)?;
                Some((CV::I(self.elab_sizeof_or(&ty)? as i64), t_size()))
            }
            Raw::AlignofTy(ty) => {
                self.check_alignof_type(ty)?;
                Some((CV::I(self.elab_alignof_or(ty)? as i64), t_size()))
            }
            Raw::Unary(op, e) => match op.as_str() {
                "paren" => return self.ce(e),
                "-" | "+" | "~" => {
                    let (v, t) = tryc!(self.ce(e));
                    let tyres = unary_conversion(&t);
                    let res = match (op.as_str(), v) {
                        ("-", CV::I(n)) if ik(&tyres).is_some() => CV::I(n.wrapping_neg()),
                        ("+", CV::I(n)) if ik(&tyres).is_some() => CV::I(n),
                        ("~", CV::I(n)) => CV::I(!n),
                        _ => return Ok(None),
                    };
                    ccast(&tyres, res).map(|v| (v, tyres))
                }
                "!" => {
                    let (v, _) = tryc!(self.ce(e));
                    Some((CV::I(!boolean_value(v) as i64), t_int32()))
                }
                _ => None,
            },
            Raw::Bin(op, a, b) => {
                let (v1, t1) = tryc!(self.ce(a));
                let (v2, t2) = tryc!(self.ce(b));
                let op = op.as_str();
                let decayed = |t: &Type| unary_conversion(t);
                let ptrish = |t: &Type| matches!(decayed(t), Type::Ptr(..));
                let (tyop, tyres) = match op {
                    "&&" | "||" => (t_int32(), t_int32()),
                    "<<" | ">>" => {
                        let t = unary_conversion(&t1);
                        (t.clone(), t)
                    }
                    "==" | "!=" | "<" | ">" | "<=" | ">=" => {
                        if is_arith_t(&t1) && is_arith_t(&t2) {
                            (binary_conversion(&t1, &t2), t_int32())
                        } else if ptrish(&t1) || ptrish(&t2) {
                            (t_ptr(Type::Void(VQ::default())), t_int32())
                        } else {
                            return Ok(None);
                        }
                    }
                    "+" | "-" if ptrish(&t1) || ptrish(&t2) => return Ok(None),
                    _ => {
                        if !(is_arith_t(&t1) && is_arith_t(&t2)) {
                            return Ok(None);
                        }
                        let t = binary_conversion(&t1, &t2);
                        (t.clone(), t)
                    }
                };
                if matches!(tyop, Type::Float(..)) {
                    return Ok(None);
                }
                let v1 = tryc!(Ok::<_, PErr>(ccast(&tyop, v1)));
                let v2 = tryc!(Ok::<_, PErr>(ccast(&tyop, v2)));
                let res = match (op, v1, v2) {
                    ("&&", _, _) => CV::I((boolean_value(v1) && boolean_value(v2)) as i64),
                    ("||", _, _) => CV::I((boolean_value(v1) || boolean_value(v2)) as i64),
                    ("==", ..) => tryc!(Ok::<_, PErr>(comparison(op, Some(false), &tyop, v1, v2))),
                    ("!=", ..) => tryc!(Ok::<_, PErr>(comparison(op, Some(true), &tyop, v1, v2))),
                    ("<" | ">" | "<=" | ">=", ..) => tryc!(Ok::<_, PErr>(comparison(op, None, &tyop, v1, v2))),
                    (_, CV::I(n1), CV::I(n2)) => CV::I(match op {
                        "+" => n1.wrapping_add(n2),
                        "-" => n1.wrapping_sub(n2),
                        "*" => n1.wrapping_mul(n2),
                        "/" => {
                            if n2 == 0 {
                                return Ok(None);
                            }
                            if is_signed_t(&tyop) { n1.wrapping_div(n2) } else { udiv(n1, n2) }
                        }
                        "%" => {
                            if n2 == 0 {
                                return Ok(None);
                            }
                            if is_signed_t(&tyop) { n1.wrapping_rem(n2) } else { umod(n1, n2) }
                        }
                        "&" => n1 & n2,
                        "|" => n1 | n2,
                        "^" => n1 ^ n2,
                        "<<" => {
                            if n2 < 0 || n2 >= int_bit_size(&tyop) {
                                return Ok(None);
                            }
                            n1.wrapping_shl(n2 as u32)
                        }
                        ">>" => {
                            if n2 < 0 || n2 >= int_bit_size(&tyop) {
                                return Ok(None);
                            }
                            if is_signed_t(&tyop) { n1 >> n2 } else { ((n1 as u64) >> n2) as i64 }
                        }
                        _ => return Ok(None),
                    }),
                    _ => return Ok(None),
                };
                ccast(&tyres, res).map(|v| (v, tyres))
            }
            Raw::Tern(c, a, b) => {
                let (vc, _) = tryc!(self.ce(c));
                // Elab's type of the conditional (both arms elaborated,
                // only the selected one evaluated)
                let ta = self.ce_type(a)?;
                let tb = self.ce_type(b)?;
                let tres = match (unary_conversion(&ta), unary_conversion(&tb)) {
                    (x, y) if is_arith_t(&x) && is_arith_t(&y) => binary_conversion(&ta, &tb),
                    (Type::Ptr(..), _) => unary_conversion(&ta),
                    (_, Type::Ptr(..)) => unary_conversion(&tb),
                    _ => return Ok(None),
                };
                let (v, _) = tryc!(self.ce(if boolean_value(vc) { a } else { b }));
                ccast(&tres, v).map(|v| (v, tres))
            }
            Raw::Cast(ty, e) => {
                let (v, _) = tryc!(self.ce(e));
                ccast(ty, v).map(|v| (v, ty.clone()))
            }
            Raw::Call(f, args) => {
                // Elab folds `__builtin_constant_p(e)` to the `int`
                // constant 1 or 0 (Elab.ml 1952-1960), the elaborated
                // argument dropped
                if let (Raw::Ident(n, _), [a]) = (strip_parens_ref(f), args.as_slice()) {
                    if n == "__builtin_constant_p" {
                        self.elab_discard(a)?;
                        let v = self.is_constant_expr(a) as i64;
                        return Ok(Some((CV::I(v), t_int32())));
                    }
                }
                if let (Raw::Ident(n, _), [Raw::SizeofTy(ty), desig]) = (&**f, args.as_slice()) {
                    if n == "__builtin_offsetof" {
                        let ty = ty.clone();
                        let o = self.offsetof_of(&ty, desig)?;
                        return Ok(Some((CV::I(normalize_int(big_to_i64(&o), &t_size())), t_size())));
                    }
                }
                None
            }
            _ => None,
        })
    }

    /// Elab's type of an operand that is elaborated but not evaluated.
    fn ce_type(&mut self, r: &Raw) -> Result<Type, PErr> {
        self.sizeof_depth += 1;
        let t = self.typeof_raw(r);
        self.sizeof_depth -= 1;
        t
    }
}

// ---- CInitData: values of global initializers (Cop, empty memory) --------

/// A CompCert value (`Values.val`); `P` is `Vptr (id, ofs)`, the global
/// `id` playing its own block.
#[derive(Clone, Debug, PartialEq)]
pub enum V {
    I(u32),
    L(u64),
    F(f64),
    S(f32),
    P(String, u64),
}

type R<T> = Result<T, String>;

fn ptrlike(t: &Type) -> bool {
    matches!(t, Type::Ptr(..) | Type::Array(..) | Type::Fun(..))
}

fn signed(sg: Sign) -> bool {
    sg == Sign::Signed
}

/// `Cop.cast_int_int`.
fn cast_int_int(sz: IntSize, sg: Sign, n: u32) -> u32 {
    match (sz, sg) {
        (IntSize::IBool, _) => (n != 0) as u32,
        (IntSize::I8, Sign::Signed) => n as u8 as i8 as i32 as u32,
        (IntSize::I8, Sign::Unsigned) => n & 0xff,
        (IntSize::I16, Sign::Signed) => n as u16 as i16 as i32 as u32,
        (IntSize::I16, Sign::Unsigned) => n & 0xffff,
        (IntSize::I32, _) => n,
    }
}

fn cast_int_long(sg: Sign, n: u32) -> u64 {
    if signed(sg) { n as i32 as i64 as u64 } else { n as u64 }
}

/// `Cop.cast_float_int` / `cast_single_int` (`Float.to_int(u)`).
fn cast_float_int(sg: Sign, f: f64) -> Option<u32> {
    if f.is_nan() {
        return None;
    }
    let t = f.trunc();
    if signed(sg) {
        (t >= -2147483648.0 && t <= 2147483647.0).then(|| t as i32 as u32)
    } else {
        (t >= 0.0 && t <= 4294967295.0).then(|| t as u32)
    }
}

/// `Cop.cast_float_long` (`Float.to_long(u)`).
fn cast_float_long(sg: Sign, f: f64) -> Option<u64> {
    if f.is_nan() {
        return None;
    }
    let t = f.trunc();
    if signed(sg) {
        (t >= -9223372036854775808.0 && t < 9223372036854775808.0).then(|| t as i64 as u64)
    } else {
        (t >= 0.0 && t < 18446744073709551616.0).then(|| t as u64)
    }
}

fn int_to_f64(sg: Sign, n: u32) -> f64 {
    if signed(sg) { n as i32 as f64 } else { n as f64 }
}
fn int_to_f32(sg: Sign, n: u32) -> f32 {
    if signed(sg) { n as i32 as f32 } else { n as f32 }
}
fn long_to_f64(sg: Sign, n: u64) -> f64 {
    if signed(sg) { n as i64 as f64 } else { n as f64 }
}
fn long_to_f32(sg: Sign, n: u64) -> f32 {
    if signed(sg) { n as i64 as f32 } else { n as f32 }
}

/// `Cop.sem_cast v t1 t2` in the empty memory.
pub fn sem_cast(v: &V, t1: &Type, t2: &Type) -> Option<V> {
    use Type::*;
    let pointer = |v: &V| match v {
        V::P(..) | V::L(_) => Some(v.clone()),
        _ => None,
    };
    let l2i = |sz: IntSize, sg: Sign, v: &V| match v {
        V::L(n) => Some(V::I(cast_int_int(sz, sg, *n as u32))),
        _ => None,
    };
    let l2bool = |v: &V| match v {
        V::L(n) => Some(V::I((*n != 0) as u32)),
        _ => None,
    };
    match (t2, t1) {
        (Void(_), _) => Some(v.clone()),
        (Int(IntSize::IBool, _, _), Int(..)) => match v {
            V::I(n) => Some(V::I((*n != 0) as u32)),
            _ => None,
        },
        (Int(sz, sg, _), Int(..)) => match v {
            V::I(n) => Some(V::I(cast_int_int(*sz, *sg, *n))),
            _ => None,
        },
        (Int(IntSize::IBool, _, _), Long(..)) => l2bool(v),
        (Int(sz, sg, _), Long(..)) => l2i(*sz, *sg, v),
        (Int(sz, sg, _), Float(fs, _)) => {
            let f = match (fs, v) {
                (FloatSize::F64, V::F(f)) => *f,
                (FloatSize::F32, V::S(f)) => *f as f64,
                _ => return None,
            };
            if *sz == IntSize::IBool {
                Some(V::I((f != 0.0 || f.is_nan()) as u32))
            } else {
                cast_float_int(*sg, f).map(|i| V::I(cast_int_int(*sz, *sg, i)))
            }
        }
        (Int(IntSize::IBool, _, _), t) if ptrlike(t) => l2bool(v),
        (Int(sz, sg, _), t) if ptrlike(t) => l2i(*sz, *sg, v),
        (Long(..), Long(..)) => pointer(v),
        (Long(..), Int(_, si, _)) => match v {
            V::I(n) => Some(V::L(cast_int_long(*si, *n))),
            _ => None,
        },
        (Long(sg, _), Float(fs, _)) => {
            let f = match (fs, v) {
                (FloatSize::F64, V::F(f)) => *f,
                (FloatSize::F32, V::S(f)) => *f as f64,
                _ => return None,
            };
            cast_float_long(*sg, f).map(V::L)
        }
        (Long(..), t) if ptrlike(t) => pointer(v),
        (Float(FloatSize::F64, _), Int(_, si, _)) => match v {
            V::I(n) => Some(V::F(int_to_f64(*si, *n))),
            _ => None,
        },
        (Float(FloatSize::F32, _), Int(_, si, _)) => match v {
            V::I(n) => Some(V::S(int_to_f32(*si, *n))),
            _ => None,
        },
        (Float(FloatSize::F64, _), Long(si, _)) => match v {
            V::L(n) => Some(V::F(long_to_f64(*si, *n))),
            _ => None,
        },
        (Float(FloatSize::F32, _), Long(si, _)) => match v {
            V::L(n) => Some(V::S(long_to_f32(*si, *n))),
            _ => None,
        },
        (Float(FloatSize::F64, _), Float(FloatSize::F64, _)) => matches!(v, V::F(_)).then(|| v.clone()),
        (Float(FloatSize::F32, _), Float(FloatSize::F32, _)) => matches!(v, V::S(_)).then(|| v.clone()),
        (Float(FloatSize::F64, _), Float(FloatSize::F32, _)) => match v {
            V::S(f) => Some(V::F(*f as f64)),
            _ => None,
        },
        (Float(FloatSize::F32, _), Float(FloatSize::F64, _)) => match v {
            V::F(f) => Some(V::S(*f as f32)),
            _ => None,
        },
        (Ptr(..), Int(_, si, _)) => match v {
            V::I(n) => Some(V::L(cast_int_long(*si, *n))),
            _ => None,
        },
        (Ptr(..), Long(..)) => pointer(v),
        (Ptr(..), t) if ptrlike(t) => pointer(v),
        (Struct(i2, _), Struct(i1, _)) | (Union(i2, _), Union(i1, _)) => {
            (i1 == i2 && matches!(v, V::P(..))).then(|| v.clone())
        }
        _ => None,
    }
}

/// `Cop.bool_val v t` in the empty memory.
pub fn bool_val(v: &V, t: &Type) -> Option<bool> {
    match (typeconv(t), v) {
        (Type::Int(..), V::I(n)) => Some(*n != 0),
        (Type::Ptr(..) | Type::Long(..), V::L(n)) => Some(*n != 0),
        (Type::Float(FloatSize::F64, _), V::F(f)) => Some(!(*f == 0.0)),
        (Type::Float(FloatSize::F32, _), V::S(f)) => Some(!(*f == 0.0)),
        _ => None,
    }
}

enum Bin {
    I(Sign),
    L(Sign),
    F,
    S,
}

/// `Cop.classify_binarith`.
fn classify_binarith(t1: &Type, t2: &Type) -> Option<Bin> {
    use Type::*;
    Some(match (t1, t2) {
        (Int(IntSize::I32, Sign::Unsigned, _), Int(..)) | (Int(..), Int(IntSize::I32, Sign::Unsigned, _)) => {
            Bin::I(Sign::Unsigned)
        }
        (Int(..), Int(..)) => Bin::I(Sign::Signed),
        (Long(Sign::Signed, _), Long(Sign::Signed, _)) => Bin::L(Sign::Signed),
        (Long(..), Long(..)) => Bin::L(Sign::Unsigned),
        (Long(sg, _), Int(..)) | (Int(..), Long(sg, _)) => Bin::L(*sg),
        (Float(FloatSize::F32, _), Float(FloatSize::F32, _)) => Bin::S,
        (Float(..), Float(..)) => Bin::F,
        (Float(FloatSize::F64, _), Int(..) | Long(..)) | (Int(..) | Long(..), Float(FloatSize::F64, _)) => Bin::F,
        (Float(FloatSize::F32, _), Int(..) | Long(..)) | (Int(..) | Long(..), Float(FloatSize::F32, _)) => Bin::S,
        _ => return None,
    })
}

fn bin_type(c: &Bin) -> Type {
    match c {
        Bin::I(sg) => Type::Int(IntSize::I32, *sg, Attr::none()),
        Bin::L(sg) => Type::Long(*sg, Attr::none()),
        Bin::F => Type::Float(FloatSize::F64, Attr::none()),
        Bin::S => Type::Float(FloatSize::F32, Attr::none()),
    }
}

fn cmp_res<T: PartialOrd>(op: BinOp, a: T, b: T) -> bool {
    match op {
        BinOp::Eq => a == b,
        BinOp::Ne => a != b,
        BinOp::Lt => a < b,
        BinOp::Gt => a > b,
        BinOp::Le => a <= b,
        BinOp::Ge => a >= b,
        _ => false,
    }
}

/// `Cop.sem_binarith` with the operation `op` (arithmetic, bitwise or
/// comparison).
fn sem_binarith(op: BinOp, v1: &V, t1: &Type, v2: &V, t2: &Type) -> Option<V> {
    let c = classify_binarith(t1, t2)?;
    let t = bin_type(&c);
    let v1 = sem_cast(v1, t1, &t)?;
    let v2 = sem_cast(v2, t2, &t)?;
    let cmp = matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge);
    match (c, v1, v2) {
        (Bin::I(sg), V::I(a), V::I(b)) => {
            if cmp {
                return Some(V::I(if signed(sg) { cmp_res(op, a as i32, b as i32) } else { cmp_res(op, a, b) } as u32));
            }
            Some(V::I(match op {
                BinOp::Add => a.wrapping_add(b),
                BinOp::Sub => a.wrapping_sub(b),
                BinOp::Mul => a.wrapping_mul(b),
                BinOp::Div | BinOp::Mod => {
                    if b == 0 || (signed(sg) && a == 0x8000_0000 && b == u32::MAX) {
                        return None;
                    }
                    match (op, signed(sg)) {
                        (BinOp::Div, true) => (a as i32).wrapping_div(b as i32) as u32,
                        (BinOp::Div, false) => a / b,
                        (_, true) => (a as i32).wrapping_rem(b as i32) as u32,
                        (_, false) => a % b,
                    }
                }
                BinOp::And => a & b,
                BinOp::Or => a | b,
                BinOp::Xor => a ^ b,
                _ => return None,
            }))
        }
        (Bin::L(sg), V::L(a), V::L(b)) => {
            if cmp {
                return Some(V::I(if signed(sg) { cmp_res(op, a as i64, b as i64) } else { cmp_res(op, a, b) } as u32));
            }
            Some(V::L(match op {
                BinOp::Add => a.wrapping_add(b),
                BinOp::Sub => a.wrapping_sub(b),
                BinOp::Mul => a.wrapping_mul(b),
                BinOp::Div | BinOp::Mod => {
                    if b == 0 || (signed(sg) && a == 0x8000_0000_0000_0000 && b == u64::MAX) {
                        return None;
                    }
                    match (op, signed(sg)) {
                        (BinOp::Div, true) => (a as i64).wrapping_div(b as i64) as u64,
                        (BinOp::Div, false) => a / b,
                        (_, true) => (a as i64).wrapping_rem(b as i64) as u64,
                        (_, false) => a % b,
                    }
                }
                BinOp::And => a & b,
                BinOp::Or => a | b,
                BinOp::Xor => a ^ b,
                _ => return None,
            }))
        }
        (Bin::F, V::F(a), V::F(b)) => {
            if cmp {
                return Some(V::I(cmp_res(op, a, b) as u32));
            }
            Some(V::F(match op {
                BinOp::Add => a + b,
                BinOp::Sub => a - b,
                BinOp::Mul => a * b,
                BinOp::Div => a / b,
                _ => return None,
            }))
        }
        (Bin::S, V::S(a), V::S(b)) => {
            if cmp {
                return Some(V::I(cmp_res(op, a, b) as u32));
            }
            Some(V::S(match op {
                BinOp::Add => a + b,
                BinOp::Sub => a - b,
                BinOp::Mul => a * b,
                BinOp::Div => a / b,
                _ => return None,
            }))
        }
        _ => None,
    }
}

fn ptrofs_of_int(sg: Sign, n: u32) -> u64 {
    cast_int_long(sg, n)
}

impl Parser {
    /// `Ctypes.sizeof` (void and function types: 1; incomplete: 0).
    fn ct_sizeof(&self, t: &Type) -> u64 {
        match t {
            Type::Void(_) | Type::Fun(..) => 1,
            t => self.sizeof(t).unwrap_or(0).max(0) as u64,
        }
    }

    /// `sem_add_ptr_int` / `sem_add_ptr_long` (`neg`: `sem_sub`'s).
    fn add_ptr(&self, el: &Type, p: &V, k: u64, neg: bool) -> Option<V> {
        let d = self.ct_sizeof(el).wrapping_mul(k);
        let d = if neg { d.wrapping_neg() } else { d };
        match p {
            V::P(b, o) => Some(V::P(b.clone(), o.wrapping_add(d))),
            V::L(n) => Some(V::L(n.wrapping_add(d))),
            _ => None,
        }
    }

    /// `Cop.sem_binary_operation` in the empty memory.
    fn sem_binop(&self, op: BinOp, v1: &V, t1: &Type, v2: &V, t2: &Type) -> Option<V> {
        let (c1, c2) = (typeconv(t1), typeconv(t2));
        let el = |t: &Type| match t {
            Type::Ptr(e, _) => (**e).clone(),
            _ => Type::Void(VQ::default()),
        };
        let int_k = |si: Sign, v: &V| match v {
            V::I(n) => Some(ptrofs_of_int(si, *n)),
            _ => None,
        };
        let long_k = |v: &V| match v {
            V::L(n) => Some(*n),
            _ => None,
        };
        match op {
            BinOp::Add | BinOp::Sub => {
                let neg = op == BinOp::Sub;
                match (&c1, &c2) {
                    (Type::Ptr(..), Type::Int(_, si, _)) => {
                        if matches!(v1, V::I(_)) {
                            return None;
                        }
                        self.add_ptr(&el(&c1), v1, int_k(*si, v2)?, neg)
                    }
                    (Type::Ptr(..), Type::Long(..)) => {
                        if matches!(v1, V::I(_)) {
                            return None;
                        }
                        self.add_ptr(&el(&c1), v1, long_k(v2)?, neg)
                    }
                    (Type::Int(_, si, _), Type::Ptr(..)) if !neg => self.add_ptr(&el(&c2), v2, int_k(*si, v1)?, false),
                    (Type::Long(..), Type::Ptr(..)) if !neg => self.add_ptr(&el(&c2), v2, long_k(v1)?, false),
                    (Type::Ptr(..), Type::Ptr(..)) if neg => match (v1, v2) {
                        (V::P(b1, o1), V::P(b2, o2)) if b1 == b2 => {
                            let sz = self.ct_sizeof(&el(&c1)) as i64;
                            if sz > 0 {
                                Some(V::L(((o1.wrapping_sub(*o2)) as i64).wrapping_div(sz) as u64))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    },
                    _ => sem_binarith(op, v1, t1, v2, t2),
                }
            }
            BinOp::Mul | BinOp::Div | BinOp::Mod | BinOp::And | BinOp::Or | BinOp::Xor => {
                sem_binarith(op, v1, t1, v2, t2)
            }
            BinOp::Shl | BinOp::Shr => {
                let sh32 = |sg: Sign, a: u32, n: u32| {
                    if op == BinOp::Shl {
                        a << n
                    } else if signed(sg) {
                        ((a as i32) >> n) as u32
                    } else {
                        a >> n
                    }
                };
                let sh64 = |sg: Sign, a: u64, n: u64| {
                    if op == BinOp::Shl {
                        a << n
                    } else if signed(sg) {
                        ((a as i64) >> n) as u64
                    } else {
                        a >> n
                    }
                };
                let sg1 = match &c1 {
                    Type::Int(IntSize::I32, Sign::Unsigned, _) => Sign::Unsigned,
                    Type::Int(..) => Sign::Signed,
                    Type::Long(s, _) => *s,
                    _ => return None,
                };
                match (&c1, &c2, v1, v2) {
                    (Type::Int(..), Type::Int(..), V::I(a), V::I(n)) if *n < 32 => Some(V::I(sh32(sg1, *a, *n))),
                    (Type::Int(..), Type::Long(..), V::I(a), V::L(n)) if *n < 32 => Some(V::I(sh32(sg1, *a, *n as u32))),
                    (Type::Long(..), Type::Int(..), V::L(a), V::I(n)) if *n < 64 => Some(V::L(sh64(sg1, *a, *n as u64))),
                    (Type::Long(..), Type::Long(..), V::L(a), V::L(n)) if *n < 64 => Some(V::L(sh64(sg1, *a, *n))),
                    _ => None,
                }
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge => {
                // pointer comparisons: only integer addresses compare in
                // the empty memory (Val.cmplu_bool)
                let as_long = |v: &V| match v {
                    V::L(n) => Some(*n),
                    _ => None,
                };
                let cmpl = |a: Option<u64>, b: Option<u64>| Some(V::I(cmp_res(op, a?, b?) as u32));
                match (&c1, &c2) {
                    (Type::Ptr(..), Type::Ptr(..)) => cmpl(as_long(v1), as_long(v2)),
                    (Type::Ptr(..), Type::Int(_, si, _)) => cmpl(as_long(v1), int_k(*si, v2)),
                    (Type::Int(_, si, _), Type::Ptr(..)) => cmpl(int_k(*si, v1), as_long(v2)),
                    (Type::Ptr(..), Type::Long(..)) | (Type::Long(..), Type::Ptr(..)) => cmpl(as_long(v1), as_long(v2)),
                    _ => sem_binarith(op, v1, t1, v2, t2),
                }
            }
        }
    }

    /// `Cop.sem_unary_operation`.
    fn sem_unop(&self, op: UnOp, v: &V, t: &Type) -> Option<V> {
        match op {
            UnOp::NotBool => bool_val(v, t).map(|b| V::I((!b) as u32)),
            UnOp::NotInt => match (t, v) {
                (Type::Int(..), V::I(n)) => Some(V::I(!n)),
                (Type::Long(..), V::L(n)) => Some(V::L(!n)),
                _ => None,
            },
            UnOp::Neg => match (t, v) {
                (Type::Int(..), V::I(n)) => Some(V::I(n.wrapping_neg())),
                (Type::Long(..), V::L(n)) => Some(V::L(n.wrapping_neg())),
                (Type::Float(FloatSize::F64, _), V::F(f)) => Some(V::F(-f)),
                (Type::Float(FloatSize::F32, _), V::S(f)) => Some(V::S(-f)),
                _ => None,
            },
            UnOp::AbsFloat => match (t, v) {
                (Type::Int(_, sg, _), V::I(n)) => Some(V::F(int_to_f64(*sg, *n).abs())),
                (Type::Long(sg, _), V::L(n)) => Some(V::F(long_to_f64(*sg, *n).abs())),
                (Type::Float(FloatSize::F64, _), V::F(f)) => Some(V::F(f.abs())),
                (Type::Float(FloatSize::F32, _), V::S(f)) => Some(V::F((*f as f64).abs())),
                _ => None,
            },
        }
    }

    /// `CInitData.eval`: an rvalue.
    pub fn cop_eval(&self, e: &Expr) -> R<V> {
        let defined = |o: Option<V>, what: &str| o.ok_or_else(|| format!("undefined {}", what));
        match e {
            Expr::Val(v, _) => match v {
                Value::Int(n) => Ok(V::I(n.to_u128().unwrap_or(0) as u32)),
                Value::Long(n) => Ok(V::L(n.to_u128().unwrap_or(0) as u64)),
                Value::Float(b) => Ok(V::F(f64::from_bits(*b))),
                Value::Single(b) => Ok(V::S(f32::from_bits(*b))),
                _ => Err("undefined value".into()),
            },
            Expr::ValOf(l, ty) => match ty {
                Type::Array(..) | Type::Fun(..) | Type::Struct(..) | Type::Union(..) => self.cop_lvalue(l),
                _ => Err("dereferencing of an l-value".into()),
            },
            Expr::AddrOf(l, _) => self.cop_lvalue(l),
            Expr::UnOp(op, e1, _) => defined(self.sem_unop(*op, &self.cop_eval(e1)?, &e1.ty()), "unary operation"),
            Expr::BinOp(op, e1, e2, _) => {
                let v1 = self.cop_eval(e1)?;
                let v2 = self.cop_eval(e2)?;
                defined(self.sem_binop(*op, &v1, &e1.ty(), &v2, &e2.ty()), "binary operation")
            }
            Expr::Cast(e1, ty) => defined(sem_cast(&self.cop_eval(e1)?, &e1.ty(), ty), "cast"),
            Expr::SeqAnd(e1, e2, ty) | Expr::SeqOr(e1, e2, ty) => {
                let and = matches!(e, Expr::SeqAnd(..));
                let v1 = self.cop_eval(e1)?;
                let v2 = self.cop_eval(e2)?;
                let what = if and { "&& operation" } else { "|| operation" };
                let b = bool_val(&v1, &e1.ty()).ok_or_else(|| format!("undefined {}", what))?;
                if b != and {
                    return Ok(V::I(b as u32));
                }
                let tb = Type::Int(IntSize::IBool, Sign::Signed, Attr::none());
                let b2 = defined(sem_cast(&v2, &e2.ty(), &tb), "cast")?;
                defined(sem_cast(&b2, &tb, ty), "cast")
            }
            Expr::Cond(e1, e2, e3, ty) => {
                let v1 = self.cop_eval(e1)?;
                let v2 = self.cop_eval(e2)?;
                let v3 = self.cop_eval(e3)?;
                let b = bool_val(&v1, &e1.ty()).ok_or_else(|| "condition is undefined".to_string())?;
                let (v, t) = if b { (v2, e2.ty()) } else { (v3, e3.ty()) };
                defined(sem_cast(&v, &t, ty), "cast")
            }
            Expr::SizeOf(t, _) => Ok(V::L(self.ct_sizeof(t))),
            Expr::AlignOf(t, _) => Ok(V::L(self.alignof(t).unwrap_or(1) as u64)),
            Expr::Comma(e1, e2, _) => {
                self.cop_eval(e1)?;
                self.cop_eval(e2)
            }
            Expr::Paren(e1, tc, _) => defined(sem_cast(&self.cop_eval(e1)?, &e1.ty(), tc), "cast"),
            Expr::Plus(e1) => self.cop_eval(e1),
            Expr::Var(..) | Expr::Field(..) | Expr::Deref(..) | Expr::Loc(..) => Err("l-value used as a value".into()),
            Expr::Assign(..) | Expr::AssignOp(..) | Expr::PostIncr(..) => Err("assignment".into()),
            Expr::Call(..) | Expr::Builtin(..) => Err("function call".into()),
        }
    }

    /// `CInitData.eval_lvalue`: an address.
    pub fn cop_lvalue(&self, e: &Expr) -> R<V> {
        match e {
            Expr::Var(id, _) => Ok(V::P(id.clone(), 0)),
            Expr::Deref(r, _) => match self.cop_eval(r)? {
                v @ (V::P(..) | V::I(_) | V::L(_)) => Ok(v),
                _ => Err("dereference of a non-address".into()),
            },
            Expr::Field(r, f, _) => {
                let v = self.cop_eval(r)?;
                let delta = match r.ty() {
                    Type::Struct(id, _) => {
                        let info = self.composites.get(&id).ok_or("unknown struct or union")?;
                        match info.member(f) {
                            Some((_, o, None)) => *o as u64,
                            Some((_, _, Some(_))) => return Err("bit-field".into()),
                            None => return Err(format!("unknown member {}", f)),
                        }
                    }
                    Type::Union(id, _) => {
                        let info = self.composites.get(&id).ok_or("unknown struct or union")?;
                        match info.member(f) {
                            Some((_, _, Some(_))) => return Err("bit-field".into()),
                            Some(_) => 0,
                            None => return Err(format!("unknown member {}", f)),
                        }
                    }
                    _ => return Err("member access on a non-composite".into()),
                };
                match v {
                    V::P(b, o) => Ok(V::P(b, o.wrapping_add(delta))),
                    V::L(n) => Ok(V::L(n.wrapping_add(delta))),
                    V::I(n) => Ok(V::I(n.wrapping_add(delta as u32))),
                    _ => Err("member of a non-address".into()),
                }
            }
            _ => Err("not an addressable object".into()),
        }
    }

    /// `CInitData.init_scalar`: the item initializing an object of
    /// scalar type `ty` with the expression `e`.
    pub fn init_scalar(&self, ty: &Type, e: &Expr) -> R<InitData> {
        let v = sem_cast(&self.cop_eval(e)?, &e.ty(), ty).ok_or("undefined cast")?;
        let b = |n: u64| BigInt::from_u128(n as u128);
        Ok(match (ty, v) {
            (Type::Int(IntSize::IBool | IntSize::I8, _, _), V::I(n)) => InitData::I8(b(n as u64)),
            (Type::Int(IntSize::I16, _, _), V::I(n)) => InitData::I16(b(n as u64)),
            (Type::Int(IntSize::I32, _, _), V::I(n)) => InitData::I32(b(n as u64)),
            (Type::Long(..) | Type::Ptr(..), V::L(n)) => InitData::I64(b(n)),
            (Type::Long(..) | Type::Ptr(..), V::P(id, o)) => InitData::AddrOf(id, b(o)),
            (Type::Float(FloatSize::F32, _), V::S(f)) => InitData::F32(f.to_bits()),
            (Type::Float(FloatSize::F64, _), V::F(f)) => InitData::F64(f.to_bits()),
            _ => return Err("value of another kind than its type".into()),
        })
    }

    /// The value of a bit-field initializer, converted as by assignment
    /// to the member (type `mty`, Ctypes.type_member).
    pub fn bitfield_value(&self, mty: &Type, e: &Expr) -> R<u32> {
        match sem_cast(&self.cop_eval(e)?, &e.ty(), mty) {
            Some(V::I(n)) => Ok(n),
            _ => Err("undefined cast".into()),
        }
    }
}

// ---- Ceval.is_constant_init: Elab's check of static initializers ---------

impl Parser {
    /// Is the identifier `name` (in scope) a local variable of automatic
    /// storage (Elab: `Storage_auto` / `Storage_register`; parameters
    /// have default storage)?
    fn is_auto_local(&self, name: &str) -> bool {
        for sc in self.scopes.iter().rev() {
            if let Some((actual, _)) = sc.get(name) {
                return self.cur_vars.iter().any(|(n, _)| n == actual);
            }
        }
        false
    }

    /// `Ceval.is_constant_init`.
    pub fn is_constant_init(&mut self, i: &EInit) -> bool {
        match i {
            EInit::Zero => true,
            EInit::Single(r) => self.is_constant_expr(r),
            EInit::Array(il) => il.iter().all(|i| self.is_constant_init(i)),
            EInit::Struct(fl) => fl.iter().all(|(_, i)| self.is_constant_init(i)),
            EInit::Union(_, i) => self.is_constant_init(i),
        }
    }

    /// `Ceval.is_constant_expr` (parentheses are not in Elab's tree).
    pub fn is_constant_expr(&mut self, r: &Raw) -> bool {
        match r {
            Raw::BadStr(_) => false,
            Raw::Int(..) | Raw::Float(..) | Raw::Char(..) | Raw::Str(_) | Raw::WideStr(..) => true,
            Raw::SizeofTy(_) | Raw::SizeofEx(_) | Raw::AlignofTy(_) => true,
            Raw::Ident(n, ident_pos) => { self.lookup_pos.set(*ident_pos);
                if self.lookup_var(n).is_none() && self.enum_val(n).is_some() {
                    true
                } else {
                    self.is_constant_rval_of_lval(r)
                }
            }
            Raw::Unary(op, e) => match op.as_str() {
                "paren" => self.is_constant_expr(e),
                "-" | "+" | "!" | "~" => self.is_constant_expr(e),
                "*" => self.is_constant_rval_of_lval(r),
                "&" => self.is_constant_lval(e),
                _ => false,
            },
            Raw::Post(..) | Raw::Assign(..) | Raw::Comma(..) => false,
            Raw::Bin(_, a, b) => self.is_constant_expr(a) && self.is_constant_expr(b),
            Raw::Index(..) | Raw::Member(..) => self.is_constant_rval_of_lval(r),
            Raw::Tern(c, a, b) => self.is_constant_expr(c) && self.is_constant_expr(a) && self.is_constant_expr(b),
            Raw::Cast(_, e) => self.is_constant_expr(e),
            Raw::Compound(_, i, _) => {
                let i = (**i).clone();
                self.is_constant_init(&i)
            }
            // Elab folds `__builtin_offsetof` to a constant
            // and `__builtin_constant_p(e)` (Elab.ml 1952-1960)
            Raw::Call(f, args) => {
                matches!(&**f, Raw::Ident(n, _) if n == "__builtin_offsetof")
                    || (args.len() == 1
                        && matches!(strip_parens_ref(f), Raw::Ident(n, _) if n == "__builtin_constant_p"))
            }
        }
    }

    fn is_constant_rval_of_lval(&mut self, r: &Raw) -> bool {
        self.sizeof_depth += 1;
        let t = self.typeof_elab(r, |p, r| p.typeof_noeval(r));
        self.sizeof_depth -= 1;
        match t {
            Ok(Type::Array(..) | Type::Fun(..)) => self.is_constant_lval(r),
            _ => false,
        }
    }

    fn is_constant_lval(&mut self, r: &Raw) -> bool {
        match r {
            Raw::Str(_) | Raw::WideStr(..) => true,
            Raw::Ident(n, ident_pos) => { self.lookup_pos.set(*ident_pos);
                if n == "__func__" {
                    return true;
                }
                if self.lookup_var(n).is_none() {
                    return false;
                }
                !self.is_auto_local(n)
            }
            Raw::Unary(op, e) if op == "paren" => self.is_constant_lval(e),
            Raw::Unary(op, e) if op == "*" => self.is_constant_expr(e),
            Raw::Member(b, _, false) => self.is_constant_lval(b),
            Raw::Member(b, _, true) => self.is_constant_expr(b),
            Raw::Index(a, i) => self.is_constant_expr(a) && self.is_constant_expr(i),
            Raw::Compound(_, i, _) => {
                let i = (**i).clone();
                self.is_constant_init(&i)
            }
            _ => false,
        }
    }

    /// The initializer of the global or static variable `name`: Elab's
    /// constant check, then its leaves elaborated in the current scope
    /// (as C2C converts them: `CInitData.eval` reads them), for
    /// `transl_init` and the conversion orders.
    pub fn record_static_init(&mut self, name: &str, init: &EInit) -> Result<(), PErr> {
        if !self.is_constant_init(init) {
            return Err(self.err("initializer is not a compile-time constant"));
        }
        let leaves: Vec<Raw> = init.leaves().into_iter().cloned().collect();
        let saved = std::mem::replace(&mut self.elab_typing, false);
        let mut es = Vec::new();
        for r in &leaves {
            es.push(self.elab_rvalue(r).map_err(|e| e.msg));
        }
        self.elab_typing = saved;
        self.init_leaf_exprs.insert(name.to_string(), es);
        let mut ids = std::collections::HashSet::new();
        crate::init_ids(init, self, &mut ids);
        self.init_ref_ids.insert(name.to_string(), ids);
        let mut tags = std::collections::HashSet::new();
        crate::collect_raw_init_tags(init, &mut tags, &mut |e| self.sizeof_operand_type(e));
        self.init_tag_names.insert(name.to_string(), tags);
        Ok(())
    }

    /// The type of `sizeof`'s operand, as Elab's `ESizeof` records it
    /// (nothing else is kept: no string literal is named).
    fn sizeof_operand_type(&mut self, e: &Raw) -> Option<Type> {
        let e: &Raw = match e {
            Raw::Unary(op, inner) if op == "paren" => &**inner,
            other => other,
        };
        let (ns, nw) = (self.strings.len(), self.wstrings.len());
        self.sizeof_depth += 1;
        self.no_refs += 1;
        let ty = self.typeof_elab(e, |p, r| p.typeof_noeval(r));
        self.no_refs -= 1;
        self.sizeof_depth -= 1;
        for sl in self.strings.drain(ns..) {
            self.string_map.remove(&sl.bytes);
        }
        for (_, codes, k) in self.wstrings.drain(nw..) {
            self.wstring_map.remove(&(codes, k));
        }
        ty.ok()
    }
}
