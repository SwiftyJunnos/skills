-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

module

public import Core.Interp

/-!
# The C library entries of the slice

The library functions a translated C program calls: `abort()` (`<stdlib.h>`)
ends the program abnormally (SIGABRT on the pinned target), the outcome
`EXC abort`; `c::shl`, C's `<<` (below), which differs from the core's
`shl` (C++20's); and `c::clz`, `c::ctz`, the compiler's `__builtin_clz*` and
`__builtin_ctz*` (below); `c::add_overflow`, `c::sub_overflow`,
`c::mul_overflow`, `__builtin_add_overflow` and its kin (below); `c::uget`, `c::uset`, `c::uidx`, the object
representation of unions (below), and `c::ugetBE`, `c::usetBE` for a big-endian target; `c::ptr_off`, the offset of a walked
pointer into its array (`ptrOff`). Every other key is outside this table, so reaching it is `stuck`;
in particular `c::f64::…`, `double`, is not here but in `CLib.libF64` (`C.Lib.F64`), the
table the frontend names for a program that uses `double`.

The split keeps FloatLib, and the Mathlib it builds on, out of the constants `CLib.lib`
mentions: a statement about a program without `double` names `CLib.lib` only, and a
checker that re-checks every constant a statement reaches (a pinned theorem's export and
kernel replay) would otherwise re-check FloatLib's binary64 model and Mathlib's reals.
`C/Tests/LibClosure.lean` checks that `CLib.lib` reaches no FloatLib or Mathlib constant.
-/

@[expose] public section

namespace CLib
open Cxx

/-- `a << b` with `a` of kind `k` (the promoted left operand) and a count `b`
of any kind (C17 6.5.7p3-4): undefined for a count outside `0..width-1`; an
unsigned `a` gives `a * 2^b` modulo `2^width`; a signed `a` gives `a * 2^b`
if `a` is not negative and that is representable, else it is undefined (C++20
defines both; C17 does not). `none` is undefined behaviour. -/
def shl (k : IntKind) (a b : Int) : Option Int :=
  if b < 0 || b ≥ k.width then none
  else if k.signed then (if a < 0 then none else checked k (a * 2 ^ b.toNat))
  else some (k.wrap (a * 2 ^ b.toNat))

/-- `__builtin_clz`, `__builtin_clzl`, `__builtin_clzll` on an unsigned
argument of kind `k` (`unsigned int`, `unsigned long`, `unsigned long long`
after clang's conversion of the argument): the number of leading zero bits
of `z` in `k.width` bits, an `int`. Zero is undefined (clang's documentation;
the sanitized build reports "passing zero to __builtin_clz()"). `none` is
undefined behaviour. -/
def clz (k : IntKind) (z : Int) : Option Int :=
  if z ≤ 0 then none else some ((k.width : Int) - 1 - (Nat.log2 z.toNat : Int))

/-- `__builtin_ctz`, `__builtin_ctzl`, `__builtin_ctzll`: the number of
trailing zero bits of `z` (positive, of an unsigned kind).
Zero is undefined, as for `clz`. -/
def ctz (z : Int) : Option Int :=
  if z ≤ 0 then none else some (go z.toNat 0 128)
where
  /-- The trailing zeros of `n` (positive) counted from `acc`, with fuel
  for 128 bits, the widest kind. -/
  go (n acc : Nat) : Nat → Nat
    | 0 => acc
    | f + 1 => if n % 2 = 1 then acc else go (n / 2) (acc + 1) f

/-! ## Unions

A union value is its object representation: `.seq (.opt (.int .u8)) bs`, one
element per byte, `none` for a byte never written. A member of integer type
`k` at byte offset `off` is read and written in `k.width / 8` bytes, little
endian (the pinned target, x86-64): C17 6.5.2.3p3 and note 97 make a read of
another member than the last written reinterpret those bytes in the new type
(6.2.6.1; integer types have no padding bits on the target, so every byte
pattern is a value). A byte never written has an unspecified value; reading
it is `ub` here (stricter than C: a proof that a program has no `ub` also
proves it reads no such byte). Storing a value in a member makes the bytes
outside that member (the union's direct member containing the stored
object) unspecified (6.2.6.1p7): they become never written. A store into
a struct member, or into one of its fields, makes that struct's padding
bytes unspecified too (6.2.6.1p6): `uclear` makes them never written. -/

/-- A union byte: `some (some b)` written with `b`, `some none` never
written, `none` not a byte. -/
def byteOf : Val → Option (Option Nat)
  | .opt _ none => some none
  | .opt _ (some (.int .u8 b)) => if 0 ≤ b ∧ b < 256 then some (some b.toNat) else none
  | _ => none

/-- The little-endian number of the bytes `bs`: `none` if one is not a byte,
`some none` if one was never written. -/
def readLE : List Val → Option (Option Nat)
  | [] => some (some 0)
  | b :: rest => do
      let x ← byteOf b
      let r ← readLE rest
      pure (do let x ← x; let r ← r; pure (x + 256 * r))

/-- `n` written bytes of `z`, little endian. -/
def bytesLE : Nat → Nat → List Val
  | 0, _ => []
  | n + 1, z => .opt (.int .u8) (some (.int .u8 (z % 256 : Nat))) :: bytesLE n (z / 256)

/-- The member of kind `k` at byte offset `off` of the union bytes `bs`. -/
def uget (k : IntKind) (bs : List Val) (off : Int) : Except String (Option Int) :=
  let n := k.width / 8
  if off < 0 ∨ off + n > bs.length then .error "union access outside the object" else
  match readLE ((bs.drop off.toNat).take n) with
  | none => .error "union byte of another type"
  | some none => .ok none
  | some (some z) => .ok (some (k.wrap z))

/-- The union bytes `bs` with the object of kind `k` at byte offset `off`
set to `z`, inside the union's member occupying bytes `lo` to `hi`
(exclusive): the bytes outside it become never written (6.2.6.1p7). -/
def uset (k : IntKind) (bs : List Val) (z off lo hi : Int) : Option (List Val) :=
  let n := k.width / 8
  if off < lo ∨ off + n > hi ∨ lo < 0 ∨ hi > bs.length then none else
  let kept := (List.range bs.length).zip bs |>.map fun (j, b) =>
    if lo ≤ j ∧ j < hi then b else .opt (.int .u8) none
  some (kept.take off.toNat ++ bytesLE n (z % 2 ^ k.width).toNat ++ kept.drop (off.toNat + n))

/-! ### Big-endian object representation (`c2lhl.py --byte-order big`)

The same model with the bytes of each integer object in big-endian order
(most significant byte at the lowest address), for a translation made for a
big-endian target (README "Byte order"): the frontend then emits `c::ugetBE`
and `c::usetBE` instead of `c::uget` and `c::uset`; offsets, sizes and the
never-written rules are unchanged (`uclear`, `uidx` do not depend on the
order). -/

/-- The big-endian number of the bytes `bs`. -/
def readBE (bs : List Val) : Option (Option Nat) := readLE bs.reverse

/-- `n` written bytes of `z`, big endian. -/
def bytesBE (n z : Nat) : List Val := (bytesLE n z).reverse

/-- `uget` with big-endian bytes. -/
def ugetBE (k : IntKind) (bs : List Val) (off : Int) : Except String (Option Int) :=
  let n := k.width / 8
  if off < 0 ∨ off + n > bs.length then .error "union access outside the object" else
  match readBE ((bs.drop off.toNat).take n) with
  | none => .error "union byte of another type"
  | some none => .ok none
  | some (some z) => .ok (some (k.wrap z))

/-- `uset` with big-endian bytes. -/
def usetBE (k : IntKind) (bs : List Val) (z off lo hi : Int) : Option (List Val) :=
  let n := k.width / 8
  if off < lo ∨ off + n > hi ∨ lo < 0 ∨ hi > bs.length then none else
  let kept := (List.range bs.length).zip bs |>.map fun (j, b) =>
    if lo ≤ j ∧ j < hi then b else .opt (.int .u8) none
  some (kept.take off.toNat ++ bytesBE n (z % 2 ^ k.width).toNat ++ kept.drop (off.toNat + n))

/-- The union bytes `bs` with the `len` bytes from offset `off` never
written: the padding bytes of a struct member after a store into it, whose
values C leaves unspecified (6.2.6.1p6). -/
def uclear (bs : List Val) (off len : Int) : Option (List Val) :=
  if off < 0 ∨ len < 0 ∨ off + len > bs.length then none else
  some ((List.range bs.length).zip bs |>.map fun (j, b) =>
    if off ≤ j ∧ j < off + len then .opt (.int .u8) none else b)

/-- `__builtin_add_overflow(a, b, &r)`, `__builtin_sub_overflow`,
`__builtin_mul_overflow` (clang's and GCC's documentation): `a op b` is
computed on the mathematical integers, whatever the operands' kinds, and
stored in `r`, of kind `k`, wrapped modulo `2^width`; the result is whether
the exact value does not fit in `k`. Never undefined. Returns (overflowed,
the stored value). -/
def overflowOp (k : IntKind) (z : Int) : Bool × Int :=
  (!k.inRange z, k.wrap z)

/-- A pointer into an array of `len` elements formed at offset `o` (`p + k`,
`p++`, `&a[k]` of a walked pointer parameter, README "Pointer walks"):
C17 6.5.6p8 defines it only from the first element to one past the last;
anything else is undefined, even if it is never dereferenced. -/
def ptrOff (len : Nat) (o : Int) : Option Int :=
  if 0 ≤ o ∧ o ≤ len then some o else none

/-- The library table of translated C programs (`.lib "c::abort" []`). -/
def lib : Lib := fun f args =>
  match f, args with
  | "c::abort", [] => throw (.fault "abort")
  -- <ctype.h> in the C locale (the locale at program startup, C17 7.11.1.1p4;
  -- the slice has no setlocale): glibc's value, the class bit of its table
  -- (_ISdigit = 2048, _ISspace = 8192) or 0. An argument that is neither EOF
  -- nor representable as unsigned char is undefined (C17 7.4p1).
  | "c::isdigit", [.int _ c] =>
    if c = -1 ∨ (0 ≤ c ∧ c ≤ 255) then pure (.int .i32 (if 48 ≤ c ∧ c ≤ 57 then 2048 else 0))
    else throw (.ub "isdigit of a value neither EOF nor an unsigned char")
  | "c::isspace", [.int _ c] =>
    if c = -1 ∨ (0 ≤ c ∧ c ≤ 255) then pure (.int .i32 (if c = 32 ∨ (9 ≤ c ∧ c ≤ 13) then 8192 else 0))
    else throw (.ub "isspace of a value neither EOF nor an unsigned char")
  | "c::shl", [.int k a, .int _ b] => match shl k a b with
    | some z => pure (.int k z)
    | none => throw (.ub "left shift")
  | "c::clz", [.int k z] => if k.signed then throw (.stuck "c::clz of a signed kind") else
    match clz k z with
    | some r => pure (.int .i32 r)
    | none => throw (.ub "__builtin_clz of zero")
  | "c::ctz", [.int k z] => if k.signed then throw (.stuck "c::ctz of a signed kind") else
    match ctz z with
    | some r => pure (.int .i32 r)
    | none => throw (.ub "__builtin_ctz of zero")
  | "c::uget", [.int k _, .seq _ bs, .int _ off] => match uget k bs off with
    | .error e => throw (.stuck e)
    | .ok none => throw (.ub "read of union bytes never written")
    | .ok (some z) => pure (.int k z)
  | "c::uset", [.seq t bs, .int k z, .int _ off, .int _ lo, .int _ hi] => match uset k bs z off lo hi with
    | some bs' => pure (.seq t bs')
    | none => throw (.stuck "union access outside the object")
  | "c::ugetBE", [.int k _, .seq _ bs, .int _ off] => match ugetBE k bs off with
    | .error e => throw (.stuck e)
    | .ok none => throw (.ub "read of union bytes never written")
    | .ok (some z) => pure (.int k z)
  | "c::usetBE", [.seq t bs, .int k z, .int _ off, .int _ lo, .int _ hi] => match usetBE k bs z off lo hi with
    | some bs' => pure (.seq t bs')
    | none => throw (.stuck "union access outside the object")
  | "c::uclear", [.seq t bs, .int _ off, .int _ len] => match uclear bs off len with
    | some bs' => pure (.seq t bs')
    | none => throw (.stuck "union access outside the object")
  -- An element of an array member of a union: the index `i` checked against
  -- the length `n` (out of range is undefined), times the element size.
  | "c::uidx", [.int _ i, .int _ n, .int _ esz] =>
    if 0 ≤ i ∧ i < n then pure (.int .i64 (i * esz)) else throw (.ub "union array index out of range")
  -- The overflow builtins: the operands' values, and a value of the
  -- result's kind (its kind only is used). The record holds the flag and
  -- the value stored through the result pointer.
  | "c::add_overflow", [.int _ a, .int _ b, .int k _] =>
    let (o, z) := overflowOp k (a + b)
    pure (.record "$ovf" [.bool o, .int k z])
  | "c::sub_overflow", [.int _ a, .int _ b, .int k _] =>
    let (o, z) := overflowOp k (a - b)
    pure (.record "$ovf" [.bool o, .int k z])
  | "c::mul_overflow", [.int _ a, .int _ b, .int k _] =>
    let (o, z) := overflowOp k (a * b)
    pure (.record "$ovf" [.bool o, .int k z])
  -- A walked pointer's new offset into its array (`ptrOff`).
  | "c::ptr_off", [.seq _ vs, .int _ o] => match ptrOff vs.length o with
    | some z => pure (.int .i128 z)
    | none => throw (.ub "pointer outside its array")
  | _, _ => throw (.stuck s!"no C library function {f}")

end CLib
