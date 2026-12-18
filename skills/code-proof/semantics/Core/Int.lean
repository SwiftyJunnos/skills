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

/-!
# Integer types and arithmetic of the C++ slice

C++20 on the pinned target (x86_64, LP64; `Languages/Cpp/oracle.toml`). Every
integer value is a mathematical integer inside its type's range. Usual
arithmetic conversions and promotions are explicit in translated programs (A1),
so binary operators here take two operands of the same kind; only the right
operand of a shift may differ.

What is undefined behaviour in C++ is `none` here (A3): signed overflow,
division or remainder by zero, `min / -1`, and shifts by a negative count or by
at least the width. Unsigned arithmetic wraps; conversion to a
signed type is modulo 2ⁿ ([conv.integral], C++20); `>>` of a negative value is
arithmetic and `<<` of a negative value is defined ([expr.shift], C++20).
-/

@[expose] public section

namespace Cxx

/-- The integer kinds the slice admits. `char` is `i8` (`-fsigned-char`);
`int` is `i32`; `long`, `long long`, `int64_t` are `i64`; `size_t` is `u64`. -/
inductive IntKind where
  | i8 | i16 | i32 | i64 | i128
  | u8 | u16 | u32 | u64 | u128
  deriving Repr, DecidableEq, Inhabited

namespace IntKind

def width : IntKind → Nat
  | i8 | u8 => 8
  | i16 | u16 => 16
  | i32 | u32 => 32
  | i64 | u64 => 64
  | i128 | u128 => 128

def signed : IntKind → Bool
  | i8 | i16 | i32 | i64 | i128 => true
  | _ => false

def min (k : IntKind) : Int :=
  if k.signed then -(2 ^ (k.width - 1) : Int) else 0

def max (k : IntKind) : Int :=
  if k.signed then (2 ^ (k.width - 1) : Int) - 1 else (2 ^ k.width : Int) - 1

def inRange (k : IntKind) (z : Int) : Bool := k.min ≤ z && z ≤ k.max

/-- The unique value of kind `k` congruent to `z` modulo 2^width. -/
def wrap (k : IntKind) (z : Int) : Int :=
  let m : Int := 2 ^ k.width
  let r := z % m
  if k.signed && r > k.max then r - m else r

end IntKind

/-- An arithmetic result: `none` is undefined behaviour. -/
def checked (k : IntKind) (z : Int) : Option Int :=
  if k.signed then (if k.inRange z then some z else none) else some (k.wrap z)

inductive BinOp where
  | add | sub | mul | div | rem | shl | shr | band | bor | bxor
  deriving Repr, DecidableEq, Inhabited

/-- A bitwise operation on the two's-complement representation of kind `k`. -/
def bitwise (k : IntKind) (f : BitVec k.width → BitVec k.width → BitVec k.width)
    (a b : Int) : Int :=
  let r := f (BitVec.ofInt k.width a) (BitVec.ofInt k.width b)
  if k.signed then r.toInt else r.toNat

/-- `e₁ op e₂` with both operands of kind `k` (for shifts, `b` is the right
operand's value, of any kind). `none` is undefined behaviour. -/
def binop (k : IntKind) : BinOp → Int → Int → Option Int
  | .add, a, b => checked k (a + b)
  | .sub, a, b => checked k (a - b)
  | .mul, a, b => checked k (a * b)
  | .div, a, b =>
      if b = 0 then none
      else if k.signed && a = k.min && b = -1 then none
      else checked k (a.tdiv b)
  | .rem, a, b =>
      if b = 0 then none
      else if k.signed && a = k.min && b = -1 then none
      else checked k (a.tmod b)
  | .shl, a, b =>
      if b < 0 || b ≥ k.width then none
      else some (k.wrap (a * 2 ^ b.toNat))
  | .shr, a, b =>
      if b < 0 || b ≥ k.width then none
      else some (a / 2 ^ b.toNat)   -- floor division: arithmetic shift for negative `a`
  | .band, a, b => some (bitwise k (· &&& ·) a b)
  | .bor, a, b => some (bitwise k (· ||| ·) a b)
  | .bxor, a, b => some (bitwise k (· ^^^ ·) a b)

/-- Unary minus. -/
def negate (k : IntKind) (a : Int) : Option Int := checked k (-a)

/-- `~a`. -/
def complement (k : IntKind) (a : Int) : Int := k.wrap (-a - 1)

/-- Integral conversion to `k` ([conv.integral]): always defined in C++20. -/
def convert (k : IntKind) (z : Int) : Int := k.wrap z

end Cxx
