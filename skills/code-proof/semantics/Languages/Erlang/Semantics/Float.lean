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

/-! IEEE 754 binary64 for Erlang floats, as bit patterns (`Nat` below 2^64).

Erlang floats are always finite: an operation whose IEEE result is an infinity or a NaN
raises `badarith` instead. Every operation here computes the exact rational result of its
(finite) operands and rounds it once, to nearest with ties to even, which is the IEEE
definition of a correctly rounded `+ - * /` and of an integer-to-float conversion.
Kernel-evaluable: only `Nat`/`Int` arithmetic, shifts and `log2`. -/

@[expose] public section

namespace Erlang.F64

/-- `(-1)^sign * mant * 2^exp`. -/
structure Exact where
  sign : Bool
  mant : Nat
  exp : Int
  deriving Repr, Inhabited

def signBit : Nat := 2 ^ 63

/-- Decode a finite bit pattern; none for an infinity or a NaN (exponent field 2047). -/
def decode (b : Nat) : Option Exact :=
  let s := b / signBit % 2 == 1
  let e : Nat := b / 2 ^ 52 % 2048
  let f := b % 2 ^ 52
  if e == 2047 then none
  else if e == 0 then some ⟨s, f, -1074⟩
  else some ⟨s, 2 ^ 52 + f, ((e : Nat) : Int) - 1075⟩

def isZero (b : Nat) : Bool := b % signBit == 0
def isNeg (b : Nat) : Bool := b / signBit % 2 == 1

/-- `num * 2^k` and `den * 2^-k`, the scaled numerator and denominator. -/
def scale (num den : Nat) (k : Int) : Nat × Nat :=
  if 0 ≤ k then (num * 2 ^ k.toNat, den) else (num, den * 2 ^ k.natAbs)

/-- Round `num / den` (num > 0, den > 0) at scale `k`: the integer nearest to
`num * 2^k / den`, ties to even. -/
def roundAt (num den : Nat) (k : Int) : Nat :=
  let (n, d) := scale num den k
  let q := n / d
  let r := n % d
  if 2 * r > d || (2 * r == d && q % 2 == 1) then q + 1 else q

/-- Round the positive rational `num / den` to binary64; none when it rounds to
infinity (at or above 2^1024 after rounding). -/
def roundPos (num den : Nat) : Option Nat :=
  -- E: the binary exponent of num/den, from the logs (adjusted by one at most).
  let e0 : Int := (num.log2 : Int) - (den.log2 : Int)
  let e : Int :=
    let (n, d) := scale num den (-e0)   -- n/d = num/den * 2^-e0, in [1/2, 2)
    if n < d then e0 - 1 else e0
  if e < -1022 then
    -- subnormal range: multiples of 2^-1074 (a rounded 2^52 is the least normal: same bits)
    some (roundAt num den 1074)
  else
    let m := roundAt num den (52 - e)   -- in [2^52, 2^53]
    let (m, e) := if m == 2 ^ 53 then (2 ^ 52, e + 1) else (m, e)
    if e > 1023 then none
    else some ((e + 1023).toNat * 2 ^ 52 + (m - 2 ^ 52))

/-- Round the signed rational `sign * num / den`; a zero keeps the given sign. -/
def round (sign : Bool) (num den : Nat) : Option Nat :=
  if num == 0 then some (if sign then signBit else 0)
  else (roundPos num den).map fun b => if sign then b + signBit else b

/-- The exact value as a fraction `num / den` with the sign apart. -/
def frac (x : Exact) : Nat × Nat :=
  if 0 ≤ x.exp then (x.mant * 2 ^ x.exp.toNat, 1) else (x.mant, 2 ^ x.exp.natAbs)

/-- `float(Z)` for an integer: none at or above 2^1024 after rounding. -/
def ofInt (z : Int) : Option Nat := round (z < 0) z.natAbs 1

/-- `trunc(F)`: the integer part, toward zero (exact). -/
def trunc (b : Nat) : Option Int := do
  let x ← decode b
  let (n, d) := frac x
  let q : Int := (n / d : Nat)
  pure (if x.sign then -q else q)

/-- `round(F)`: the nearest integer, halves away from zero (exact). -/
def roundHalfAway (b : Nat) : Option Int := do
  let x ← decode b
  let (n, d) := frac x
  let q : Int := ((2 * n + d) / (2 * d) : Nat)
  pure (if x.sign then -q else q)

/-- A finite binary64 bit pattern. -/
def isFinite (b : Nat) : Bool := b < 2 ^ 64 && (decode b).isSome

def mul (a b : Nat) : Option Nat := do
  let x ← decode a
  let y ← decode b
  let (n1, d1) := frac x
  let (n2, d2) := frac y
  round (x.sign != y.sign) (n1 * n2) (d1 * d2)

/-- none also for a zero divisor (Erlang raises badarith). -/
def div (a b : Nat) : Option Nat := do
  let x ← decode a
  let y ← decode b
  let (n1, d1) := frac x
  let (n2, d2) := frac y
  if n2 == 0 then none
  else round (x.sign != y.sign) (n1 * d2) (d1 * n2)

/-- Sum of signed fractions; an exact zero is +0.0 except (-0.0) + (-0.0). -/
def add (a b : Nat) : Option Nat := do
  let x ← decode a
  let y ← decode b
  let (n1, d1) := frac x
  let (n2, d2) := frac y
  let s : Int := (if x.sign then -1 else 1) * (n1 * d2 : Nat) + (if y.sign then -1 else 1) * (n2 * d1 : Nat)
  if s == 0 then some (if x.sign && y.sign then signBit else 0)
  else round (s < 0) s.natAbs (d1 * d2)

def neg (a : Nat) : Nat := if isNeg a then a - signBit else a + signBit

def sub (a b : Nat) : Option Nat := add a (neg b)

end Erlang.F64
