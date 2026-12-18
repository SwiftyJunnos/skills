/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`lib/Floats.v` of CompCert 3.17.

Original notice of CompCert 3.17 `lib/Floats.v`, verbatim:

(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*          Jacques-Henri Jourdan, INRIA Paris-Rocquencourt            *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the GNU Lesser General Public License as        *)
(*  published by the Free Software Foundation, either version 2.1 of   *)
(*  the License, or  (at your option) any later version.               *)
(*  This file is also distributed under the terms of the               *)
(*  INRIA Non-Commercial License Agreement.                            *)
(*                                                                     *)
(* *********************************************************************)

MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file was translated from Coq into Lean 4
and modified (adapted to Lean 4, with definitions and proofs added or changed for the port) for
the CompCert port of the development repository of this package; changes made
from 2026-08-31 to 2026-10-27 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Lib.Integers

/-!
# Port of `lib/Floats.v`

CompCert builds its floats on Flocq (`binary64` / `binary32`, ~24 000 lines of
Coq in the dependency cone of `Cexec`).  Lean's `Float` and `Float32` *are*
IEEE-754 binary64 / binary32 with round-to-nearest-even, so the arithmetic
collapses to native operations here -- but the *representation* cannot.

**Why a `CFloat` is a bit pattern and not a Lean `Float`.**  Lean's runtime
canonicalises NaNs on both sides of the bit-level conversion.  In
`libleanshared.so`:

```
lean_float_of_bits:  movq %rdi,%xmm1 ; cmpunordsd %xmm1,%xmm0   (is it a NaN?)
                     andpd / andnpd / orpd ...                  (if so, substitute
                                                                 the default NaN)
lean_float_to_bits:  the same test and the same substitution
```

so `(Float.ofBits 0xfff8123456789abc).toBits = 0x7ff8000000000000`: a Lean
`Float` cannot hold the sign or the payload of a NaN.  Flocq specifies all
three of `Bopp` (negation), `Babs` (absolute value) and `Bconv` (single <->
double) exactly on NaNs, so delegating them would be wrong.  A `CFloat` is
therefore its IEEE bit pattern, and the native `Float` is used only to compute,
never to carry a value.

**The single/double conversions are bit-level Lean code** (`toSingleBitsNonNaN`,
`ofSingleBitsNonNaN`, branch `scm/port-e2e2`).  In Lean 4.33 the arithmetic
of `Float`/`Float32` is defined in the logic by Lean core's IEEE model
(`Float.Model`), so the kernel evaluates it, but `Float.toFloat32` and
`Float32.toFloat` are `opaque`: delegating `to_single`/`of_single` to them left
those conversions uninterpreted in proofs.  Double -> single rounds to nearest,
ties to even, with overflow to infinity; single -> double is exact; NaNs are
handled as before.  Both are checked against Flocq by `tools/floatopscheck.sh`.

One implementation caveat remains:

* **`to_int` and friends** are *partial*: `ZofB_range` truncates towards zero
  and fails on NaN, infinities and out-of-range values.  Native
  `Float.toUInt64` has undefined behaviour there, so `truncToInt` below decodes
  the bit pattern and computes the exact integer.
-/

namespace CompCert

/-- CompCert's `float`, i.e. Flocq `binary64`, as its IEEE bit pattern. -/
structure CFloat where
  ofBits ::
  bits : I64
  deriving Repr, DecidableEq, Inhabited

/-- CompCert's `float32`, i.e. Flocq `binary32`, as its IEEE bit pattern. -/
structure CFloat32 where
  ofBits ::
  bits : I32
  deriving Repr, DecidableEq, Inhabited

/-- CompCert's `cmp_of_comparison`, mapping a partial IEEE comparison result to
    a boolean.  Unordered (`none`) answers `false` for everything but `Cne`. -/
def cmpOfComparison (c : Comparison) (x : Option Ordering) : Bool :=
  match c with
  | .Ceq => x == some .eq
  | .Cne => x != some .eq
  | .Clt => x == some .lt
  | .Cle => x == some .lt || x == some .eq
  | .Cgt => x == some .gt
  | .Cge => x == some .gt || x == some .eq

/-- CompCert's `ordered_of_comparison`. -/
@[inline] def orderedOfComparison (x : Option Ordering) : Bool := x.isSome

/-- Comparison core shared by binary32 and binary64.  The inputs are the NaN
    and sign bits and the sign-stripped IEEE magnitudes. -/
def compareBits (xNaN yNaN xSign ySign : Bool)
    (xMagnitude yMagnitude : Nat) : Option Ordering :=
  if xNaN = true ∨ yNaN = true then none
  else if xMagnitude = 0 ∧ yMagnitude = 0 then some .eq
  else if xSign ≠ ySign then if xSign then some .lt else some .gt
  else if xMagnitude < yMagnitude then if xSign then some .gt else some .lt
  else if xMagnitude = yMagnitude then some .eq
  else if xSign then some .lt else some .gt

/-! ## Crossing between the bit pattern and the native float -/

namespace CFloat

@[inline] def toBits (x : CFloat) : I64 := x.bits

/-- The Lean `Float` with this bit pattern.  A NaN comes back canonicalised (see
    the note above), so this is for computing only. -/
@[inline] def toNative (x : CFloat) : Float := _root_.Float.ofBits (UInt64.ofNat x.bits.toNat)

@[inline] def ofNative (x : Float) : CFloat :=
  ofBits (BitVec.ofNat 64 (_root_.Float.toBits x).toNat)

/-- Is this bit pattern a NaN?  Read off the bits, not from `Float.isNaN`. -/
@[inline] def isNaN (x : CFloat) : Bool :=
  let b := x.bits.toNat
  ((b >>> 52) &&& 0x7FF == 0x7FF) && (b &&& 0xFFFFFFFFFFFFF != 0)

end CFloat

namespace CFloat32

@[inline] def toBits (x : CFloat32) : I32 := x.bits

@[inline] def toNative (x : CFloat32) : Float32 :=
  _root_.Float32.ofBits (UInt32.ofNat x.bits.toNat)

@[inline] def ofNative (x : Float32) : CFloat32 :=
  ofBits (BitVec.ofNat 32 (_root_.Float32.toBits x).toNat)

@[inline] def isNaN (x : CFloat32) : Bool :=
  let b := x.bits.toNat
  ((b >>> 23) &&& 0xFF == 0xFF) && (b &&& 0x7FFFFF != 0)

end CFloat32

/-! ## Double-precision -/

namespace CFloat

@[inline] def zero : CFloat := ofBits 0
@[inline] def two : CFloat := ofBits 0x4000000000000000

/-- CompCert's `Float.eq_dec`, i.e. *structural* equality on the Flocq value
    (`Beq_dec`): it separates `+0.0` from `-0.0` and distinguishes NaN
    payloads. -/
@[inline] def eqDec (x y : CFloat) : Bool := x.bits == y.bits

/-- CompCert's `Float.neg`, i.e. Flocq's `Bopp` with `neg_nan`
    (`lib/Floats.v:209`): flip the sign bit and change nothing else, a NaN's
    payload included. -/
@[inline] def neg (x : CFloat) : CFloat := ofBits (x.bits ^^^ 0x8000000000000000)

/-- CompCert's `Float.abs`, i.e. Flocq's `Babs` with `abs_nan`: clear the sign
    bit.  Note that `if x < 0.0 then -x else x` is *not* this -- it leaves
    `-0.0` and negative NaNs alone. -/
@[inline] def abs (x : CFloat) : CFloat := ofBits (x.bits &&& 0x7FFFFFFFFFFFFFFF)

/-- Recognize the finite powers of two whose reciprocal is exactly
representable.  This is the executable counterpart of Flocq's
`Bexact_inverse`, used by instruction selection. -/
def exactInverse (x : CFloat) : Option CFloat :=
  let b := x.bits.toNat
  let sign := b &&& 0x8000000000000000
  let exp := (b >>> 52) &&& 0x7ff
  let frac := b &&& 0xfffffffffffff
  if exp == 0 then none
  else if exp < 2046 && frac == 0 then
    some (.ofBits (BitVec.ofNat 64 (sign ||| ((2046 - exp) <<< 52))))
  else none

/-! ### Choosing the payload of a NaN result

`Bplus`, `Bminus`, `Bmult`, `Bdiv` and `Bsqrt` all take their NaN result from
`build_nan (binop_nan x y)` (resp. `unop_nan x`), never from the hardware:

```coq
cons_pl x l    = match x with B754_nan s p _ => (s,p) :: l | _ => l end
binop_nan x y  = quiet_nan_64 (choose_nan_64 (cons_pl x (cons_pl y [])))
unop_nan  x    = quiet_nan_64 (choose_nan_64 (cons_pl x []))
choose_nan l = the head of l, or the architecture's default for an empty list
```

On x86-64, `choose_nan_64` returns the first NaN argument without giving
signaling NaNs priority, and `default_nan_64` has sign `true`.  The payload is
the low 52 bits and quieting sets bit 51. -/

/-- The sign and payload of a NaN bit pattern, i.e. Flocq's `B754_nan s p`. -/
@[inline] def nanParts (x : CFloat) : Bool × Nat :=
  let b := x.bits.toNat
  (b >>> 63 == 1, b &&& 0xFFFFFFFFFFFFF)

/-- A binary64 payload is signaling when its quiet bit is clear. -/
@[inline] def isSignalingPayload (p : Nat) : Bool := (p >>> 51) &&& 1 == 0

/-- `Float.quiet_nan_64_payload`. -/
@[inline] def quietPayload (p : Nat) : Nat := (p ||| (1 <<< 51)) &&& 0xFFFFFFFFFFFFF

/-- `Float.quiet_nan_64 (s, p)`. -/
@[inline] def quietNaN (s : Bool) (p : Nat) : CFloat :=
  ofBits (BitVec.ofNat 64
    ((if s then 1 <<< 63 else 0) ||| (0x7FF <<< 52) ||| quietPayload p))

/-- `Float.default_nan_64`. -/
def defaultNaN : CFloat := quietNaN Archi.defaultNaN64.1 Archi.defaultNaN64.2

/-- `Archi.choose_nan_64`. -/
def chooseNaN (l : List (Bool × Nat)) : Bool × Nat := Archi.chooseNaN64 l

/-- `Float.cons_pl`. -/
@[inline] def consPl (x : CFloat) (l : List (Bool × Nat)) : List (Bool × Nat) :=
  if x.isNaN then x.nanParts :: l else l

/-- `Float.binop_nan`. -/
def binopNaN (x y : CFloat) : CFloat :=
  let (s, p) := chooseNaN (consPl x (consPl y []))
  quietNaN s p

/-- `Float.unop_nan`. -/
def unopNaN (x : CFloat) : CFloat :=
  let (s, p) := chooseNaN (consPl x [])
  quietNaN s p

/-- The result of a binary operation: the IEEE value, except that a NaN result
    is `binop_nan`, not the hardware's.  This covers both ways `Bplus` &co. can
    produce one -- an operand that is a NaN, whose payload propagates, and an
    invalid operation on non-NaN operands (`inf - inf`, `0 * inf`, `0 / 0`),
    where `cons_pl` yields the empty list and `choose_nan` falls back on
    `default_nan_64`.  The hardware must not be trusted here even in the second
    case: x86's `sqrtsd` of a negative returns the *negative* quiet NaN, so
    delegating would diverge on a host whose invalid-operation NaN is not the
    positive one. -/
@[inline] def binopResult (x y : CFloat) (native : Float) : CFloat :=
  let r := ofNative native
  if r.isNaN then binopNaN x y else r

@[inline] def add (x y : CFloat) : CFloat := binopResult x y (x.toNative + y.toNative)
@[inline] def sub (x y : CFloat) : CFloat := binopResult x y (x.toNative - y.toNative)
/-- Multiplication by exactly `2.0` is the same correctly-rounded IEEE
    operation as self-addition.  Making the CompCert `mul2_add` identity
    computational avoids importing the much larger Flocq proof. -/
@[inline] def mul (x y : CFloat) : CFloat :=
  if eqDec y two then add x x
  else if eqDec x two then add y y
  else binopResult x y (x.toNative * y.toNative)
/-- IEEE division.  On the exact-power-of-two domain recognized above,
CompCert's Flocq theorem identifies division with multiplication by the exact
reciprocal; making that case computational exposes the theorem by reduction.
All other inputs retain the native IEEE implementation. -/
@[inline] def div (x y : CFloat) : CFloat :=
  match exactInverse y with
  | some inv => mul x inv
  | none => binopResult x y (x.toNative / y.toNative)

/-- `Bsqrt` with `unop_nan`; see `binopResult`. -/
@[inline] def sqrt (x : CFloat) : CFloat :=
  let r := ofNative x.toNative.sqrt
  if r.isNaN then unopNaN x else r

-- `Bfma` needs `Archi.fma_order` as well, but no active x86 builtin reaches
-- it: the x86 platform table contains only `fmin` and `fmax`.

/-- CompCert's `Float.compare` (`Bcompare`), computed from the IEEE bit
    patterns.  NaNs are unordered, the two signed zeroes compare equal, and
    the order of magnitudes is reversed for negative numbers. -/
def compare (x y : CFloat) : Option Ordering :=
  let xb := x.bits.toNat
  let yb := y.bits.toNat
  let xm := xb &&& 0x7FFFFFFFFFFFFFFF
  let ym := yb &&& 0x7FFFFFFFFFFFFFFF
  let xs := xb >>> 63 == 1
  let ys := yb >>> 63 == 1
  compareBits x.isNaN y.isNaN xs ys xm ym

@[inline] def cmp (c : Comparison) (x y : CFloat) : Bool := cmpOfComparison c (compare x y)
@[inline] def ordered (x y : CFloat) : Bool := orderedOfComparison (compare x y)

@[inline] def fromWords (hi lo : I32) : CFloat := ofBits (Wrd.ofwords hi lo)

/-- Exact truncation towards zero, i.e. Flocq's `ZofB`.
    `none` on NaN and infinities. -/
def truncToInt (x : CFloat) : Option Int :=
  let b := x.bits.toNat
  let s := b >>> 63
  let e := (b >>> 52) &&& 0x7FF
  let m := b &&& 0xFFFFFFFFFFFFF
  if e == 0x7FF then none                      -- NaN or infinity
  else
    let mag : Int :=
      if e == 0 then 0                         -- subnormal: |x| < 1
      else
        let sig : Int := (0x10000000000000 + m : Nat)
        let ex : Int := (e : Int) - 1075
        if ex ≥ 0 then sig * twoPowerNat ex.toNat
        else zdiv sig (twoPowerNat (-ex).toNat) -- sig >= 0, so floor = trunc
    some (if s == 1 then -mag else mag)

/-- Flocq's `ZofB_range`. -/
def truncToIntRange (x : CFloat) (lo hi : Int) : Option Int :=
  match truncToInt x with
  | none => none
  | some z => if lo ≤ z && z ≤ hi then some z else none

def toInt (x : CFloat) : Option I32 :=
  (truncToIntRange x (Wrd.minSigned 32) (Wrd.maxSigned 32)).map (Wrd.repr 32)
def toIntu (x : CFloat) : Option I32 :=
  (truncToIntRange x 0 (Wrd.maxUnsigned 32)).map (Wrd.repr 32)
def toLong (x : CFloat) : Option I64 :=
  (truncToIntRange x (Wrd.minSigned 64) (Wrd.maxSigned 64)).map (Wrd.repr 64)
def toLongu (x : CFloat) : Option I64 :=
  (truncToIntRange x 0 (Wrd.maxUnsigned 64)).map (Wrd.repr 64)

@[inline] def ofInt (n : I32) : CFloat :=
  if n == (2 : I32) then two else ofNative (Float.ofInt (Wrd.signed n))
@[inline] def ofIntu (n : I32) : CFloat := ofNative (Float.ofInt (Wrd.unsigned n))
@[inline] def ofLong (n : I64) : CFloat := ofNative (Float.ofInt (Wrd.signed n))
@[inline] def ofLongu (n : I64) : CFloat := ofNative (Float.ofInt (Wrd.unsigned n))

/-- Number of bits of `n` (`0` for `0`), by structural recursion on a fuel
of 64 steps: kernel-evaluable (no well-founded recursion).  Used only on
significands below `2^53`. -/
def bitLength (n : Nat) : Nat :=
  go 64 n 0
where
  go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, n, acc => if n == 0 then acc else go fuel (n >>> 1) (acc + 1)

/-- `sig / 2^shift` rounded to nearest, ties to even. -/
def roundShiftNE (sig shift : Nat) : Nat :=
  if shift == 0 then sig
  else
    let q := sig >>> shift
    let rem := sig - (q <<< shift)
    let half := 1 <<< (shift - 1)
    if rem > half || (rem == half && q % 2 == 1) then q + 1 else q

/-- Bit pattern of the binary32 number nearest (ties to even) to
`(-1)^s * sig * 2^exp`, overflowing to infinity: IEEE 754 rounding of a
finite value, as Flocq's `Bconv` to binary32 on non-NaN inputs. -/
def roundToSingleBits (s : Nat) (sig : Nat) (exp : Int) : Nat :=
  if sig == 0 then s <<< 31
  else
    let lead : Int := exp + (bitLength sig : Int) - 1
    let qexp0 : Int := max (lead - 23) (-149)
    -- `qexp0 ≥ exp` on every input from a binary64 (53-bit significand) or a
    -- 64-bit integer; the left shift covers the general case exactly.
    let q0 := if qexp0 ≥ exp then roundShiftNE sig (qexp0 - exp).toNat
              else sig <<< (exp - qexp0).toNat
    let (q, qexp) := if q0 == (1 <<< 24) then ((1 <<< 23 : Nat), qexp0 + 1) else (q0, qexp0)
    if q ≥ (1 <<< 23) then
      let e32 := qexp + 150
      if e32 ≥ 255 then (s <<< 31) ||| (0xFF <<< 23)
      else (s <<< 31) ||| (e32.toNat <<< 23) ||| (q - (1 <<< 23))
    else (s <<< 31) ||| q

/-- Bit-level conversion of a non-NaN binary64 to binary32 (round to
nearest, ties to even; overflow to infinity).  Replaces the runtime's
`Float.toFloat32`, which is `opaque` in the logic. -/
def toSingleBitsNonNaN (b : Nat) : Nat :=
  let s := b >>> 63
  let e := (b >>> 52) &&& 0x7FF
  let m := b &&& 0xFFFFFFFFFFFFF
  if e == 0x7FF then (s <<< 31) ||| (0xFF <<< 23)          -- infinity
  else if e == 0 then roundToSingleBits s m (-1074)        -- zero or subnormal
  else roundToSingleBits s (0x10000000000000 + m) ((e : Int) - 1075)

/-- Bit-level conversion of a non-NaN binary32 to binary64 (exact).
Replaces the runtime's `Float32.toFloat`, which is `opaque` in the logic. -/
def ofSingleBitsNonNaN (b : Nat) : Nat :=
  let s := b >>> 31
  let e := (b >>> 23) &&& 0xFF
  let m := b &&& 0x7FFFFF
  if e == 0xFF then (s <<< 63) ||| (0x7FF <<< 52)          -- infinity
  else if e == 0 then
    if m == 0 then s <<< 63                                 -- signed zero
    else                                                    -- subnormal: normal in binary64
      let k := bitLength m - 1
      (s <<< 63) ||| ((k + 874) <<< 52) ||| ((m - (1 <<< k)) <<< (52 - k))
  else (s <<< 63) ||| ((e + 896) <<< 52) ||| (m <<< 29)

/-- CompCert's `Float.of_single`, i.e. `Bconv` with `of_single_nan`.  On x86-64
    (`Archi.float_conversion_default_nan = false`,
    `Archi.float_of_single_preserves_sNaN = false`) a NaN keeps its sign, its
    payload is shifted left by 29 bits (`expand_nan_payload`) and quieted
    (`quiet_nan_64`).  Everything else is the exact widening. -/
def ofSingle (f : CFloat32) : CFloat :=
  if f.isNaN then
    if Archi.floatConversionDefaultNaN then defaultNaN
    else
      let b := f.bits.toNat
      let s := b >>> 31
      let expanded := ((b &&& 0x7FFFFF) <<< 29) &&& 0xFFFFFFFFFFFFF
      let p := if Archi.floatOfSinglePreservesSNaN then expanded
        else quietPayload expanded
      ofBits (BitVec.ofNat 64 ((s <<< 63) ||| (0x7FF <<< 52) ||| p))
  else ofBits (BitVec.ofNat 64 (ofSingleBitsNonNaN f.bits.toNat))

/-- CompCert's `Float.to_single`, i.e. `Bconv` with `to_single_nan`: a NaN keeps
    its sign, and its payload is quieted (`quiet_nan_64_payload`), shifted right
    by 29 bits (`reduce_nan_payload`) and quieted again in 32-bit form
    (`quiet_nan_32`). -/
def toSingle (f : CFloat) : CFloat32 :=
  if f.isNaN then
    if Archi.floatConversionDefaultNaN then
      let (s, p) := Archi.defaultNaN32
      let q := (p ||| (1 <<< 22)) &&& 0x7FFFFF
      CFloat32.ofBits (BitVec.ofNat 32
        ((if s then 1 <<< 31 else 0) ||| (0xFF <<< 23) ||| q))
    else
      let b := f.bits.toNat
      let s := b >>> 63
      let q := quietPayload (b &&& 0xFFFFFFFFFFFFF)
      let p := ((q >>> 29) ||| (1 <<< 22)) &&& 0x7FFFFF
      CFloat32.ofBits (BitVec.ofNat 32 ((s <<< 31) ||| (0xFF <<< 23) ||| p))
  else CFloat32.ofBits (BitVec.ofNat 32 (toSingleBitsNonNaN f.bits.toNat))

end CFloat

/-! ## Single-precision -/

namespace CFloat32

@[inline] def zero : CFloat32 := ofBits 0
@[inline] def two : CFloat32 := ofBits 0x40000000
@[inline] def eqDec (x y : CFloat32) : Bool := x.bits == y.bits

/-- CompCert's `Float32.neg` (`Bopp` with `neg_nan`); see `CFloat.neg`. -/
@[inline] def neg (x : CFloat32) : CFloat32 := ofBits (x.bits ^^^ 0x80000000)

/-- CompCert's `Float32.abs` (`Babs` with `abs_nan`); see `CFloat.abs`. -/
@[inline] def abs (x : CFloat32) : CFloat32 := ofBits (x.bits &&& 0x7FFFFFFF)

/-- Binary32 counterpart of `CFloat.exactInverse`. -/
def exactInverse (x : CFloat32) : Option CFloat32 :=
  let b := x.bits.toNat
  let sign := b &&& 0x80000000
  let exp := (b >>> 23) &&& 0xff
  let frac := b &&& 0x7fffff
  if exp == 0 then none
  else if exp < 254 && frac == 0 then
    some (.ofBits (BitVec.ofNat 32 (sign ||| ((254 - exp) <<< 23))))
  else none

/-! The same x86-64 first-NaN policy as for `binary64`: the payload is the low
    23 bits, quieting sets bit 22, and the default NaN has sign `true`. -/

@[inline] def nanParts (x : CFloat32) : Bool × Nat :=
  let b := x.bits.toNat
  (b >>> 31 == 1, b &&& 0x7FFFFF)

@[inline] def isSignalingPayload (p : Nat) : Bool := (p >>> 22) &&& 1 == 0

/-- `Float32.quiet_nan_32_payload`. -/
@[inline] def quietPayload (p : Nat) : Nat := (p ||| (1 <<< 22)) &&& 0x7FFFFF

/-- `Float32.quiet_nan_32 (s, p)`. -/
@[inline] def quietNaN (s : Bool) (p : Nat) : CFloat32 :=
  ofBits (BitVec.ofNat 32
    ((if s then 1 <<< 31 else 0) ||| (0xFF <<< 23) ||| quietPayload p))

/-- `Float32.default_nan_32`. -/
def defaultNaN : CFloat32 := quietNaN Archi.defaultNaN32.1 Archi.defaultNaN32.2

/-- `Archi.choose_nan_32`. -/
def chooseNaN (l : List (Bool × Nat)) : Bool × Nat := Archi.chooseNaN32 l

@[inline] def consPl (x : CFloat32) (l : List (Bool × Nat)) : List (Bool × Nat) :=
  if x.isNaN then x.nanParts :: l else l

/-- `Float32.binop_nan`. -/
def binopNaN (x y : CFloat32) : CFloat32 :=
  let (s, p) := chooseNaN (consPl x (consPl y []))
  quietNaN s p

/-- `Float32.unop_nan`. -/
def unopNaN (x : CFloat32) : CFloat32 :=
  let (s, p) := chooseNaN (consPl x [])
  quietNaN s p

/-- See `CFloat.binopResult`. -/
@[inline] def binopResult (x y : CFloat32) (native : Float32) : CFloat32 :=
  let r := ofNative native
  if r.isNaN then binopNaN x y else r

@[inline] def add (x y : CFloat32) : CFloat32 := binopResult x y (x.toNative + y.toNative)
@[inline] def sub (x y : CFloat32) : CFloat32 := binopResult x y (x.toNative - y.toNative)
@[inline] def mul (x y : CFloat32) : CFloat32 :=
  if eqDec y two then add x x
  else if eqDec x two then add y y
  else binopResult x y (x.toNative * y.toNative)
@[inline] def div (x y : CFloat32) : CFloat32 :=
  match exactInverse y with
  | some inv => mul x inv
  | none => binopResult x y (x.toNative / y.toNative)

def compare (x y : CFloat32) : Option Ordering :=
  let xb := x.bits.toNat
  let yb := y.bits.toNat
  let xm := xb &&& 0x7FFFFFFF
  let ym := yb &&& 0x7FFFFFFF
  let xs := xb >>> 31 == 1
  let ys := yb >>> 31 == 1
  compareBits x.isNaN y.isNaN xs ys xm ym

@[inline] def cmp (c : Comparison) (x y : CFloat32) : Bool := cmpOfComparison c (compare x y)
@[inline] def ordered (x y : CFloat32) : Bool := orderedOfComparison (compare x y)

@[inline] def ofInt (n : I32) : CFloat32 :=
  if n == (2 : I32) then two else ofNative (Float32.ofInt (Wrd.signed n))
/-- CompCert/Flocq's `Float32.of_intu_float_of_intu`: every unsigned 32-bit
integer is represented exactly in binary64, so conversion to binary64 followed
by the correctly-rounded conversion to binary32 agrees with direct conversion
to binary32.  This formulation also matches the x86 Selection expansion. -/
@[inline] def ofIntu (n : I32) : CFloat32 := CFloat.toSingle (CFloat.ofIntu n)
@[inline] def ofLong (n : I64) : CFloat32 := ofNative (Float32.ofInt (Wrd.signed n))
@[inline] def ofLongu (n : I64) : CFloat32 := ofNative (Float32.ofInt (Wrd.unsigned n))

/-- CompCert's `Float32.of_double` and `Float32.to_double`, which *are*
    `Float.to_single` and `Float.of_single`. -/
@[inline] def ofDouble (f : CFloat) : CFloat32 := CFloat.toSingle f
@[inline] def toDouble (f : CFloat32) : CFloat := CFloat.ofSingle f

/-- binary32 -> binary64 is exact, so truncation can be delegated. -/
def toInt (x : CFloat32) : Option I32 := CFloat.toInt x.toDouble
def toIntu (x : CFloat32) : Option I32 := CFloat.toIntu x.toDouble
def toLong (x : CFloat32) : Option I64 := CFloat.toLong x.toDouble
def toLongu (x : CFloat32) : Option I64 := CFloat.toLongu x.toDouble

end CFloat32

end CompCert
