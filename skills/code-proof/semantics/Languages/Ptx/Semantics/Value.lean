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

public import FloatLib

/-!
# Values of the PTX slice

PTX ISA 8.8 on `sm_103a` (`Languages/Ptx/oracle.toml`). A register holds bits:
16, 32 or 64 of them, or a predicate. Floating-point registers are bit patterns
too; every `f32` operation decodes them, applies FloatLib's certified IEEE 754
binary32 operation, and re-encodes. `bf16` values are 16-bit patterns, the high
half of a binary32 pattern.

A NaN result is unspecified: "Single-precision instructions return an unspecified NaN"
(the PTX ISA, "Floating Point Instructions"; likewise `neg.f32`, `abs.f32` and `abs.bf16`
on a NaN, `cvt.f32.bf16` of a NaN, `cvt.rn.bf16{,x2}.f32` without `.relu`, and
`cvt.rs.satfinite.bf16x2.f32`, whose `.satfinite` gives "NaN in the destination format"). Each operation that
can return a NaN therefore takes the NaN to return as its first argument `q` (the
interpreter's `Env.nan`); a `q` that is not a NaN stands for the canonical NaN, so every
NaN, and only a NaN, can be chosen (`F32.nanOr`, `BF16.nanOr`).
-/

@[expose] public section

namespace Ptx

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

inductive Val where
  | b16 (w : UInt16)
  | b32 (w : UInt32)
  | b64 (w : UInt64)
  | pred (b : Bool)
  deriving Repr, Inhabited, BEq, DecidableEq

abbrev F32 := ExecFloat.Binary (exponentBits := 8) (fractionBits := 23)
abbrev BF16 := ExecFloat.Binary (exponentBits := 8) (fractionBits := 7)

namespace F32

def ofBits (w : UInt32) : F32 := ExecFloat.Binary.ofBits32 w
def toBits (x : F32) : UInt32 := ExecFloat.Binary.toBits32 x

def canonicalNaN : UInt32 := 0x7FFFFFFF

def holds (p : FloatLib.Numerics.IEEEComparison.Predicate) (a b : UInt32) : Bool :=
  (ExecFloat.Binary.compareQuiet p (ofBits a) (ofBits b)).value

def isNaN (a : UInt32) : Bool := holds .unordered a a

/-- The chosen NaN: `q` if it is a NaN, else the canonical NaN. -/
def nanOr (q : UInt32) : UInt32 := if isNaN q then q else canonicalNaN

/-- An arithmetic result, with a NaN replaced by the chosen NaN `nanOr q`. -/
def canon (q : UInt32) (x : F32) : UInt32 :=
  let w := toBits x
  if isNaN w then nanOr q else w

def add (q a b : UInt32) : UInt32 := canon q (ofBits a + ofBits b)
def sub (q a b : UInt32) : UInt32 := canon q (ofBits a - ofBits b)
def mul (q a b : UInt32) : UInt32 := canon q (ofBits a * ofBits b)
/-- `a * b + c` rounded once, to nearest even. -/
def fma (q a b c : UInt32) : UInt32 := canon q (ExecFloat.fma (ofBits a) (ofBits b) (ofBits c))
/-- `a * b + c` rounded once, toward −∞ (`fma.rm.f32`). -/
def fmaRm (q a b c : UInt32) : UInt32 :=
  canon q (ExecFloat.Binary.fma (ofBits a) (ofBits b) (ofBits c)
    (mode := .down))
/-- `1 / a` rounded to nearest even (`rcp.rn.f32`). -/
def rcp (q a : UInt32) : UInt32 := canon q (ofBits 0x3F800000 / ofBits a)
/-- `neg.f32`: flips the sign bit; a NaN gives the chosen NaN. -/
def neg (q a : UInt32) : UInt32 := if isNaN a then nanOr q else a ^^^ 0x80000000
/-- `abs.f32`: clears the sign bit (subnormals kept); a NaN gives the chosen NaN. -/
def abs (q a : UInt32) : UInt32 := if isNaN a then nanOr q else 0x7FFFFFFF &&& a

/-- `cvt.sat.f32.f32`: clamp to `[0, 1]`; NaN, and anything not above `+0`, gives `+0`
(the PTX ISA, "Saturation modifier"). -/
def sat (a : UInt32) : UInt32 :=
  if isNaN a || holds .lessEqual a 0 then 0
  else if holds .greaterEqual a 0x3F800000 then 0x3F800000
  else a

end F32

namespace BF16

def canonicalNaN : UInt16 := 0x7FFF

def isNaN (a : UInt16) : Bool := a &&& 0x7F80 == 0x7F80 && a &&& 0x7F != 0

/-- The chosen NaN: `q` if it is a NaN, else the canonical NaN. -/
def nanOr (q : UInt16) : UInt16 := if isNaN q then q else canonicalNaN

/-- A bf16 NaN chosen by a 32-bit word: its high half. -/
def ofQ (q : UInt32) : UInt16 := (q >>> 16).toUInt16

/-- The binary32 pattern whose high half is `a`: of the same value when `a` is not a NaN. -/
def bits32 (a : UInt16) : UInt32 := a.toUInt32 <<< 16

/-- `cvt.f32.bf16`: exact widening, `bits32`; a NaN gives the chosen NaN `F32.nanOr q`. -/
def toF32 (q : UInt32) (a : UInt16) : UInt32 := if isNaN a then F32.nanOr q else bits32 a

/-- Round a binary32 pattern to bf16, to nearest even (`cvt.rn.bf16*.f32`); a NaN gives
the chosen NaN `nanOr q`. -/
def ofF32 (q : UInt16) (a : UInt32) : UInt16 :=
  if F32.isNaN a then nanOr q
  else
    let r : BF16 := ExecFloat.Binary.ofModel (Model.cast _ _ (F32.ofBits a).toModel)
    let w : F32 := ExecFloat.Binary.ofModel (Model.cast _ _ r.toModel)
    (F32.toBits w >>> 16).toUInt16

/-- Round a binary32 pattern to bf16 stochastically and saturating to finite values
(`cvt.rs.satfinite.bf16x2.f32`, one half): with random bits `r`, the magnitude's 16
discarded bits plus `r` either carry out (round away from zero: the truncation plus one)
or not (toward zero: the truncation) (the PTX ISA, "cvt", `.rs`). `.satfinite`: a
magnitude above bf16's largest finite value `0x7F7F` (infinities included) gives that
value with the input's sign, and a NaN gives the chosen NaN `nanOr q`. Subnormals are
kept (no `.ftz`); the discarded bits are the pattern's low 16 bits in every case, so a
carry out of the fraction moves to the next binade. -/
def ofF32Rs (q : UInt16) (r : UInt16) (a : UInt32) : UInt16 :=
  if (F32.isNaN a) then nanOr q
  else
    let sign := (a >>> 16) &&& 0x8000
    let mag := a &&& 0x7FFFFFFF
    if mag > 0x7F7F0000 then (sign ||| 0x7F7F).toUInt16
    else
      let t := mag >>> 16
      let up := (mag &&& 0xFFFF) + r.toUInt32 ≥ 0x10000
      (sign ||| (if up then t + 1 else t)).toUInt16

/-- Ordered comparison of two bf16 patterns, false on NaN: their exact binary32
widenings compare the same way. -/
def holds (p : FloatLib.Numerics.IEEEComparison.Predicate) (a b : UInt16) : Bool :=
  F32.holds p (bits32 a) (bits32 b)

/-- `abs.bf16`: clears the sign bit; a NaN gives the chosen NaN. -/
def abs (q a : UInt16) : UInt16 := if isNaN a then nanOr q else a &&& 0x7FFF

end BF16

end Ptx
