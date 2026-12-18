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
public import Core.Lib
public import Rust.Lib.Std

/-! IEEE binary64 for Rust's `f64`, on FloatLib's certified binary64. Values are
`Val.f64 bits`; every operation decodes the bits, applies FloatLib's operation,
and re-encodes. Rust's semantics on top of IEEE: `as` from `i64` rounds to
nearest-even, `as` to `i64` saturates (NaN gives 0), `max` returns the non-NaN
operand and either operand when they compare equal.

`CxxLib.rustLibF64` is the library table of a Rust translation that uses `f64`: these
entries under `rust::f64::…`, and `CxxLib.rustLib` (`Rust.Lib.Std`) for every other key. It
is a separate table so that `rustLib`, which a translation without `f64` names, does not
mention FloatLib. -/

@[expose] public section

namespace CxxLib.F64

open Cxx FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics.Representations

abbrev Binary64 := ExecFloat.Binary (exponentBits := 11) (fractionBits := 52)

def ofBits (b : UInt64) : Binary64 :=
  ExecFloat.ofRaw
    (⟨b, by have := b.toNat_lt_size; simpa using this⟩ :
      FloatLib.Numerics.StaticStorage.Word64Code (2 ^ 64))

def toBits (x : Binary64) : UInt64 :=
  (x.raw : FloatLib.Numerics.StaticStorage.Word64Code (2 ^ 64)).1

/-- `i as f64` for an `i64`: nearest-even. -/
def ofInt (z : Int) : UInt64 :=
  toBits (ExecFloat.Binary.ofModel
    (ExecDType.intToFloat FloatFormat.binary64 (FixedInt.ofInt (width := 64) z)
      (mode := .nearest)))

def mul (a b : UInt64) : UInt64 := toBits (ofBits a * ofBits b)

/-- `f64::ceil`. -/
def ceil (a : UInt64) : UInt64 :=
  toBits (ExecFloat.Binary.roundToIntegral (ofBits a) (mode := .up))

def holds (p : FloatLib.Numerics.IEEEComparison.Predicate) (a b : UInt64) : Bool :=
  (ExecFloat.Binary.compareQuiet p (ofBits a) (ofBits b)).value

def isNaN (a : UInt64) : Bool := holds .unordered a a

/-- `f as i64`: truncation toward zero, saturating at the `i64` bounds; NaN
gives 0 (the Rust reference, "Numeric cast"). -/
def toI64 (a : UInt64) : Int :=
  match (ExecDType.floatToInt (width := 64) (ExecFloat.Binary.toModel (ofBits a))
      .towardZero).value? with
  | some v => v.toInt
  | none => if isNaN a then 0 else if a >>> 63 == 1 then -2 ^ 63 else 2 ^ 63 - 1

/-- `f64::max`: the non-NaN operand; either operand, by the oracle, when they
compare equal (`max(+0.0, -0.0)` is unspecified). -/
def rustMax (a b : UInt64) : M UInt64 := do
  if isNaN a then pure b
  else if isNaN b then pure a
  else if holds .greater a b then pure a
  else if holds .less a b then pure b
  else if a == b then pure a
  else pure (if (← choose 2) == 0 then a else b)

/-- Library entries `rust::f64::…`, keyed as the Rust frontend emits them. -/
def lib (f : String) (args : List Val) : M Val :=
  match f, args with
  | "from_i64", [.int _ z] => pure (.f64 (ofInt z))
  | "to_i64", [.f64 a] => pure (.int .i64 (toI64 a))
  | "mul", [.f64 a, .f64 b] => pure (.f64 (mul a b))
  | "ceil", [.f64 a] => pure (.f64 (ceil a))
  | "max", [.f64 a, .f64 b] => do pure (.f64 (← rustMax a b))
  | "gt", [.f64 a, .f64 b] => pure (.bool (holds .greater a b))
  | "lt", [.f64 a, .f64 b] => pure (.bool (holds .less a b))
  | _, _ => stuck s!"rust::f64::{f}" args

end CxxLib.F64

namespace CxxLib

open Cxx

/-- The library for Rust translations that use `f64`: `rust::f64::…` over FloatLib
(`F64.lib`), every other key as `rustLib`. -/
def rustLibF64 : Lib := fun f args =>
  match splitName f with
  | ["rust", "f64", m] => F64.lib m args
  | _ => rustLib f args

end CxxLib
