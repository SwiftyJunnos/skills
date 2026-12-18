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
public import Core.Interp
public import C.Lib.Std

/-!
# C `double` (IEEE binary64 on the pinned x86-64 target), on FloatLib's certified binary64

A `double` value is `Val.f64 bits`. Every operation decodes the bits, applies FloatLib's
operation in round-to-nearest-even (the default floating-point environment; the slice has no
`<fenv.h>`), and re-encodes. C17 annex F (IEC 60559) on the pinned target:
- `+ - * /` are the IEEE operations (no undefined behaviour; NaN and infinities are values);
- the relational and equality operators are the IEEE quiet comparisons (false on NaN, `!=`
  true on NaN);
- integer to `double` rounds to nearest-even (6.3.1.4p2);
- `double` to an integer kind truncates toward zero; a value outside the kind's range, an
  infinity or a NaN is undefined behaviour (6.3.1.4p1; UBSan's float-cast-overflow);
- `fabs` clears the sign bit, `floor` rounds toward negative infinity (7.12.7.2, 7.12.9.2).

`CLib.libF64` is the library table of a program that uses `double`: these entries under
`c::f64::…`, and `CLib.lib` (`C.Lib.Std`) for every other key. It is a separate table so that
`CLib.lib`, which a program without `double` names, does not mention FloatLib.
-/

@[expose] public section

namespace CLib.F64

open Cxx FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics.Representations

abbrev Binary64 := ExecFloat.Binary (exponentBits := 11) (fractionBits := 52)

def ofBits (b : UInt64) : Binary64 :=
  ExecFloat.ofRaw
    (⟨b, by have := b.toNat_lt_size; simpa using this⟩ :
      FloatLib.Numerics.StaticStorage.Word64Code (2 ^ 64))

def toBits (x : Binary64) : UInt64 :=
  (x.raw : FloatLib.Numerics.StaticStorage.Word64Code (2 ^ 64)).1

/-- An integer (of any kind up to 128 bits) to `double`: nearest-even. -/
def ofInt (z : Int) : UInt64 :=
  toBits (ExecFloat.Binary.ofModel
    (ExecDType.intToFloat FloatFormat.binary64 (FixedInt.ofInt (width := 128) z)
      (mode := .nearest)))

def add (a b : UInt64) : UInt64 := toBits (ofBits a + ofBits b)
def sub (a b : UInt64) : UInt64 := toBits (ofBits a - ofBits b)
def mul (a b : UInt64) : UInt64 := toBits (ofBits a * ofBits b)
def div (a b : UInt64) : UInt64 := toBits (ofBits a / ofBits b)

/-- `floor`: round toward negative infinity. -/
def floor (a : UInt64) : UInt64 :=
  toBits (ExecFloat.Binary.roundToIntegral (ofBits a) (mode := .down))

/-- `fabs`: the sign bit cleared. -/
def fabs (a : UInt64) : UInt64 := a &&& 0x7FFFFFFFFFFFFFFF

def holds (p : FloatLib.Numerics.IEEEComparison.Predicate) (a b : UInt64) : Bool :=
  (ExecFloat.Binary.compareQuiet p (ofBits a) (ofBits b)).value

/-- `double` to integer kind `k`, truncating: `none` (undefined) when the truncated value is
outside `k`, or for an infinity or a NaN. -/
def toInt (k : IntKind) (a : UInt64) : Option Int :=
  match (ExecDType.floatToInt (width := 129) (ExecFloat.Binary.toModel (ofBits a)) .towardZero).value? with
  | some v => if k.inRange v.toInt then some v.toInt else none
  | none => none

/-- The `c::f64::…` library entries, keyed as `frontend/c2lhl.py` emits them. -/
def lib (f : String) (args : List Val) : M Val :=
  match f, args with
  | "of_int", [.int _ z] => pure (.f64 (ofInt z))
  | "to_int", [.f64 a, .int k _] => match toInt k a with
    | some z => pure (.int k z)
    | none => throw (.ub "double to integer conversion out of range")
  | "add", [.f64 a, .f64 b] => pure (.f64 (add a b))
  | "sub", [.f64 a, .f64 b] => pure (.f64 (sub a b))
  | "mul", [.f64 a, .f64 b] => pure (.f64 (mul a b))
  | "div", [.f64 a, .f64 b] => pure (.f64 (div a b))
  | "floor", [.f64 a] => pure (.f64 (floor a))
  | "fabs", [.f64 a] => pure (.f64 (fabs a))
  | "lt", [.f64 a, .f64 b] => pure (.bool (holds .less a b))
  | "le", [.f64 a, .f64 b] => pure (.bool (holds .lessEqual a b))
  | "gt", [.f64 a, .f64 b] => pure (.bool (holds .greater a b))
  | "ge", [.f64 a, .f64 b] => pure (.bool (holds .greaterEqual a b))
  | "eq", [.f64 a, .f64 b] => pure (.bool (holds .equal a b))
  | "ne", [.f64 a, .f64 b] => pure (.bool (!holds .equal a b))
  | _, _ => throw (.stuck s!"no C library function c::f64::{f}")

end CLib.F64

namespace CLib
open Cxx

/-- The library table of a translated C program that uses `double`: `c::f64::…` over
FloatLib (`F64.lib`), every other key as `CLib.lib`. -/
def libF64 : Lib := fun f args =>
  if f.startsWith "c::f64::" then F64.lib (f.drop 8).toString args
  else CLib.lib f args

end CLib
