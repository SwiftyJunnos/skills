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

public import Rust.Lib.F64
meta import Rust.Lib.F64

/-! Unit tests of the `f64` model (bit patterns in hex; IEEE binary64). -/

@[expose] public section

namespace CxxTests.F64
open Cxx CxxLib.F64

def exec (r : M UInt64) (o : Nat → Nat := fun _ => 0) : Except Abrupt UInt64 :=
  ((r.run).run o).run' {}

def okBits (r : M UInt64) (b : UInt64) (o : Nat → Nat := fun _ => 0) : Bool :=
  match exec r o with
  | .ok x => x == b
  | .error _ => false

def one : UInt64 := 0x3FF0000000000000
def two : UInt64 := 0x4000000000000000
def oneHalf : UInt64 := 0x3FF8000000000000
def nan : UInt64 := 0x7FF8000000000000
def posZero : UInt64 := 0
def negZero : UInt64 := 0x8000000000000000

-- `as f64` rounds to nearest-even: 2^53 + 1 is not representable.
example : ofInt (2 ^ 53 + 1) = ofInt (2 ^ 53) := by decide +kernel
example : ofInt (2 ^ 53) = 0x4340000000000000 := by decide +kernel
example : ofInt 3 = 0x4008000000000000 := by decide +kernel
example : mul (ofInt 3) two = ofInt 6 := by decide +kernel
example : ceil oneHalf = two := by decide +kernel
-- `as i64` truncates and saturates; NaN gives 0.
example : toI64 (ofInt 6) = 6 := by decide +kernel
example : toI64 oneHalf = 1 := by decide +kernel
example : toI64 nan = 0 := by decide +kernel
example : toI64 0x43E0000000000000 = 2 ^ 63 - 1 := by decide +kernel   -- 2^63
example : toI64 0xC3F0000000000000 = -2 ^ 63 := by decide +kernel      -- -2^64
-- IEEE comparisons: NaN is unordered.
example : holds .greater two one = true := by decide +kernel
example : holds .greater nan one = false := by decide +kernel
example : holds .less nan one = false := by decide +kernel
-- `max`: NaN loses; on equal operands (+0.0, -0.0) the oracle picks.
#guard okBits (rustMax nan one) one
#guard okBits (rustMax two one) two
#guard okBits (rustMax posZero negZero) posZero (fun _ => 0)
#guard okBits (rustMax posZero negZero) negZero (fun _ => 1)

end CxxTests.F64
