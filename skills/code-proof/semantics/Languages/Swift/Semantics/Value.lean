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
# Values of the Swift slice

Swift 6.4.0 (`Languages/Swift/oracle.toml`): `swiftc -Onone -swift-version 6`,
x86_64 Linux. The slice has `Int` (64-bit two's complement; `+ - * / %` and
negation TRAP on overflow, `&+ &- &*` wrap), `Bool`, `Int?`, `[Int]`,
`ArraySlice<Int>`, unlabeled tuples of these, and `()`.

Every value is a value: `Array` and `ArraySlice` have value semantics (copy on
write), the slice admits no classes, closures, `inout` parameters or globals, so
no value is ever shared. An `ArraySlice` keeps the indices of the array it was
cut from: `start` is its `startIndex`, its elements are at `start ..< start + n`.
-/

@[expose] public section

namespace Swift

inductive Val where
  | int (z : Int)
  | bool (b : Bool)
  /-- `nil` of `Int?` -/
  | none
  /-- `Optional(v)` -/
  | some (v : Val)
  /-- `[Int]` -/
  | arr (xs : List Int)
  /-- `ArraySlice<Int>` with `startIndex = start`. -/
  | slice (start : Int) (xs : List Int)
  /-- an unlabeled tuple of two or more values -/
  | tup (vs : List Val)
  /-- `()` -/
  | unit
  deriving Repr, Inhabited

mutual
/-- Structural equality, by structural recursion (so the kernel evaluates it). -/
def Val.beq : Val → Val → Bool
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .none, .none => true
  | .some a, .some b => Val.beq a b
  | .arr a, .arr b => a == b
  | .slice s a, .slice t b => s == t && a == b
  | .tup as, .tup bs => Val.beqList as bs
  | .unit, .unit => true
  | _, _ => false
def Val.beqList : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => Val.beq a b && Val.beqList as bs
  | _, _ => false
end

instance : BEq Val := ⟨Val.beq⟩

def two64 : Int := 18446744073709551616
def intMin : Int := -9223372036854775808
def intMax : Int := 9223372036854775807

/-- The `Int` with the low 64 bits of `z` (the wrapping operators `&+ &- &*`). -/
def wrap64 (z : Int) : Int := (z + 9223372036854775808) % two64 - 9223372036854775808

/-- `z` fits in `Int`. -/
def inRange (z : Int) : Bool := decide (intMin ≤ z ∧ z ≤ intMax)

end Swift
