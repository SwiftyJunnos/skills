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
# Values of the C# slice

C# 14, .NET SDK 10.0.401, runtime 10.0.12, linux-x64, `-checked-` (unchecked
integer arithmetic, the default), `-optimize-` (`Languages/CSharp/oracle.toml`).
The slice has `int` (32-bit) and `long` (64-bit) two's complement integers,
wrapping (the unchecked context; `checked` is rejected by the frontend), `bool`,
the nullable value types `int?` and `long?`, `List<long>` (a reference type: a
list is an object on the heap and a value is a reference to it), and value
tuples of these (`ValueTuple`: copied by value; a list inside stays a reference).

Static types are the compiler's: a value does not carry its width. Every
operation that depends on it (`+`, a narrowing cast) carries the width the
semantic model gives it (`Width`), so `int` and `long` values are both `.int z`
with `z` in the range of their type.
-/

@[expose] public section

namespace CSharp

inductive Width where
  | i32
  | i64
  deriving Repr, DecidableEq, Inhabited

def Width.bits : Width → Nat
  | .i32 => 32
  | .i64 => 64

/-- Two's complement wrap-around into the type's range (C# spec §12.8.20, "The
checked and unchecked operators": in an unchecked context the result is
truncated, the high-order bits that do not fit are discarded). -/
def wrap (w : Width) (z : Int) : Int := Int.bmod z (2 ^ w.bits)

def Width.min (w : Width) : Int := -(2 ^ (w.bits - 1))
def Width.max (w : Width) : Int := 2 ^ (w.bits - 1) - 1

inductive Val where
  | int (z : Int)
  | bool (b : Bool)
  /-- The null of a nullable value type (`HasValue` false). A nullable with a
  value is the value itself. Lists are never null in the slice (the frontend
  rejects every conversion of `null` to a reference type). -/
  | null
  /-- A reference to the `List<long>` at heap address `a`. -/
  | ref (a : Nat)
  | tuple (vs : List Val)
  deriving Repr, Inhabited, BEq

/-- The heap: the elements of the list at each address. Allocation appends,
nothing is freed (collection is not observable in the slice). -/
abbrev Heap := List (List Int)

/-- A heap-free value: what a call's arguments are built from and its result is
rendered as (lists by their elements). -/
inductive Out where
  | int (z : Int)
  | bool (b : Bool)
  | null
  | list (xs : List Int)
  | tuple (vs : List Out)
  deriving Repr, Inhabited

/-- Equality of heap-free values, structurally recursive (so the kernel
evaluates it: `decide +kernel` refutations compare results with it). -/
def Out.beq : Out → Out → Bool
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .null, .null => true
  | .list a, .list b => a == b
  | .tuple a, .tuple b => beqList a b
  | _, _ => false
where
  beqList : List Out → List Out → Bool
    | [], [] => true
    | a :: as, b :: bs => Out.beq a b && beqList as bs
    | _, _ => false

instance : BEq Out := ⟨Out.beq⟩

/-- The static types of parameters (checked against a call's arguments). -/
inductive Ty where
  | int
  | long
  | bool
  | nint
  | nlong
  | list
  deriving Repr, DecidableEq, Inhabited

end CSharp
