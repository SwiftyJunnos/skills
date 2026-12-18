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
# Values of the Hack slice

HHVM 6.79.0-dev (`Languages/Hack/oracle.toml`), interpreter (JIT off). The slice
has `int` (64-bit two's complement, wrapping: `PHP_INT_MAX + 1` is `PHP_INT_MIN`
on the pinned build), `bool`, `null` (the null of `?int`), and `vec`, HHVM's
value-semantics array (copy on write: assigning or passing a vec copies it,
observationally). A tuple is a vec at run time (`tuple(1, null) === vec[1, null]`
is true on the pinned HHVM), so both are `.vec`; the frontend keeps them apart
statically (`vec<int>` holds only ints, a tuple has a fixed arity).
-/

@[expose] public section

namespace Hack

/-- Two's complement wrap-around into 64 bits: HHVM's `+`, `-`, unary `-`, `++`,
`--`, `+=`, `-=` on ints (measured on the pinned binary: `PHP_INT_MAX + 1`,
`PHP_INT_MIN - 1`, `-PHP_INT_MIN`). -/
def wrap (z : Int) : Int := Int.bmod z (2 ^ 64)

def intMin : Int := -(2 ^ 63)
def intMax : Int := 2 ^ 63 - 1

inductive Val where
  | int (z : Int)
  | bool (b : Bool)
  | null
  /-- A `vec` (or a tuple): its elements, by value. -/
  | vec (vs : List Val)
  deriving Repr, Inhabited

/-- Structural equality, structurally recursive (the kernel evaluates it). -/
def Val.beq : Val → Val → Bool
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .null, .null => true
  | .vec a, .vec b => beqList a b
  | _, _ => false
where
  beqList : List Val → List Val → Bool
    | [], [] => true
    | a :: as, b :: bs => Val.beq a b && beqList as bs
    | _, _ => false

instance : BEq Val := ⟨Val.beq⟩

/-- The declared types the slice admits: parameters (`int`, `bool`, `?int`,
`vec<int>`) and results (also tuples of these and `void`). HHVM enforces both at
run time (a `TypeError`); the interpreter checks them too and is `stuck` on a
mismatch, which the pinned typechecker rules out for accepted programs. -/
inductive Ty where
  | int
  | bool
  | nint
  | vecInt
  | tuple (ts : List Ty)
  | void
  deriving Repr, Inhabited

def inRange (z : Int) : Bool := decide (intMin ≤ z ∧ z ≤ intMax)

mutual
/-- Whether a value has a (non-`void`) type. -/
def Ty.admits : Ty → Val → Bool
  | .int, .int z => inRange z
  | .bool, .bool _ => true
  | .nint, .null => true
  | .nint, .int z => inRange z
  | .vecInt, .vec vs => allInts vs
  | .tuple ts, .vec vs => Ty.admitsList ts vs
  | _, _ => false
def Ty.admitsList : List Ty → List Val → Bool
  | [], [] => true
  | t :: ts, v :: vs => t.admits v && Ty.admitsList ts vs
  | _, _ => false
def allInts : List Val → Bool
  | [] => true
  | .int z :: vs => inRange z && allInts vs
  | _ :: _ => false
end

end Hack
