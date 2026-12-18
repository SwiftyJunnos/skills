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
# Values of the JavaScript slice

Node 24.21.0 (V8 13.6), strict-mode CommonJS (`Languages/JavaScript/oracle.toml`).
The slice has `undefined`, `null`, booleans, Numbers restricted to safe integers,
and arrays. An array is an object on the heap: `.arr a` is a reference to address
`a`, so identity and aliasing (`ys = xs; ys.push(1)` changes `xs`, `xs === ys`)
are the heap's, as in JavaScript.

Numbers are IEEE doubles in JavaScript. The slice holds only the safe integers
`|n| ≤ 2^53 - 1`, which doubles represent exactly and on which `+`, `-` and `<`
are the integer operations. A result outside that range leaves the slice
(`Abrupt.range`, `Js.Semantics.Interp`); the frontend rejects literals outside it.
`-0` is not distinguished from `0`: nothing in the slice observes the sign of a
zero (no division, `Object.is` or string conversion; `===` and `<` treat them
alike).
-/

@[expose] public section

namespace Js

inductive Val where
  | undef
  | null
  | bool (b : Bool)
  /-- A Number whose value is a safe integer. -/
  | num (z : Int)
  /-- A reference to the array object at heap address `a`. -/
  | arr (a : Nat)
  deriving Repr, Inhabited, BEq, DecidableEq

/-- The kind of a value: what the frontend's static types range over. -/
inductive Kind where
  | undef | null | bool | num | arr
  deriving Repr, Inhabited, DecidableEq

def Val.kind : Val → Kind
  | .undef => .undef
  | .null => .null
  | .bool _ => .bool
  | .num _ => .num
  | .arr _ => .arr

/-- The heap: the elements of the array object at each address. Allocation
appends; nothing is freed. Arrays in the slice have no holes (no `length`
assignment, element assignment or `new Array`). -/
abbrev Heap := List (List Val)

/-- `Number.MAX_SAFE_INTEGER`, `2^53 - 1`. -/
def maxSafe : Int := 2 ^ 53 - 1

def isSafe (z : Int) : Bool := -maxSafe ≤ z && z ≤ maxSafe

end Js
