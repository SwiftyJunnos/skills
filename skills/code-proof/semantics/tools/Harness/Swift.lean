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

public import Swift.Semantics.Interp
meta import Swift.Semantics.Interp

/-! Canonical rendering of Swift outcomes, matching `Swift.String(describing:)` as
printed by the oracle driver (`Languages/Swift/Conformance/oracle/hooks.py`) byte
for byte (measured on the pinned compiler): `Optional(5)`, `nil`, `[1, 2]`,
`(1, true)`, `()`; an `ArraySlice` is `[2]` at the top level and
`ArraySlice([2])` inside a tuple (its `debugDescription`), as is an optional's
payload. Test harness only: not part of the semantics. -/

@[expose] public section

namespace Harness.Swift
open _root_.Swift

def ints (xs : List Int) : String := "[" ++ ", ".intercalate (xs.map toString) ++ "]"

mutual
/-- Inside a tuple or an optional (`debugDescription`). -/
def renderIn : Val → String
  | .int z => toString z
  | .bool b => if b then "true" else "false"
  | .none => "nil"
  | .some v => "Optional(" ++ renderIn v ++ ")"
  | .arr xs => ints xs
  | .slice _ xs => "ArraySlice(" ++ ints xs ++ ")"
  | .tup vs => "(" ++ renderList vs ++ ")"
  | .unit => "()"
def renderList : List Val → String
  | [] => ""
  | [v] => renderIn v
  | v :: vs => renderIn v ++ ", " ++ renderList vs
end

/-- At the top level (`description`). -/
def render : Val → String
  | .slice _ xs => ints xs
  | v => renderIn v

def outcome : Except Abrupt Val → String
  | .ok v => "OK " ++ render v
  | .error .trap => "EXC trap"
  | .error .outOfFuel => "FUEL"
  | .error (.resource _) => "RESOURCE"
  | .error (.stuck w) => "STUCK " ++ w
  | .error a => "ABRUPT " ++ (repr a |>.pretty)

#guard render (.tup [.arr [], .none]) == "([], nil)"
#guard render (.tup [.int 1, .tup [.bool false, .some (.int 3)], .slice 1 [2]]) == "(1, (false, Optional(3)), ArraySlice([2]))"
#guard render (.slice 1 [2]) == "[2]"

end Harness.Swift
