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

public import Kotlin.Semantics.Interp
meta import Kotlin.Semantics.Interp

/-! Canonical rendering of Kotlin outcomes, matching `render` in
`Languages/Kotlin/Conformance/oracle/Oracle.java` byte for byte. Test harness only:
not part of the semantics. -/

@[expose] public section

namespace Harness.Kotlin
open _root_.Kotlin

def renderList (xs : List Int) : String :=
  "[" ++ ",".intercalate (xs.map toString) ++ "]"

def render : Val → String
  | .int z | .long z => toString z
  | .bool b => if b then "true" else "false"
  | .null => "null"
  | .unit => "Unit"
  | .list _ xs => renderList xs
  | .pair a b => "Pair(" ++ render a ++ "," ++ render b ++ ")"

def outcome : Except Abrupt Val → String
  | .ok v => "OK " ++ render v
  | .error (.exn c) => "EXC " ++ c
  | .error .outOfFuel => "FUEL"
  | .error (.resource _) => "RESOURCE"
  | .error (.stuck w) => "STUCK " ++ w
  | .error a => "ABRUPT " ++ (repr a |>.pretty)

#guard render (.pair (.list .std [0, -1]) .null) == "Pair([0,-1],null)"
#guard outcome (.ok .unit) == "OK Unit"

end Harness.Kotlin
