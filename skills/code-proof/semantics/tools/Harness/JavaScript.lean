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

public import JavaScript.Semantics.Interp
meta import JavaScript.Semantics.Interp

/-! Canonical rendering of JavaScript outcomes, matching `render` in
`Languages/JavaScript/Conformance/oracle/oracle.cjs` byte for byte. Test harness
only: not part of the semantics. -/

@[expose] public section

namespace Harness.JavaScript
open Js

partial def render : Obj → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num z => toString z
  | .arr os => "[" ++ ",".intercalate (os.map render) ++ "]"

def outcome : Except Abrupt Obj → String
  | .ok o => "OK " ++ render o
  | .error (.exn c) => "EXC " ++ c
  | .error .outOfFuel => "FUEL"
  | .error (.range _) => "RANGE"
  | .error (.resource _) => "RESOURCE"
  | .error (.stuck w) => "STUCK " ++ w
  | .error a => "ABRUPT " ++ (repr a |>.pretty)

#guard render (.arr [.undef, .null, .num (-3), .arr []]) == "[undefined,null,-3,[]]"

end Harness.JavaScript
