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

public import Hack.Semantics.Interp
meta import Hack.Semantics.Interp

/-! Canonical rendering of Hack outcomes, matching `lhl_render` in
`Languages/Hack/Conformance/oracle/hooks.py` byte for byte: `OK v` with ints in
decimal, `true`/`false`, `null`, a vec or tuple as `[a,b]`; a thrown exception
as `EXC <class>` (`get_class`). Test harness only: not part of the semantics. -/

@[expose] public section

namespace Harness.Hack
open _root_.Hack

mutual
def render : Val → String
  | .int z => toString z
  | .bool b => if b then "true" else "false"
  | .null => "null"
  | .vec vs => "[" ++ ",".intercalate (renderList vs) ++ "]"
def renderList : List Val → List String
  | [] => []
  | v :: vs => render v :: renderList vs
end

def outcome : Except Abrupt Val → String
  | .ok v => "OK " ++ render v
  | .error (.exc c) => "EXC " ++ c
  | .error .outOfFuel => "FUEL"
  | .error (.resource _) => "RESOURCE"
  | .error (.stuck w) => "STUCK " ++ w
  | .error a => "ABRUPT " ++ (repr a |>.pretty)

#guard outcome (.ok (.vec [.vec [.int 0, .int (-1)], .null, .bool true])) == "OK [[0,-1],null,true]"
#guard outcome (.error (.exc "HH\\InvariantException")) == "EXC HH\\InvariantException"

end Harness.Hack
