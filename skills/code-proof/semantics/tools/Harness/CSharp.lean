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

public import CSharp.Semantics.Interp
meta import CSharp.Semantics.Interp

/-! Canonical rendering of C# outcomes, matching
`Languages/CSharp/Conformance/oracle/Harness/Harness.cs` byte for byte: `OK v`;
`int`/`long` in decimal, `bool` as `True`/`False`, a null nullable as `None`,
`List<long>` as `[a,b]`, a value tuple as `(a,b)`, `void` as `OK ()`; a thrown
exception as `EXC <runtime class name>`. Test harness only: not part of the
semantics. -/

@[expose] public section

namespace Harness.CSharp
open _root_.CSharp

mutual
def render : Out → String
  | .int z => toString z
  | .bool b => if b then "True" else "False"
  | .null => "None"
  | .list xs => "[" ++ ",".intercalate (xs.map toString) ++ "]"
  | .tuple vs => "(" ++ ",".intercalate (renderList vs) ++ ")"
def renderList : List Out → List String
  | [] => []
  | v :: vs => render v :: renderList vs
end

def outcome : Except Abrupt (Option Out) → String
  | .ok none => "OK ()"
  | .ok (some v) => "OK " ++ render v
  | .error (.exc c) => "EXC " ++ c
  | .error .outOfFuel => "FUEL"
  | .error (.resource _) => "RESOURCE"
  | .error (.stuck w) => "STUCK " ++ w
  | .error a => "ABRUPT " ++ (repr a |>.pretty)

#guard outcome (.ok (some (.tuple [.list [0, -1], .null]))) == "OK ([0,-1],None)"
#guard outcome (.ok none) == "OK ()"
#guard outcome (.error (.exc "ArgumentException")) == "EXC ArgumentException"

end Harness.CSharp
