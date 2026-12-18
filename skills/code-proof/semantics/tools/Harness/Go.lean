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

public import Go.Semantics.Interp
meta import Go.Semantics.Interp

/-! Canonical rendering of Go outcomes, matching `Languages/Go/Conformance/oracle/lhlmain.go`
byte for byte: one result `OK v`, several `OK (v1,...,vn)`; `[]int` as `[a,b]`,
`bool` as `True`/`False`; a panic as `EXC panic:<kind>`. Test harness only: not
part of the semantics. -/

@[expose] public section

namespace Harness.Go
open _root_.Go

def render : Val → String
  | .int z => toString z
  | .bool b => if b then "True" else "False"
  | .slice xs _ _ => "[" ++ ",".intercalate (xs.map (fun z => toString z)) ++ "]"

def outcome : Except Abrupt (List Val) → String
  | .ok [v] => "OK " ++ render v
  | .ok vs => "OK (" ++ ",".intercalate (vs.map render) ++ ")"
  | .error (.panic k) => "EXC panic:" ++ k
  | .error .outOfFuel => "FUEL"
  | .error (.resource _) => "RESOURCE"
  | .error (.stuck w) => "STUCK " ++ w
  | .error a => "ABRUPT " ++ (repr a |>.pretty)

#guard outcome (.ok [.slice [1, -2] [] true]) == "OK [1,-2]"
#guard outcome (.ok [.slice [] [] false, .int 3, .bool false]) == "OK ([],3,False)"
#guard outcome (.error (.panic "index")) == "EXC panic:index"

end Harness.Go
