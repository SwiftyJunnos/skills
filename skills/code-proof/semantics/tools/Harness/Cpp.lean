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

public import Cpp.Semantics.Run
meta import Cpp.Semantics.Run

/-! Canonical rendering of Cpp outcomes, matching the printer that
`Languages/Cpp/Conformance/oracle/hooks.py` generates byte for byte: integers
in decimal, `bool` as `True`/`False`, a struct as `(f1,f2)`, an array as
`[a,b]`, no result (`void`) as `None`; `std::abort()` as `EXC abort` and
undefined behaviour as `EXC ub`. Test harness only: not part of the semantics. -/

@[expose] public section

namespace Harness.Cpp
open Cxx

partial def render : Val → String
  | .unit => "None"
  | .bool b => if b then "True" else "False"
  | .int _ z => toString z
  | .record _ fs => "(" ++ ",".intercalate (fs.map render) ++ ")"
  | .seq _ vs => "[" ++ ",".intercalate (vs.map render) ++ "]"
  | v => s!"UNRENDERABLE {repr v}"

def outcome : Except Abrupt Val → String
  | .ok v => "OK " ++ render v
  | .error (.fault "abort") => "EXC abort"
  | .error (.ub _) => "EXC ub"
  | .error .outOfFuel => "FUEL"
  | .error (.stuck w) => "STUCK " ++ w
  | .error a => "ABRUPT " ++ (repr a |>.pretty)

#guard outcome (.ok (.record "ns::Pair" [.seq (.int .i32) [.int .i32 1, .int .i32 (-2)], .bool true])) == "OK ([1,-2],True)"
#guard outcome (.ok .unit) == "OK None"
#guard outcome (.error (.fault "abort")) == "EXC abort"
#guard outcome (.error (.ub "x")) == "EXC ub"

end Harness.Cpp
