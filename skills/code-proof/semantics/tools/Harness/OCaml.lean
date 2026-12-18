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

public import OCaml.Semantics.Interp

@[expose] public section

namespace Harness.OCaml
open _root_.OCaml
/-- OCaml's `String.escaped` (stdlib bytes.ml `escaped`, 5.5.1): `"` and `\` and `\n \t \r \b`
escaped, other printable ASCII bytes kept, every other byte as `\ddd` (decimal). -/
def escaped (bs : List Nat) : String :=
  String.join (bs.map fun c =>
    if c == 34 then "\\\"" else if c == 92 then "\\\\" else if c == 10 then "\\n"
    else if c == 9 then "\\t" else if c == 13 then "\\r" else if c == 8 then "\\b"
    else if 32 ≤ c ∧ c ≤ 126 then (Char.ofNat c).toString
    else "\\" ++ toString (c / 100) ++ toString (c / 10 % 10) ++ toString (c % 10))
mutual
def render : Val → String
  | .int z => toString z
  | .bool b => if b then "true" else "false"
  | .unit => "()"
  | .list vs => "[" ++ ",".intercalate (renderList vs) ++ "]"
  | .none => "None"
  | .some v => "Some(" ++ render v ++ ")"
  | .tuple vs => "(" ++ ",".intercalate (renderList vs) ++ ")"
  | .message s => "s" ++ toString s.length ++ ":" ++ s
  | .fn _ => "<fun>"
  | .closure _ _ _ => "<fun>"
  | .ctor c => c
  | .arr vs => "[|" ++ ";".intercalate (renderList vs) ++ "|]"
  | .hidden => "<hidden>"
  | .loc _ => "<loc>"
  | .exn n _ => "<exn " ++ n ++ ">"
  | .str bs => "s" ++ toString bs.length ++ ":" ++ escaped bs
  | .uninit => "<uninit>"
  | .frozen => "<frozen>"
def renderList : List Val → List String
  | [] => []
  | v :: vs => render v :: renderList vs
end
def outcome : Except Abrupt Val → String
  | .ok v => "OK " ++ render v
  | .error (.exc n []) => "EXC " ++ n
  | .error (.exc n vs) => "EXC " ++ n ++ "(" ++ ",".intercalate (renderList vs) ++ ")"
  | .error .resource => "RESOURCE"
  | .error .outOfFuel => "FUEL"
  | .error (.stuck s) => "STUCK " ++ s
end Harness.OCaml
