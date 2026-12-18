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

public import Erlang.Semantics.Interp
meta import Erlang.Semantics.Interp

@[expose] public section

namespace Harness.Erlang
open _root_.Erlang

mutual
def render : Val → String
  | .int z => toString z
  | .float b => "f:" ++ toString b
  | .atom a => "a:" ++ a
  | .tuple vs => "(" ++ ",".intercalate (renderList vs) ++ ")"
  | .nil => "[]"
  | .cons h t => "[" ++ render h ++ renderTail t ++ "]"
  | .fn key _ => "fun:" ++ key
  | .map ks vs =>
      "#{" ++ ",".intercalate (List.zipWith (· ++ "=>" ++ ·) (renderList ks) (renderList vs)) ++ "}"
def renderList : List Val → List String
  | [] => []
  | v :: vs => render v :: renderList vs
def renderTail : Val → String
  | .nil => ""
  | .cons h t => "," ++ render h ++ renderTail t
  | v => "|" ++ render v
end

def outcome : Except Abrupt Val → String
  | .ok v => "OK " ++ render v
  | .error (.exc cls reason) => "EXC " ++ cls ++ ":" ++ render reason
  | .error .outOfFuel => "FUEL"
  | .error (.stuck why) => "STUCK " ++ why

#guard render (.map [.int 1, .atom "a"] [.fn "f/1" 1, .nil]) == "#{1=>fun:f/1,a:a=>[]}"
#guard render (.cons (.int 1) (.cons (.int 2) (.atom "end"))) == "[1,2|a:end]"
end Harness.Erlang
