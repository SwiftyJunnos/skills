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

public import Java.Semantics.Interp
meta import Java.Semantics.Interp

/-! Canonical rendering of Java outcomes, matching `render` in
`Languages/Java/Conformance/oracle/Oracle.java` byte for byte. Test harness only:
not part of the semantics. -/

@[expose] public section

namespace Harness.Java
open _root_.Java

partial def render : Tree → String
  | .int z => toString z
  | .bool b => if b then "true" else "false"
  | .null => "null"
  | .list ts => "[" ++ ",".intercalate (ts.map render) ++ "]"
  | .record c ts => c ++ "(" ++ ",".intercalate (ts.map render) ++ ")"
  | .stale => "<stale>"

/-- Whether rendering throws: the result contains an invalidated view. -/
partial def stale : Tree → Bool
  | .list ts | .record _ ts => ts.any stale
  | .stale => true
  | _ => false

def outcome : Except Abrupt Tree → String
  | .ok t => if stale t then "UNRENDERABLE ConcurrentModificationException" else "OK " ++ render t
  | .error (.exn c) => "EXC " ++ c
  | .error .outOfFuel => "FUEL"
  | .error (.resource _) => "RESOURCE"
  | .error (.stuck w) => "STUCK " ++ w
  | .error a => "ABRUPT " ++ (repr a |>.pretty)

#guard render (.record "Page" [.list [.int 0, .null], .int (-3)]) == "Page([0,null],-3)"
#guard outcome (.ok (.record "Page" [.stale, .null])) == "UNRENDERABLE ConcurrentModificationException"

end Harness.Java
