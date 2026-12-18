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

public import Python.Semantics.Interp
meta import Python.Semantics.Interp

/-! Canonical rendering of Python outcomes, matching `render` in
`Languages/Python/Conformance/oracle/oracle.py` byte for byte (strings escaped, so
one line per outcome). Test harness only:
not part of the semantics. -/

@[expose] public section

namespace Harness.Python
open Py

/-- The code points `escape` writes as `\uXXXX` (as `ESCAPED` in `oracle.py`): every
C0 control, DEL, U+0085, U+2028 and U+2029, so an outcome is always one line. -/
def escaped (c : Char) : Bool :=
  c.toNat < 0x20 || c.toNat == 0x7f || c.toNat == 0x85 || c.toNat == 0x2028 || c.toNat == 0x2029

def hex4 (n : Nat) : String :=
  let d := Nat.toDigits 16 n
  String.ofList (List.replicate (4 - d.length) '0' ++ d)

/-- A string's text in an outcome line: `escape` in `oracle.py`. -/
def escape (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '\\' then acc ++ "\\\\"
    else if escaped c then acc ++ "\\u" ++ hex4 c.toNat
    else acc.push c) ""

partial def render : Obj → String
  | .none => "None"
  | .bool b => if b then "True" else "False"
  | .int z => toString z
  | .str s => "s" ++ toString s.length ++ ":" ++ escape s
  | .tuple os => "(" ++ ",".intercalate (os.map render) ++ ")"
  | .list os => "[" ++ ",".intercalate (os.map render) ++ "]"

def outcome : Except Abrupt Obj → String
  | .ok o => "OK " ++ render o
  | .error (.exn c) => "EXC " ++ c
  | .error .outOfFuel => "FUEL"
  | .error (.resource _) => "RESOURCE"
  | .error (.stuck w) => "STUCK " ++ w
  | .error a => "ABRUPT " ++ (repr a |>.pretty)

-- The escaping agrees with `oracle.py` (`escape`) on each escaped class.
#guard escape "a\nb" == "a\\u000ab"
#guard escape "\\" == "\\\\"
#guard escape "\u001f\u007f\u0085\u2028\u2029" == "\\u001f\\u007f\\u0085\\u2028\\u2029"
#guard escape "é\u00a0" == "é\u00a0"
#guard render (.str "x\ry") == "s3:x\\u000dy"

end Harness.Python
