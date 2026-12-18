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

public import TypeScript.Semantics.Interp
meta import TypeScript.Semantics.Interp

/-! Unit tests of the TypeScript slice: a program as `ts2lhl.py` translates it,
run by the (shared JavaScript) interpreter; expected values printed by the pinned
tsc 7.0.2 + Node 24.21.0. -/

@[expose] public section

namespace TypeScriptTests.Interp
open Js

/-- `ts2lhl.py` of
```
function window(xs: number[], from: number, width: number): [number[], number | null] {
  const stop = Math.min(from + width, xs.length);
  return [xs.slice(from, stop), stop < xs.length ? stop : null];
}
```
The signature comes from the TypeScript types: `xs` only an array (JavaScript
alone would infer `[.arr, .null, .undef]`, as `.length` on null/undefined throws). -/
def windowProg : Ts.Program := { funcs := [{
  name := "window", params := [0, 1, 2], sig := [[.arr], [.num], [.num]],
  body := (.block [3] [(.decl 3 (.min [(.bin .add (.var 1) (.var 2)), (.length (.var 0))])),
    (.ret (some (.mkArr [(.slice (.var 0) [(.var 1), (.var 3)]),
      (.cond (.bin .lt (.var 3) (.length (.var 0))) (.var 3) (.const .null))])))]) }] }

def isOk (r : Except Abrupt Obj) (o : Obj) : Bool :=
  match r with
  | .ok v => v == o
  | .error _ => false

-- window([1, 2, 3], 1, 1) is [[2], 2]; window([1, 2, 3], 2, 5) is [[3], null]
#guard isOk (Ts.run windowProg 100 "window" [.arr [.num 1, .num 2, .num 3], .num 1, .num 1])
  (.arr [.arr [.num 2], .num 2])
#guard isOk (Ts.run windowProg 100 "window" [.arr [.num 1, .num 2, .num 3], .num 2, .num 5])
  (.arr [.arr [.num 3], .null])
-- A cursor past the end: an empty page and null.
example : isOk (Ts.run windowProg 100 "window" [.arr [.num 1, .num 2], .num 7, .num 1])
    (.arr [.arr [], .null]) = true := by
  decide +kernel
-- null for `xs` is outside the TypeScript signature: refused, not run.
#guard (match Ts.run windowProg 100 "window" [.null, .num 0, .num 1] with
  | .error (.stuck _) => true | _ => false)

end TypeScriptTests.Interp
