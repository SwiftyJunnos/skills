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

public import C.Lib.F64
public import C.Semantics.Run
public import Harness.C
meta import C.Lib.F64
meta import Harness.C
meta import Lean

/-! The constants `CLib.lib` reaches (its type and value, transitively) come from no
FloatLib or Mathlib module: a statement about a program without `double` names `CLib.lib`,
and a checker that re-checks every constant a statement reaches (a pinned theorem's export
and kernel replay) must not meet FloatLib's binary64 model or Mathlib's reals there.
`CLib.libF64` does reach FloatLib, which checks that the walk sees it. Below, the dispatch of
the two tables: `c::f64::…` is `stuck` in `CLib.lib` and computed in `CLib.libF64`, which
passes every other key to `CLib.lib`. -/

@[expose] public section

namespace CTests.LibClosure
open Lean Cxx C

/-- The constants reachable from `root` that a module of a package `pkgs` names
(by the module's first component) defines. -/
meta def heavyConsts (env : Environment) (root : Name) (pkgs : List Name) : Array Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut todo := #[root]
  let mut bad := #[]
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some i := env.getModuleIdxFor? c then
      if pkgs.contains (env.header.moduleNames[i.toNat]!).getRoot then
        bad := bad.push c
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet do
        unless seen.contains d do todo := todo.push d
  return bad

meta def check (root : Name) (expectHeavy : Bool) : CoreM Unit := do
  let bad := heavyConsts (← getEnv) root [`FloatLib, `Mathlib]
  if expectHeavy then
    if bad.isEmpty then throwError "{root} reaches no FloatLib or Mathlib constant"
  else unless bad.isEmpty do
    throwError "{root} reaches {bad.size} FloatLib or Mathlib constants, e.g. {bad.toList.take 5}"

#eval check ``CLib.lib false
#eval check ``C.runCase false
#eval check ``CLib.libF64 true

def call (lib : Lib) (f : String) (args : List Val) : Except Abrupt Val :=
  (((lib f args).run).run fun _ => 0).run' {}

def isOk (r : Except Abrupt Val) (v : Val) : Bool :=
  match r with
  | .ok w => w == v
  | .error _ => false

def isStuck : Except Abrupt Val → Bool
  | .error (.stuck _) => true
  | _ => false

def one : Val := .f64 0x3FF0000000000000
def two : Val := .f64 0x4000000000000000

-- 1.0 + 1.0 = 2.0, 1.0 < 2.0
#guard isStuck (call CLib.lib "c::f64::add" [one, one])
#guard isOk (call CLib.libF64 "c::f64::add" [one, one]) two
#guard isStuck (call CLib.lib "c::f64::lt" [one, two])
#guard isOk (call CLib.libF64 "c::f64::lt" [one, two]) (.bool true)
-- Near misses in `CLib.libF64`: an entry it does not model, a wrong argument.
#guard isStuck (call CLib.libF64 "c::f64::sqrt" [one])
#guard isStuck (call CLib.libF64 "c::f64::add" [one])
-- Every other key as `CLib.lib`.
#guard (match call CLib.libF64 "c::abort" [] with | .error (.fault "abort") => true | _ => false)
#guard isOk (call CLib.libF64 "c::isdigit" [.int .i32 48]) (.int .i32 2048)
#guard isStuck (call CLib.libF64 "c::nothing" [])

/-- ```
int round_trip(int x) { double d = x; return (int)d; }
``` -/
def roundTripF : Func := { name := "round_trip", params := [0], body := .block [
  .decl 1 (.lib "c::f64::of_int" [.var 0]),
  .ret (some (.lib "c::f64::to_int" [.var 1, .lit (.int .i32 0)]))] }

def P : Program := { funcs := [roundTripF] }
def sigs : List (String × List CTy × CTy) := [("round_trip", ([.int], .int))]

-- `C.runCase` runs with the table it is given, `CLib.lib` by default.
#guard Harness.C.outcome (C.runCase P [] sigs 1000 "round_trip" [.int (-7)]) |>.startsWith "STUCK"
#guard Harness.C.outcome (C.runCase P [] sigs 1000 "round_trip" [.int (-7)] CLib.libF64) == "OK -7"

end CTests.LibClosure
