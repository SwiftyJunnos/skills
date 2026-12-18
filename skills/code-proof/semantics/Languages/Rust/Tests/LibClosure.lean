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

public import Rust.Lib.F64
meta import Lean

/-! The constants `CxxLib.rustLib` reaches (its type and value, transitively) come from no
FloatLib or Mathlib module: a statement about a translation without `f64` names `rustLib`,
and a checker that re-checks every constant a statement reaches (a pinned theorem's export
and kernel replay) must not meet FloatLib's binary64 model or Mathlib's reals there.
`CxxLib.rustLibF64` does reach FloatLib, which checks that the walk sees it. -/

@[expose] public section

namespace RustTests.LibClosure
open Lean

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

#eval check ``CxxLib.rustLib false
#eval check ``CxxLib.rustLibF64 true

end RustTests.LibClosure
