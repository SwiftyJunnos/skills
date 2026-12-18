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

public import Core.Lib

/-! The Rust standard-library models other than `f64` (`Rust.Lib.F64`), and the library
table of Rust translations, `CxxLib.rustLib`. Nothing here imports FloatLib: a statement
about a translation without `f64` names `rustLib` only, and a checker that re-checks every
constant a statement reaches (a pinned theorem's export and kernel replay) would otherwise
re-check FloatLib's binary64 model and the Mathlib it builds on. `Rust/Tests/LibClosure.lean`
checks that `rustLib` reaches no FloatLib or Mathlib constant. -/

@[expose] public section

namespace CxxLib.Rust

open Cxx

/-- A slice iterator: the elements and the position of the next one. -/
def iter (s : Val) (i : Nat) : Val := .record "rust::slice_iter" [s, .int .u64 i]

/-- `BTreeMap::insert`: replaces the value of an existing key (unlike C++'s
`std::map::insert`); entries stay sorted by key. -/
def insertSorted (k v : Val) : List (Val × Val) → List (Val × Val)
  | [] => [(k, v)]
  | (k', v') :: es =>
      match Val.cmp k k' with
      | some .lt => (k, v) :: (k', v') :: es
      | some .eq => (k, v) :: es
      | _ => (k', v') :: insertSorted k v es

/-- Rust standard-library models, keyed as `frontend/rs2lhl.py` emits them. -/
def lib (f : String) (args : List Val) : M Val :=
  match f, args with
  | "slice_iter::new", [s@(.seq _ _)] => pure (iter s 0)
  | "slice_iter::next", [.record "rust::slice_iter" [s@(.seq t vs), .int _ i]] =>
      match vs[i.toNat]? with
      | some v => pure (.record "pair" [iter s (i.toNat + 1), .opt t (some v)])
      | none => pure (.record "pair" [iter s i.toNat, .opt t none])
  | "option::discriminant", [.opt _ o] => pure (.int .i64 (if o.isSome then 1 else 0))
  | "btreemap::get", [.omap _ v es, k] => pure (.opt v ((es.find? (·.1 == k)).map (·.2)))
  | "btreemap::insert", [.omap kt vt es, k, v] => pure (.omap kt vt (insertSorted k v es))
  | "undefined_behavior", [] => throw (.ub "unreachable code reached")
  | _, _ => stuck s!"rust::{f}" args

/-- An `Option` read through the `std::optional` keys the frontend emits:
`has_value` is `is_some`; `operator*` is the payload, and on `None` it is
undefined (the frontend emits it only where the value is `Some`). -/
def option (f : String) (args : List Val) : M Val :=
  match f, args with
  | "has_value", [.opt _ o] => pure (.bool o.isSome)
  | "operator*", [.opt _ (some v)] => pure v
  | "operator*", [.opt _ none] => throw (.ub "dereferencing an empty optional")
  | _, _ => stuck s!"optional::{f}" args

end CxxLib.Rust

namespace CxxLib

open Cxx

/-- The library for Rust translations without `f64`: the `rust::…` models and the two
`std::optional` entries the frontend emits for an `Option` (`has_value`, `operator*`, as
`stdLib` models them). Every other key is outside this table, so reaching it is `stuck`; in
particular `rust::f64::…` is in `rustLibF64` (`Rust.Lib.F64`), not here. -/
def rustLib : Lib := fun f args =>
  match splitName f with
  | "rust" :: rest => Rust.lib ("::".intercalate rest) args
  | ["std", "optional", m] => Rust.option m args
  | _ => throw (.stuck s!"no library model for {f}")

end CxxLib
