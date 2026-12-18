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

public import Core.Interp
meta import Core.Interp

/-! Iterating an unordered map (`folly::F14FastMap`) visits its entries in an
order the program cannot rely on: any permutation is allowed, chosen by the
oracle, as for an unordered set. Insertion order is one of them, not the only
one. (No C++ program can test this here: F14 needs folly's compiled library.) -/

@[expose] public section

namespace CxxTests.UnorderedMapOrder
open Cxx

def elementsWith (oracle : Nat → Nat) (v : Val) : Except Abrupt (List Val) :=
  (((elements 16 v).run).run oracle).run' {}

def i64 (z : Int) : Val := .int .i64 z
def pair (k v : Int) : Val := .record "pair" [i64 k, i64 v]

/-- `F14FastMap<int64_t, int64_t> m; m[1] = 10; m[2] = 20;` -/
def m : Val := .umap (.int .i64) (.int .i64) [(i64 1, i64 10), (i64 2, i64 20)]

def isElems (r : Except Abrupt (List Val)) (es : List Val) : Bool :=
  match r with
  | .ok xs => xs == es
  | .error _ => false

-- One oracle visits the entries in insertion order,
#guard isElems (elementsWith (fun _ => 0) m) [pair 1 10, pair 2 20]
-- another in the other order.
#guard isElems (elementsWith (fun _ => 1) m) [pair 2 20, pair 1 10]

end CxxTests.UnorderedMapOrder
