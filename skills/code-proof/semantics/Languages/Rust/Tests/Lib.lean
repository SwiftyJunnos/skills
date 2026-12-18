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
meta import Rust.Lib.F64

/-! Unit tests of the Rust library tables' dispatch (`CxxLib.rustLib`, and
`CxxLib.rustLibF64`, which adds `rust::f64::…`): the `std::optional` keys the
frontend emits for an `Option`, and the keys outside each table, which are
`stuck`. -/

@[expose] public section

namespace RustTests.Lib
open Cxx CxxLib

def callWith (lib : Lib) (f : String) (args : List Val) : Except Abrupt Val :=
  (((lib f args).run).run fun _ => 0).run' {}

def call := callWith rustLib
def callF := callWith rustLibF64

def ok (r : Except Abrupt Val) (v : Val) : Bool :=
  match r with
  | .ok x => x == v
  | .error _ => false

def isUB : Except Abrupt Val → Bool
  | .error (.ub _) => true
  | _ => false

def isStuck : Except Abrupt Val → Bool
  | .error (.stuck _) => true
  | _ => false

def some7 : Val := .opt (.int .i32) (some (.int .i32 7))
def none' : Val := .opt (.int .i32) none

#guard ok (call "std::optional::has_value" [some7]) (.bool true)
#guard ok (call "std::optional::has_value" [none']) (.bool false)
#guard ok (call "std::optional::operator*" [some7]) (.int .i32 7)
#guard isUB (call "std::optional::operator*" [none'])
-- Near misses: an `std::optional` key the frontend does not emit, a wrong
-- argument, and C++ library keys, none of which the Rust table models.
#guard isStuck (call "std::optional::value" [some7])
#guard isStuck (call "std::optional::has_value" [.int .i32 7])
#guard isStuck (call "std::vector::size" [.seq (.int .i32) []])
#guard isStuck (call "folly::Optional::has_value" [some7])
#guard isStuck (call "env::f" [])
-- The `rust::…` keys still dispatch.
#guard ok (call "rust::option::discriminant" [some7]) (.int .i64 1)
-- `rust::f64::…` is in `rustLibF64` only.
#guard isStuck (call "rust::f64::gt" [.f64 0x4000000000000000, .f64 0x3FF0000000000000])
#guard ok (callF "rust::f64::gt" [.f64 0x4000000000000000, .f64 0x3FF0000000000000]) (.bool true)
-- `rustLibF64` dispatches every other key as `rustLib`.
#guard ok (callF "rust::option::discriminant" [some7]) (.int .i64 1)
#guard ok (callF "std::optional::operator*" [some7]) (.int .i32 7)
#guard isUB (callF "std::optional::operator*" [none'])
#guard isStuck (callF "std::optional::value" [some7])
#guard isStuck (callF "std::vector::size" [.seq (.int .i32) []])
#guard isStuck (callF "rust::f64::gt" [.f64 0x4000000000000000])
#guard isStuck (callF "rust::f64::sqrt" [.f64 0x4000000000000000])

end RustTests.Lib
