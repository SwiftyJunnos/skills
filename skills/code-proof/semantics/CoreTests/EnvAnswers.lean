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

public import Core.EnvAnswers
meta import Core.EnvAnswers

/-! `Val.wellFormed` and `rangedEnv`: an answer no C++ object can hold is caught, a
well-formed one passes unchanged. -/

@[expose] public section

namespace CoreTests.EnvAnswers
open Cxx

#guard Val.wellFormed (.int .i32 2147483647)
#guard !Val.wellFormed (.int .i32 2147483648)
#guard !Val.wellFormed (.int .u8 (-1))
#guard Val.wellFormed (.record "R" [.int .u64 1, .unit, .bytes [1]])
#guard !Val.wellFormed (.record "R" [.int .u64 (-1)])
#guard Val.wellFormed (.seq (.int .i32) [.int .i32 1, .int .i32 2])
#guard !Val.wellFormed (.seq (.int .i32) [.int .i64 1])
#guard !Val.wellFormed (.opt (.int .i32) (some (.seq (.int .i32) [])))
#guard !Val.wellFormed (.tfield .bool true (.int .i32 1))
#guard !Val.wellFormed (.omap .bytes (.int .i8) [(.bytes [], .int .i8 128)])

/-- A model computing in unbounded `Int` (DIVERGENCES #25): `scale x = 10 * x`. -/
def scale : String → EnvFn
  | "t::scale", [.int .i32 x] => pure (.int .i32 (10 * x))
  | _, _ => .stop (.fault "unexpected call")

def runOf (fns : String → EnvFn) (x : Int) : Except EnvEnd Val :=
  ((fns "t::scale" [.int .i32 x]).run (fun _ => 0) 0).1

def isOk (r : Except EnvEnd Val) (z : Int) : Bool :=
  match r with
  | .ok (.int .i32 w) => w == z
  | _ => false

def isFault (r : Except EnvEnd Val) : Bool :=
  match r with
  | .error (.fault _) => true
  | _ => false

#guard isOk (runOf (rangedEnv scale) 7) 70
#guard isOk (runOf scale 300000000) 3000000000
#guard isFault (runOf (rangedEnv scale) 300000000)

/-! `typedEnv`: the answer's top-level shape is also one of the types the translation
lists for the entry (`envAnswers`); an unlisted entry is checked for well-formedness. -/

def wide : String → EnvFn
  | "t::scale", [.int .i32 x] => pure (.int .i64 x)
  | _, _ => .stop (.fault "unexpected call")

def sigs : List (String × List Ty) := [("t::scale", [.int .i32])]

#guard isOk (runOf (typedEnv sigs scale) 7) 70
#guard isFault (runOf (typedEnv sigs scale) 300000000)
#guard isFault (runOf (typedEnv sigs wide) 7)
#guard !isFault (runOf (typedEnv [] wide) 7)
#guard answerOk [("f", [.void, .record "$out"])] "f" (.record "$out" [.bool false])
#guard !answerOk [("f", [.void])] "f" (.int .i32 0)
#guard answerOk [("f", [.opt (.seq .bytes)])] "f" (.opt (.seq .bytes) none)

end CoreTests.EnvAnswers
