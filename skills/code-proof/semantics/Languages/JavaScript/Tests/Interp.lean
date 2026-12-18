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

public import JavaScript.Semantics.Interp
meta import JavaScript.Semantics.Interp

/-! Unit tests of the JavaScript slice's helpers, each against what Node 24.21.0
gives (the expected values were printed by `node` under the pinned binary). -/

@[expose] public section

namespace JavaScriptTests.Interp
open Js

-- `Array.prototype.slice` bounds on a length-5 array
#guard sliceList [0, 1, 2, 3, 4] (relIndex 5 1) (relIndex 5 3) == [1, 2]    -- slice(1, 3)
#guard sliceList [0, 1, 2, 3, 4] (relIndex 5 (-2)) 5 == [3, 4]              -- slice(-2)
#guard sliceList [0, 1, 2, 3, 4] (relIndex 5 3) (relIndex 5 1) == []        -- slice(3, 1)
#guard sliceList [0, 1, 2, 3, 4] (relIndex 5 (-99)) (relIndex 5 99) == [0, 1, 2, 3, 4]
#guard sliceList [0, 1, 2] (relIndex 3 1) (relIndex 3 (-1)) == [1]          -- [1,2,3].slice(1,-1) = [2]

def P0 : Program := { funcs := [] }
def ev (e : Expr) : Except Abrupt Val := ((eval P0 100 e).run.run' {})

instance : BEq (Except Abrupt Val) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

def n (z : Int) : Expr := .const (.num z)
-- [10, 20][1] === 20; [10][1] and [10][-1] are undefined (no bounds error)
#guard ev (.index (.mkArr [n 10, n 20]) (n 1)) == .ok (.num 20)
#guard ev (.index (.mkArr [n 10]) (n 1)) == .ok .undef
#guard ev (.index (.mkArr [n 10]) (n (-1))) == .ok .undef
-- indexing a non-array is outside the slice (stuck); null.length throws
-- TypeError; (5).length is undefined
#guard ev (.index (.const .null) (n 0)) == .error (.stuck "indexing a non-array (ToPropertyKey)")
#guard ev (.index (n 1) (n 0)) == .error (.stuck "indexing a non-array (ToPropertyKey)")
#guard ev (.length (.const .null)) == .error (.exn "TypeError")
#guard ev (.length (n 5)) == .ok .undef
-- 2^53 - 1 + 1 leaves the safe integers
#guard ev (.bin .add (n maxSafe) (n 1)) == .error (.range "Number result beyond 2^53 - 1")
-- [] === [] is false (identity); 0 || 7 is 7; [] && 3 is 3
#guard ev (.bin .seq (.mkArr []) (.mkArr [])) == .ok (.bool false)
#guard ev (.or (n 0) (n 7)) == .ok (.num 7)
#guard ev (.and (.mkArr []) (n 3)) == .ok (.num 3)
-- [].push(...5) throws TypeError; Math.min(3, -1, 2) is -1
#guard ev (.push (.mkArr []) [(true, n 5)]) == .error (.exn "TypeError")
#guard ev (.min [n 3, n (-1), n 2]) == .ok (.num (-1))

/-- `function f(a, b) { const xs = [a]; xs.push(b); return [xs.length, xs]; }` -/
def pushProg : Program := { funcs := [{
  name := "f", params := [0, 1], sig := [[.num], [.undef, .num]], body := .block [2] [
    .decl 2 (.mkArr [.var 0]),
    .expr (.push (.var 2) [(false, .var 1)]),
    .ret (some (.mkArr [.length (.var 2), .var 2]))] }] }

#guard (run pushProg 100 "f" [.num 1, .num 2]).toOption.map (· == .arr [.num 2, .arr [.num 1, .num 2]]) == some true
-- The kernel runs the interpreter (refutation by computation): f(1) has b undefined.
example : (match run pushProg 100 "f" [.num 1] with
    | .ok o => o == .arr [.num 2, .arr [.num 1, .undef]]
    | .error _ => false) = true := by
  decide +kernel

-- A call outside the signature is refused, not run.
#guard (match run pushProg 100 "f" [.null] with | .error (.stuck _) => true | _ => false)

end JavaScriptTests.Interp
