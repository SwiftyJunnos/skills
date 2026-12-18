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

/-! Unit tests of the Python slice's helpers, each against what CPython 3.12 gives. -/

@[expose] public section

namespace PythonTests.Interp
open Py

-- `PySlice_AdjustIndices` with step 1, on a length-5 sequence
#guard sliceList [0, 1, 2, 3, 4] (some 1) (some 3) == [1, 2]       -- xs[1:3]
#guard sliceList [0, 1, 2, 3, 4] (some (-2)) none == [3, 4]        -- xs[-2:]
#guard sliceList [0, 1, 2, 3, 4] (some 3) (some 1) == []           -- xs[3:1]
#guard sliceList [0, 1, 2, 3, 4] (some (-99)) (some 99) == [0, 1, 2, 3, 4]
#guard sliceList [0, 1, 2, 3, 4] (some 6) none == []               -- xs[6:]
#guard sliceList ([] : List Nat) (some (-1)) (some 1) == []
-- repetition by a non-positive count is empty
#guard repeatList [1, 2] (-3) == []
#guard repeatList [1, 2] 2 == [1, 2, 1, 2]

def P0 : Program := { funcs := [] }
def ev (e : Expr) : Except Abrupt Val := ((eval P0 100 e).run.run' {})

instance : BEq (Except Abrupt Val) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

-- [10, 20, 30][-1] == 30; [10][1] raises IndexError
#guard ev (.index (.mkList [.const (.int 10), .const (.int 20), .const (.int 30)]) (.const (.int (-1)))) == .ok (.int 30)
#guard ev (.index (.mkList [.const (.int 10)]) (.const (.int 1))) == .error (.exn "IndexError")
-- True + True == 2; min(3, True) is True (the first minimal item)
#guard ev (.bin .add (.const (.bool true)) (.const (.bool true))) == .ok (.int 2)
#guard ev (.builtin "min" [.const (.int 3), .const (.bool true)]) == .ok (.bool true)
-- min([]) raises ValueError; len(5) raises TypeError
#guard ev (.builtin "min" [.mkList []]) == .error (.exn "ValueError")
#guard ev (.builtin "len" [.const (.int 5)]) == .error (.exn "TypeError")
-- [] or 7 == 7; 0 and 1/0-free: 0 and x == 0
#guard ev (.or (.mkList []) (.const (.int 7))) == .ok (.int 7)
#guard ev (.and (.const (.int 0)) (.var 99)) == .ok (.int 0)
-- [1] == (1,) is False; [1] < [1, 0] is True; 1 < "a" raises TypeError
#guard ev (.cmp .eq (.mkList [.const (.int 1)]) (.mkTuple [.const (.int 1)])) == .ok (.bool false)
#guard ev (.cmp .lt (.mkList [.const (.int 1)]) (.mkList [.const (.int 1), .const (.int 0)])) == .ok (.bool true)
#guard ev (.cmp .lt (.const (.int 1)) (.const (.str "a"))) == .error (.exn "TypeError")
-- "abc"[1:] == "bc"; xs[None:2] == xs[:2]
#guard ev (.slice (.const (.str "abc")) (some (.const (.int 1))) none) == .ok (.str "bc")
#guard ev (.slice (.mkTuple [.const (.int 1), .const (.int 2), .const (.int 3)]) (some (.const .none)) (some (.const (.int 2))))
  == .ok (.tuple [.int 1, .int 2])

end PythonTests.Interp
