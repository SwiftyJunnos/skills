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

public import Swift.Semantics.Interp
meta import Swift.Semantics.Interp

/-! Unit tests of the Swift slice's helpers and interpreter, each against what the
pinned compiler (Swift 6.4.0, `-Onone -swift-version 6`) gives. -/

@[expose] public section

namespace SwiftTests.Interp
open Swift

#guard wrap64 9223372036854775808 == -9223372036854775808
#guard inRange intMax && inRange intMin && !inRange (intMax + 1)

def P0 : Program := { funcs := [] }
def ev (e : Expr) : Except Abrupt Val := ((eval P0 100 e).run.run' [])

def isTrap (r : Except Abrupt Val) : Bool := match r with | .error .trap => true | _ => false
def isOk (r : Except Abrupt Val) (v : Val) : Bool := match r with | .ok w => w == v | _ => false

def I (z : Int) : Expr := .lit (.int z)
def A (zs : List Int) : Expr := .lit (.arr zs)

-- Int.max + 1 traps; &+ wraps; -Int.min traps; Int.min / -1 and % -1 trap; / 0 traps
#guard isTrap (ev (.bin .add (I intMax) (I 1)))
#guard isOk (ev (.bin .wadd (I intMax) (I 1))) (.int intMin)
#guard isTrap (ev (.neg (I intMin)))
#guard isTrap (ev (.bin .div (I intMin) (I (-1))))
#guard isTrap (ev (.bin .rem (I intMin) (I (-1))))
#guard isTrap (ev (.bin .div (I 1) (I 0)))
-- truncating division: -7 / 2 = -3, -7 % 2 = -1, 7 % -2 = 1
#guard isOk (ev (.bin .div (I (-7)) (I 2))) (.int (-3))
#guard isOk (ev (.bin .rem (I (-7)) (I 2))) (.int (-1))
#guard isOk (ev (.bin .rem (I 7) (I (-2)))) (.int 1)
-- a slice keeps the base's indices: [1,2,3][1..<3] has startIndex 1, s[1] = 2,
-- s[0] traps; [1,2,3][2..<1] traps (lowerBound > upperBound); [1,2,3][0..<4] traps
#guard isOk (ev (.startIndex (.sub (A [1, 2, 3]) (I 1) (I 3)))) (.int 1)
#guard isOk (ev (.index (.sub (A [1, 2, 3]) (I 1) (I 3)) (I 1))) (.int 2)
#guard isTrap (ev (.index (.sub (A [1, 2, 3]) (I 1) (I 3)) (I 0)))
#guard isTrap (ev (.sub (A [1, 2, 3]) (I 2) (I 1)))
#guard isTrap (ev (.sub (A [1, 2, 3]) (I 0) (I 4)))
#guard isOk (ev (.toArray (.sub (.sub (A [1, 2, 3, 4]) (I 1) (I 4)) (I 2) (I 3)))) (.arr [3])
-- nil! traps; nil ?? 4 = 4
#guard isTrap (ev (.force (.lit .none)))
#guard isOk (ev (.coalesce (.lit .none) (I 4))) (.int 4)

/-- `func f(_ xs: [Int]) -> Int { var ys = xs; ys.append(9); ys[0] += 1;
return ys[0] + ys.count }`: arrays are values (xs unchanged). -/
def mutProg : Program := { funcs := [{
  name := "f", params := [(0, .arr)], body := .block [
    .assign 1 (.var 0),
    .append 1 (I 9),
    .setIndex 1 (I 0) (I 1) (some .add),
    .ret (some (.tup [.bin .add (.index (.var 1) (I 0)) (.count (.var 1)), .var 0]))] }] }

#guard isOk (run mutProg 100 "f" [.list [5]]) (.tup [.int 8, .arr [5]])
#guard isTrap (run mutProg 100 "f" [.list []]) == false
#guard isOk (run mutProg 100 "f" [.list []]) (.tup [.int 11, .arr []])

-- The kernel runs the interpreter (refutation by computation).
example : isOk (run mutProg 100 "f" [.list [5]]) (.tup [.int 8, .arr [5]]) = true := by
  decide +kernel

example : isTrap (ev (.sub (A [1, 2, 3]) (I 2) (I 1))) = true := by
  decide +kernel

end SwiftTests.Interp
