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

public import Kotlin.Semantics.Interp
meta import Kotlin.Semantics.Interp

/-! Unit tests of the Kotlin slice's helpers and interpreter, each against what the
pinned Kotlin/JVM (kotlinc 2.4.21, Temurin 25.0.4.1+1, `java -ea`) gives. -/

@[expose] public section

namespace KotlinTests.Interp
open Kotlin

-- Int and Long wrap (JVM iadd/ladd); Long.toInt keeps the low 32 bits
#guard wrap32 2147483648 == -2147483648
#guard wrap32 (-2147483649) == 2147483647
#guard wrap64 9223372036854775808 == -9223372036854775808
#guard wrap32 4294967296 == 0            -- (4294967296L).toInt()
#guard wrap32 4294967297 == 1            -- (4294967297L).toInt()

def P0 : Program := { funcs := [] }
def ev (e : Expr) : Except Abrupt Val := ((eval P0 100 e).run.run' [])

instance : BEq (Except Abrupt Val) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

def L (z : Int) : Expr := .lit (.long z)
def I (z : Int) : Expr := .lit (.int z)
def lst (k : LKind) (zs : List Int) : Expr := .mkList k (zs.map L)

-- Long.MAX_VALUE + 1 wraps; minOf(3L, -1L) = -1
#guard ev (.bin .add (L 9223372036854775807) (L 1)) == .ok (.long (-9223372036854775808))
#guard ev (.min (L 3) (L (-1))) == .ok (.long (-1))
-- null!! throws NullPointerException; null ?: 4 is 4
#guard ev (.notNull (.lit .null)) == .error (.exn "NullPointerException")
#guard ev (.elvis (.lit .null) (L 4)) == .ok (.long 4)
-- get out of range: IndexOutOfBoundsException on ArrayList, SingletonList and
-- EmptyList; ArrayIndexOutOfBoundsException on listOf(a, b) (Arrays$ArrayList)
#guard ev (.lcall .get (lst .std [1, 2]) [I 2]) == .error (.exn "IndexOutOfBoundsException")
#guard ev (.lcall .get (lst .arrays [1, 2]) [I 2]) == .error (.exn "ArrayIndexOutOfBoundsException")
#guard ev (.lcall .get (lst .arrays [1, 2]) [I (-1)]) == .error (.exn "ArrayIndexOutOfBoundsException")
#guard ev (.lcall .get (lst .empty []) [I 0]) == .error (.exn "IndexOutOfBoundsException")
-- subList checks: from < 0, then to > size (IndexOutOfBounds), then from > to
-- (IllegalArgument); on EmptyList anything but (0, 0) is IndexOutOfBounds
#guard ev (.lcall .subList (lst .std [7]) [I 1, I 0]) == .error (.exn "IllegalArgumentException")
#guard ev (.lcall .subList (lst .std [7]) [I (-1), I 5]) == .error (.exn "IndexOutOfBoundsException")
#guard ev (.lcall .subList (lst .empty []) [I 1, I 0]) == .error (.exn "IndexOutOfBoundsException")
#guard ev (.lcall .subList (lst .empty []) [I 0, I 0]) == .ok (.list .empty [])
#guard ev (.lcall .subList (lst .arrays [1, 2, 3]) [I 1, I 3]) == .ok (.list .std [2, 3])
-- toList of an empty list is EmptyList
#guard ev (.lcall .toList (.lcall .subList (lst .std [1]) [I 0, I 0]) []) == .ok (.list .empty [])

/-- `fun f(xs: List<Long>): Long { val m = xs.toMutableList(); m.add(5L); m[0] = 9L;
return m[0] + m.size }`. -/
def mutProg : Program := { funcs := [{
  name := "f", params := [(0, .list)], body := .block [
    .assign 1 (.lcall .toMutableList (.var 0) []),
    .mcall .add 1 [L 5],
    .mcall .set 1 [I 0, L 9],
    .ret (.bin .add (.lcall .get (.var 1) [I 0]) (.i2l (.lcall .size (.var 1) [])))] }] }

#guard run mutProg 100 "f" [.list [1, 2]] == .ok (.long 12)
-- from an empty list: add makes [5], set(0, 9L) makes [9]
#guard run mutProg 100 "f" [.list []] == .ok (.long 10)

/-- `fun g(xs: List<Long>): Long { val m = xs.toMutableList(); m.addAll(m); return
m.size.toLong() }`: `addAll` reads its argument first, so `m` doubles. -/
def dblProg : Program := { funcs := [{
  name := "g", params := [(0, .list)], body := .block [
    .assign 1 (.lcall .toMutableList (.var 0) []),
    .mcall .addAll 1 [.var 1],
    .ret (.i2l (.lcall .size (.var 1) []))] }] }

#guard run dblProg 100 "g" [.list [1, 2, 3]] == .ok (.long 6)

-- The kernel runs the interpreter (refutation by computation).
example : (match run dblProg 100 "g" [.list [1, 2, 3]] with
    | .ok v => v == .long 6
    | .error _ => false) = true := by
  decide +kernel

example : (match ev (.lcall .get (lst .arrays [1, 2]) [I 2]) with
    | .error (.exn c) => c == "ArrayIndexOutOfBoundsException"
    | _ => false) = true := by
  decide +kernel

end KotlinTests.Interp
