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

public import Java.Semantics.Interp
meta import Java.Semantics.Interp

/-! Unit tests of the Java slice's helpers and interpreter, each against what the
pinned JDK (Temurin 25.0.4.1+1, `java -ea -esa -XX:AutoBoxCacheMax=127`) gives. -/

@[expose] public section

namespace JavaTests.Interp
open Java

-- int and long wrap (JLS 15.18.2)
#guard wrap32 2147483648 == -2147483648
#guard wrap32 (-2147483649) == 2147483647
#guard wrap64 9223372036854775808 == -9223372036854775808
#guard wrap32 4294967296 == 0            -- (int) (1L << 32)

def P0 : Program := { funcs := [] }
def ev (e : Expr) : Except Abrupt Val := ((eval P0 100 e).run.run' {})

instance : BEq (Except Abrupt Val) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

def L (z : Int) : Expr := .lit (.long z)
def I (z : Int) : Expr := .lit (.int z)

-- Long.MAX_VALUE + 1 wraps; Math.min(3L, -1L) = -1
#guard ev (.bin .add (L 9223372036854775807) (L 1)) == .ok (.long (-9223372036854775808))
#guard ev (.min (L 3) (L (-1))) == .ok (.long (-1))
-- unboxing null throws NullPointerException; a null receiver too
#guard ev (.unbox (.lit .null)) == .error (.exn "NullPointerException")
#guard ev (.lcall .size (.lit .null) []) == .error (.exn "NullPointerException")
-- on an empty ArrayList: get(0) IndexOutOfBoundsException; subList(1, 0)
-- IllegalArgumentException; subList(0, 1) and subList(-1, 5)
-- IndexOutOfBoundsException (fromIndex < 0, then toIndex > size, then from > to)
#guard ev (.lcall .get (.newList none) [I 0]) == .error (.exn "IndexOutOfBoundsException")
#guard ev (.lcall .subList (.newList none) [I 1, I 0]) == .error (.exn "IllegalArgumentException")
#guard ev (.lcall .subList (.newList none) [I 0, I 1]) == .error (.exn "IndexOutOfBoundsException")
#guard ev (.lcall .subList (.newList none) [I (-1), I 5]) == .error (.exn "IndexOutOfBoundsException")
#guard ev (.lcall .subList (.newList none) [I 0, I 0]) == .ok (.ref 1)

/-- `static long f(List<Long> xs) { List<Long> v = xs.subList(0, 1); xs.add(5L);
return v.size(); }`: the view is invalidated by the structural change of `xs`. -/
def cmeProg : Program := { funcs := [{
  name := "f", params := [(0, .list)], body := .block [
    .assign 1 (.lcall .subList (.var 0) [I 0, I 1]),
    .expr (.lcall .add (.var 0) [.box (L 5)]),
    .ret (some (.i2l (.lcall .size (.var 1) [])))] }] }

#guard (match run cmeProg 100 "f" [.list [.int 7]] with
  | .error (.exn c) => c == "ConcurrentModificationException" | _ => false)

/-- `static List<Long> g(List<Long> xs) { List<Long> v = xs.subList(1, 2); v.add(9L);
v.set(0, 4L); return xs; }`: writes through a view reach the backing list. -/
def viewProg : Program := { funcs := [{
  name := "g", params := [(0, .list)], body := .block [
    .assign 1 (.lcall .subList (.var 0) [I 1, I 2]),
    .expr (.lcall .add (.var 1) [.box (L 9)]),
    .expr (.lcall .set (.var 1) [I 0, .box (L 4)]),
    .ret (some (.var 0))] }] }

#guard (run viewProg 100 "g" [.list [.int 1, .int 2, .int 3]]).toOption.map
  (· == .list [.int 1, .int 4, .int 9, .int 3]) == some true

-- The kernel runs the interpreter (refutation by computation).
example : (match run viewProg 100 "g" [.list [.int 1, .int 2, .int 3]] with
    | .ok t => t == .list [.int 1, .int 4, .int 9, .int 3]
    | .error _ => false) = true := by
  decide +kernel

end JavaTests.Interp
