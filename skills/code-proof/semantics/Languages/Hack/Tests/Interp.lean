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

public import Hack.Semantics.Interp
meta import Hack.Semantics.Interp

/-! Unit tests of the Hack slice's interpreter, each against what the pinned
HHVM 6.79.0-dev (interpreter, JIT off; `Languages/Hack/oracle.toml`) printed. -/

@[expose] public section

namespace HackTests.Interp
open Hack

def P0 : Program := { funcs := [] }
def ev (e : Expr) : Except Abrupt Val := (eval P0 100 e).run.run' { locals := [], steps := 1000 }

def i (z : Int) : Expr := .const (.int z)
def lit (zs : List Int) : Expr := .vec (zs.map i)
def nul : Expr := .const .null

def same : Except Abrupt Val → Except Abrupt Val → Bool
  | .ok a, .ok b => a == b
  | .error (.exc a), .error (.exc b) => a == b
  | _, _ => false

def iv (zs : List Int) : Val := .vec (zs.map .int)

-- int wraps at 64 bits: PHP_INT_MAX + 1, PHP_INT_MIN - 1, -PHP_INT_MIN
#guard same (ev (.bin .add (i intMax) (i 1))) (.ok (.int intMin))
#guard same (ev (.bin .sub (i intMin) (i 1))) (.ok (.int intMax))
#guard same (ev (.neg (i intMin))) (.ok (.int intMin))
-- vec[0, 1][2] and [-1]: OutOfBoundsException
#guard same (ev (.index (lit [0, 1]) (i 2))) (.error (.exc "OutOfBoundsException"))
#guard same (ev (.index (lit [0, 1]) (i (-1)))) (.error (.exc "OutOfBoundsException"))
-- Vec\slice: (2,1) and (3,1) on [0,1] are []; (-1,1) is [1]; (0,-1) and
-- (-4,1) on three elements throw HH\InvariantException; (1, PHP_INT_MAX) is [1];
-- (PHP_INT_MAX, 1) is []; the length is checked before the offset
#guard same (ev (.slice (lit [0, 1]) (i 2) (some (i 1)))) (.ok (iv []))
#guard same (ev (.slice (lit [0, 1]) (i 3) (some (i 1)))) (.ok (iv []))
#guard same (ev (.slice (lit [0, 1]) (i (-1)) (some (i 1)))) (.ok (iv [1]))
#guard same (ev (.slice (lit [0, 1]) (i 0) (some (i (-1))))) (.error (.exc "HH\\InvariantException"))
#guard same (ev (.slice (lit [1, 2, 3]) (i (-4)) (some (i 1)))) (.error (.exc "HH\\InvariantException"))
#guard same (ev (.slice (lit [1, 2, 3]) (i (-9)) (some (i (-1))))) (.error (.exc "HH\\InvariantException"))
#guard same (ev (.slice (lit [0, 1]) (i 1) (some (i intMax)))) (.ok (iv [1]))
#guard same (ev (.slice (lit [1, 2, 3]) (i intMax) (some (i 1)))) (.ok (iv []))
#guard same (ev (.slice (lit [1, 2, 3]) (i (-2)) none)) (.ok (iv [2, 3]))
-- Vec\concat, (int)min, ===
#guard same (ev (.concat [lit [1], lit [2], lit [3]])) (.ok (iv [1, 2, 3]))
#guard same (ev (.min [i 3, i 1, i 2])) (.ok (.int 1))
#guard same (ev (.bin .eq (i 0) nul)) (.ok (.bool false))
#guard same (ev (.bin .eq (lit [1, 2]) (lit [1, 2]))) (.ok (.bool true))
-- && and || short-circuit (the right operand would throw)
#guard same (ev (.and (.const (.bool false)) (.bin .eq (.index (lit []) (i 0)) (i 0)))) (.ok (.bool false))
#guard same (ev (.or (.const (.bool true)) (.bin .eq (.index (lit []) (i 0)) (i 0)))) (.ok (.bool true))

/-- `function f(vec<int> $a): (vec<int>, vec<int>, int) { $b = $a; $b[0] = 99;
$b[] = 30; $c = Vec\slice($a, 0, 1); $c[0] = 88; return tuple($a, $b, C\count($c)); }`,
slots a 0, b 1, c 2: vec is a value (HHVM: `[[10,20],[99,20,30],1]`). -/
def copyProg : Program := { funcs := [{
  name := "f", params := [(0, .vecInt)], ret := .tuple [.vecInt, .vecInt, .int], body := .block [
    .assign 1 (.var 0),
    .setIndex 1 (i 0) (i 99),
    .append 1 (i 30),
    .assign 2 (.slice (.var 0) (i 0) (some (i 1))),
    .setIndex 2 (i 0) (i 88),
    .ret (some (.vec [.var 0, .var 1, .count (.var 2)]))] }] }

#guard same (run copyProg 100 1000 "f" [iv [10, 20]]) (.ok (.vec [iv [10, 20], iv [99, 20, 30], .int 1]))
-- The kernel runs the interpreter (refutation by computation).
example : same (run copyProg 100 1000 "f" [iv [10, 20]]) (.ok (.vec [iv [10, 20], iv [99, 20, 30], .int 1])) = true := by
  decide +kernel

/-- `function s(vec<int> $v): int { $t = 0; for ($k = 0; $k < C\count($v); $k++) { $t += $v[$k]; } return $t; }` -/
def sumProg : Program := { funcs := [{
  name := "s", params := [(0, .vecInt)], ret := .int, body := .block [
    .assign 1 (i 0),
    .assign 2 (i 0),
    .loop (some (.bin .lt (.var 2) (.count (.var 0))))
      (.assign 2 (.bin .add (.var 2) (i 1)))
      (.assign 1 (.bin .add (.var 1) (.index (.var 0) (.var 2)))),
    .ret (some (.var 1))] }] }

-- PHP_INT_MAX + 1 wraps inside the loop, by kernel evaluation.
example : same (run sumProg 200 2000 "s" [iv [intMax, 1]]) (.ok (.int intMin)) = true := by
  decide +kernel
-- `$v[5] = thr()`: the right-hand side's exception wins over the bounds check.
def orderProg : Program := { funcs := [
  { name := "thr", params := [], ret := .int, body := .throw "RuntimeException" },
  { name := "g", params := [(0, .vecInt)], ret := .vecInt, body := .block [
      .setIndex 0 (i 5) (.call "thr" []), .ret (some (.var 0))] }] }
#guard same (run orderProg 100 1000 "g" [iv [1]]) (.error (.exc "RuntimeException"))
-- Arguments outside the parameter types are refused, never run.
#guard match run sumProg 200 2000 "s" [.int 1] with
  | .error (.stuck _) => true
  | _ => false

/-- `function c(int $n): int { $s = 0; for ($i = 0; $i < $n; $i++) {
for ($j = 0; $j < $n; $j++) { $s++; } } return $s; }`: the work is quadratic
in `$n`, the recursion depth only linear. -/
def nestProg : Program := { funcs := [{
  name := "c", params := [(0, .int)], ret := .int, body := .block [
    .assign 1 (i 0),
    .assign 2 (i 0),
    .loop (some (.bin .lt (.var 2) (.var 0))) (.assign 2 (.bin .add (.var 2) (i 1))) (.block [
      .assign 3 (i 0),
      .loop (some (.bin .lt (.var 3) (.var 0))) (.assign 3 (.bin .add (.var 3) (i 1)))
        (.assign 1 (.bin .add (.var 1) (i 1)))]),
    .ret (some (.var 1))] }] }

def isFuel : Except Abrupt Val → Bool
  | .error .outOfFuel => true
  | _ => false

-- The step budget bounds the whole run's work, not only its depth: with the
-- recursion bound ample, 30 x 30 iterations fit a budget of 100 000 and not
-- one of 10 000 (each iteration takes dozens of steps).
#guard same (run nestProg 100000 100000 "c" [.int 30]) (.ok (.int 900))
#guard isFuel (run nestProg 100000 10000 "c" [.int 30])
-- A tree of calls: `d0` calls `d1` twice, ..., `d9` returns; 2^10 calls.
def treeLevel (k : Nat) : Func :=
  { name := s!"d{k}", params := [(0, .int)], ret := .int,
    body := .ret (some (.bin .add (.call s!"d{k+1}" [.var 0]) (.call s!"d{k+1}" [.var 0]))) }
def treeProg : Program :=
  ⟨(List.range 9).map treeLevel ++
    [{ name := "d9", params := [(0, .int)], ret := .int, body := .ret (some (.var 0)) }]⟩
#guard same (run treeProg 1000 1000000 "d0" [.int 1]) (.ok (.int 512))
#guard isFuel (run treeProg 1000 1000 "d0" [.int 1])

end HackTests.Interp
