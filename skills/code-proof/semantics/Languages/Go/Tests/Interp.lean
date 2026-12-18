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

public import Go.Semantics.Interp
meta import Go.Semantics.Interp

/-! Unit tests of the Go slice's interpreter, each against what go1.27.2 gives
(`Languages/Go/oracle.toml`; measured with the pinned toolchain). -/

@[expose] public section

namespace GoTests.Interp
open Go

def P0 : Program := { funcs := [] }
def ev (e : Expr) : Except Abrupt Val := (eval P0 100 e).run.run' { steps := 100 }

def i (z : Int) : Expr := .const (.int z)
def lit (zs : List Int) : Expr := .mkSlice (zs.map i)

instance : BEq (Except Abrupt Val) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

-- int wraps: MaxInt64 + 1 == MinInt64; -MinInt64 == MinInt64; MinInt64 - 1 == MaxInt64
#guard ev (.bin .add (i maxInt) (i 1)) == .ok (.int minInt)
#guard ev (.un .neg (i minInt)) == .ok (.int minInt)
#guard ev (.bin .sub (i minInt) (i 1)) == .ok (.int maxInt)
#guard ev (.bin .mul (i minInt) (i (-1))) == .ok (.int minInt)
-- []int{1,2,3}[3] panics (index); [1:0] panics (slice); [0:4] beyond cap 3 panics
#guard ev (.index (lit [1, 2, 3]) (i 3)) == .error (.panic "index")
#guard ev (.index (lit [1, 2, 3]) (i (-1))) == .error (.panic "index")
#guard ev (.slice (lit [1, 2, 3]) (some (i 1)) (some (i 0))) == .error (.panic "slice")
#guard ev (.slice (lit [1, 2, 3]) none (some (i 4))) == .error (.panic "slice")
-- s[0:1][0:3] reslices up to the capacity: [1 2 3]
#guard ev (.slice (.slice (lit [1, 2, 3]) (some (i 0)) (some (i 1))) none (some (i 3)))
  == .ok (.slice [1, 2, 3] [] true)
-- append within capacity writes into the array; beyond it the capacity is unknown
#guard ev (.append (.slice (lit [1, 2, 3]) none (some (i 1))) [i 9]) == .ok (.slice [1, 9] [3] true)
#guard ev (.append (lit [1]) [i 2]) == .ok (.slice [1, 2] [] false)
-- reslicing an appended slice beyond its length depends on the compiler's capacity: stuck
#guard ev (.slice (.append (lit [1]) [i 2]) none (some (i 3))) == .error (.stuck "slice bound beyond the known capacity")
-- min(3, -2, 5) == -2; && and || short-circuit (the right operand would panic)
#guard ev (.min [i 3, i (-2), i 5]) == .ok (.int (-2))
#guard ev (.and (.const (.bool false)) (.bin .eq (.index (lit []) (i 0)) (i 0))) == .ok (.bool false)
#guard ev (.or (.const (.bool true)) (.bin .eq (.index (lit []) (i 0)) (i 0))) == .ok (.bool true)

/-- `func sum(s []int) (t int, n int) { for i := 0; i < len(s); i++ { t += s[i]; n++ }; return }`,
slots: s 0, t 1, n 2, i 3. -/
def sumProg : Program := { funcs := [{
  name := "sum", params := [0], body := .block [
    .assign [some 1, some 2] [i 0, i 0],
    .assign [some 3] [i 0],
    .loop (some (.bin .lt (.var 3) (.len (.var 0))))
      (.assign [some 3] [.bin .add (.var 3) (i 1)])
      (.block [
        .assign [some 1] [.bin .add (.var 1) (.index (.var 0) (.var 3))],
        .assign [some 2] [.bin .add (.var 2) (i 1)]]),
    .ret [.var 1, .var 2]] }] }

def isOk (r : Except Abrupt (List Val)) (vs : List Val) : Bool :=
  match r with
  | .ok ws => ws == vs
  | .error _ => false

def isFuel (r : Except Abrupt (List Val)) : Bool :=
  match r with
  | .error .outOfFuel => true
  | _ => false

#guard isOk (run sumProg 200 "sum" [ints [4, 5, 6]]) [.int 15, .int 3]
-- The kernel runs the interpreter (refutation by computation).
example : isOk (run sumProg 200 "sum" [ints [4, 5, 6]]) [.int 15, .int 3] = true := by
  decide +kernel
-- MaxInt64 + 1 wraps inside the loop, by kernel evaluation too.
example : isOk (run sumProg 200 "sum" [ints [maxInt, 1]]) [.int minInt, .int 2] = true := by
  decide +kernel

/-- `func nest(n int) (c int) { for i := 0; i < n; i++ { for j := 0; j < n; j++ { c++ } }; return }`,
slots: n 0, c 1, i 2, j 3. -/
def nestProg : Program := { funcs := [{
  name := "nest", params := [0], body := .block [
    .assign [some 1] [i 0],
    .assign [some 2] [i 0],
    .loop (some (.bin .lt (.var 2) (.var 0))) (.assign [some 2] [.bin .add (.var 2) (i 1)])
      (.block [
        .assign [some 3] [i 0],
        .loop (some (.bin .lt (.var 3) (.var 0))) (.assign [some 3] [.bin .add (.var 3) (i 1)])
          (.assign [some 1] [.bin .add (.var 1) (i 1)])]),
    .ret [.var 1]] }] }

-- Fuel is a budget for the whole run, not per nesting level: 40 x 40 iterations
-- need about 20000 steps; 2000 steps would suffice for a fuel that only bounded
-- the depth (each loop level recurses at most about 4n deep).
#guard isOk (run nestProg 30000 "nest" [.int 40]) [.int 1600]
#guard isFuel (run nestProg 2000 "nest" [.int 40])
#guard isFuel (run nestProg 15000 "nest" [.int 40])
-- Slice operations cost a step per `chunk` elements: len of a 2^16-element
-- slice costs 1024 steps more than len of an empty one.
def lenProg (n : Nat) : Program := { funcs := [{
  name := "l", params := [], body := .ret [.len (.const (.slice (List.replicate n 0) [] true))] }] }
#guard isOk (run (lenProg 0) 10 "l" []) [.int 0]
#guard isFuel (run (lenProg 65536) 10 "l" [])
#guard isOk (run (lenProg 65536) 1100 "l" []) [.int 65536]

end GoTests.Interp
