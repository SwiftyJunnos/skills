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

/-
Executable counterparts to the encodings tabulated in `translation.md`.
Each program below is exercised on inputs that separate the target
language's behaviour from the other languages', so a mistaken encoding
is caught here rather than trusted from the table.  The runs use LHL's
kernel-reducible reference interpreter `LHL.Interp.run`, closed by
`decide`, as a refutation in `Verify.lean` does.
Checked with `bin/check_examples.py` from the repository root.
-/
import LHL.Notation
import LHL.Interp.Sound
import LHL.Interp.Entry

namespace Breeze.Idioms

open LHL LHL.Interp

/-- Execute `c` (no procedures) starting from locals bound by `binds`
(others `0`), every `havoc` taking `0`.  The result is `some (some v)`
when the run finishes normally (falling off the end or by `RETURN`) with
the local `out` holding `v`, `some none` when it faults, and `none` when
the run is blocked or the fuel runs out. -/
def run1 (c : Cmd) (binds : List (String × Int)) (out : String)
    : Option (Option Int) :=
  let st : State :=
    { glob := { vars := fun _ => 0, arrs := fun _ => [] },
      loc := fun x => (binds.lookup x.name).getD 0 }
  match run 50 (tableOf []) c st [] with
  | .done (.ok e, _) => some (some (e.state.lv out))
  | .done (.error _, _) => some none
  | _ => none

/-- As `run1`, the value `c` returns (`RETURN e`): `some (some v)`, or
`some none` on a fault or when `c` returns no value. -/
def ret1 (c : Cmd) (binds : List (String × Int)) : Option (Option Int) :=
  let st : State :=
    { glob := { vars := fun _ => 0, arrs := fun _ => [] },
      loc := fun x => (binds.lookup x.name).getD 0 }
  match run 50 (tableOf []) c st [] with
  | .done (.ok e, _) => some e.retVal
  | .done (.error _, _) => some none
  | _ => none

/-! ## Floor division and remainder as in Python: `q = a // b`, `r = a % b`

The underlying division in this language is Euclidean, so it already
coincides with floor division whenever the divisor is positive.  A
negative divisor is handled by negating numerator and divisor together.
A zero divisor reaches the second branch and faults there, mirroring
Python's `ZeroDivisionError`. -/

def pyFloorDiv : Cmd :=
  IF (V "b" >? 0)
    ("q" ::= V "a" / V "b")
    ("q" ::= (0 - V "a") / (0 - V "b")) ;;
  "r" ::= V "a" - V "b" * V "q"

example : run1 pyFloorDiv [("a", 7), ("b", 2)] "q" = some (some 3) := by decide
example : run1 pyFloorDiv [("a", -7), ("b", 2)] "q" = some (some (-4)) := by decide
example : run1 pyFloorDiv [("a", 7), ("b", -2)] "q" = some (some (-4)) := by decide
example : run1 pyFloorDiv [("a", -7), ("b", -2)] "q" = some (some 3) := by decide
example : run1 pyFloorDiv [("a", -7), ("b", 2)] "r" = some (some 1) := by decide
example : run1 pyFloorDiv [("a", 7), ("b", -2)] "r" = some (some (-1)) := by decide
example : run1 pyFloorDiv [("a", 7), ("b", 0)] "q" = some none := by decide

/-! ## Truncating division and remainder as in C and Rust: `q = a / b`, `r = a % b`

Take absolute values, divide those (Euclidean division is exact on
non-negative operands), and flip the sign of the quotient when the
operands' signs differ.  The remainder then follows from
`r = a - b * q`. -/

def truncDiv : Cmd :=
  IF (V "a" >=? 0) ("ua" ::= V "a") ("ua" ::= 0 - V "a") ;;
  IF (V "b" >=? 0) ("ub" ::= V "b") ("ub" ::= 0 - V "b") ;;
  "q" ::= V "ua" / V "ub" ;;
  IF (V "a" <? 0)
    (WHEN (V "b" >? 0) ("q" ::= 0 - V "q"))
    (WHEN (V "b" <? 0) ("q" ::= 0 - V "q")) ;;
  "r" ::= V "a" - V "b" * V "q"

example : run1 truncDiv [("a", 7), ("b", 2)] "q" = some (some 3) := by decide
example : run1 truncDiv [("a", -7), ("b", 2)] "q" = some (some (-3)) := by decide
example : run1 truncDiv [("a", 7), ("b", -2)] "q" = some (some (-3)) := by decide
example : run1 truncDiv [("a", -7), ("b", -2)] "q" = some (some 3) := by decide
example : run1 truncDiv [("a", -7), ("b", 2)] "r" = some (some (-1)) := by decide
example : run1 truncDiv [("a", 7), ("b", -2)] "r" = some (some 1) := by decide
example : run1 truncDiv [("a", 7), ("b", 0)] "q" = some none := by decide

/-! ## 32-bit `a / b` and `a % b` in C (`int`) and Rust (`i32`): the `MIN / -1` fault

Both `INT_MIN / -1` and `INT_MIN % -1` are undefined behaviour in C,
and Rust panics on `i32::MIN / -1` and `i32::MIN % -1` in all build
modes, overflow checks notwithstanding.  Plain truncating division
would instead produce `q = 2^31` with `r = 0`, and checking the
remainder's range afterwards cannot help, since `0` is in range.
So the overflow case is rejected before any division happens.
Fall back to plain `truncDiv` only when the precondition already
rules out `a = MIN` or `b = -1`. -/

def truncDivI32 : Cmd :=
  ASSERT (!? (V "a" ==? (0 - 2147483648 : Expr) &&? V "b" ==? (0 - 1 : Expr))) ;;
  truncDiv

example : run1 truncDivI32 [("a", -2147483648), ("b", -1)] "q" = some none := by decide
example : run1 truncDivI32 [("a", -2147483648), ("b", -1)] "r" = some none := by decide
example : run1 truncDiv [("a", -2147483648), ("b", -1)] "r" = some (some 0) := by decide
example : run1 truncDivI32 [("a", -2147483648), ("b", 1)] "q" = some (some (-2147483648)) := by decide
example : run1 truncDivI32 [("a", -7), ("b", -1)] "q" = some (some 7) := by decide
example : run1 truncDivI32 [("a", 7), ("b", 0)] "q" = some none := by decide

/-! ## Signed 32-bit addition in C (`int`) and Rust (`i32`), debug semantics

Signed overflow is undefined behaviour in C and a panic in Rust debug
builds, so the sum's range is established before it is stored. -/

def i32Add : Cmd :=
  ASSERT ((0 - 2147483648 : Expr) <=? V "x" + V "y" &&?
    V "x" + V "y" <=? 2147483647) ;;
  "z" ::= V "x" + V "y"

example : run1 i32Add [("x", 2147483646), ("y", 1)] "z" = some (some 2147483647) := by decide
example : run1 i32Add [("x", 2147483647), ("y", 1)] "z" = some none := by decide
example : run1 i32Add [("x", -2147483648), ("y", -1)] "z" = some none := by decide

/-! ## Wrapping 32-bit unsigned arithmetic in C (`unsigned`) and Rust (`u32`)

All values are held in `[0, 2^32)`; callers must place their inputs
there, expressed through the precondition `pre`. -/

def u32Ops : Cmd :=
  "s" ::= BV.add 32 (V "x") (V "y") ;;
  "d" ::= BV.sub 32 (V "x") (V "y") ;;
  "h" ::= BV.lshr 32 (V "x") 1

example : run1 u32Ops [("x", 4294967295), ("y", 1)] "s" = some (some 0) := by decide
example : run1 u32Ops [("x", 0), ("y", 1)] "d" = some (some 4294967295) := by decide
example : run1 u32Ops [("x", 4294967295), ("y", 1)] "h" = some (some 2147483647) := by decide

/-! ## Rust `usize` decrement: subtracting from zero panics -/

def usizeDec : Cmd :=
  ASSERT (V "i" >=? 1) ;;
  "j" ::= V "i" - 1

example : run1 usizeDec [("i", 0)] "j" = some none := by decide
example : run1 usizeDec [("i", 3)] "j" = some (some 2) := by decide

/-! ## Python `try`/`except` with the handler in the caller, modelled by a flag

For `try: v = d[k] except KeyError: v = 0`, where the dictionary is
treated as opaque, the lookup leaves both the found-flag and the value
unconstrained; this over-approximation is what `havoc` expresses. -/

def tryLookup : Cmd :=
  HAVOC "found" ;;
  IF (V "found" !=? 0) (HAVOC "v") ("v" ::= 0)

/-! ## An assertion followed by an early return

A return leaves the procedure with its value (`RETURN e`); nothing after
it runs. -/

def earlyReturn : Cmd :=
  ASSERT (V "n" >=? 0) ;;
  WHEN (V "n" ==? 0) (RETURN 1) ;;
  RETURN (V "n" * 2)

example : ret1 earlyReturn [("n", 0)] = some (some 1) := by decide
example : ret1 earlyReturn [("n", 3)] = some (some 6) := by decide
example : ret1 earlyReturn [("n", -1)] = some none := by decide

/-! ## A call whose result is used: `r = f(a) + f(b)`, `f` evaluated first on `a`

Calls are statements: each result goes into a local of the caller
(`"t" ::= CALL "f" [e]`), in the source's evaluation order.  Globals
(`G "r"`) are a separate store from locals; the harness `main` stores the
output in a global the specification reads (`e.state.gv "r"`). -/

def sq : Proc := proc ["x"] [] (RETURN (V "x" * V "x"))

def callMain : Proc :=
  proc [] ["t1", "t2"]
    ("t1" ::= CALL "sq" [G "a"] ;;
     "t2" ::= CALL "sq" [G "b"] ;;
     G "r" ::= V "t1" + V "t2")

def callProg : Program where
  ints := ["a", "b", "r"]
  arrays := []
  procs := [("main", callMain), ("sq", sq)]
  main := "main"

/-- `r` after running `main` of `callProg` from the entry state with
globals `a`, `b` (`LHL.Interp.mkEntry`, as a refutation uses). -/
def callR (a b : Int) : Option Int :=
  match runMain callProg 50 (mkEntry callProg (vals [("a", a), ("b", b)]) (arrs [])) [] with
  | .done (.ok e, _) => some (e.state.gv "r")
  | _ => none

example : callR 3 4 = some 25 := by decide
example : callR (-2) 0 = some 4 := by decide

end Breeze.Idioms
