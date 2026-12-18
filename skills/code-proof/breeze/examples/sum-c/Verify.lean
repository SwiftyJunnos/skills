/-
Worked example: `sum.c`, where an off-by-one read is refuted by
executing the encoding.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Sound
import LHL.Interp.Entry

namespace Breeze.Examples.Sum

open LHL LHL.Interp

/-! ## Encoding

The array parameter is represented by the global array `a`, and its
length arrives as the global input `len`, which the harness supplies to
the routine as its argument `n`.  Each step `s += a[i]` is modelled by
unbounded addition guarded by an `ASSERT` of the signed `int` range:
since signed overflow is undefined behaviour in C, the encoding faults
precisely where C ceases to be defined (ledger: exact). -/

def sum : Proc where
  params := ["n"]
  locals := ["s", "i"]
  body :=
    "s" ::= 0 ;;
    "i" ::= 0 ;;
    WHILE (V "i" <=? V "n")
      (ASSERT ((0 - 2147483648 : Expr) <=? V "s" + A "a" (V "i") &&?
          V "s" + A "a" (V "i") <=? 2147483647) ;;
        "s" ::= V "s" + A "a" (V "i") ;;
        "i" ::= V "i" + 1) ;;
    RETURN (V "s")

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "sum" [G "len"] ;;
    G "r" ::= V "t"

def prog : Program where
  ints := ["len", "r"]
  arrays := [("a", G "len")]
  procs := [("main", main), ("sum", sum)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

"The sum of the n elements of a", required for every `n ≥ 0` (a
negative `n` cannot be a length) and for every array of `int`s. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "len" ∧
    ∀ x ∈ σ.arr "a", -2147483648 ≤ x ∧ x ≤ 2147483647
  post := fun σ e => e.state.gv "r" = (σ.arr "a").sum

/-! ## Refutation

When called as `sum([1, 2, 3], 3)`, the program reads `a[3]`, so the
run of the reference interpreter faults with `readOutOfBounds`. -/

example : runMain prog 100 (mkEntry prog (vals [("len", 3)]) (arrs [("a", [1, 2, 3])])) [] =
    .done (.error .readOutOfBounds, []) := rfl

theorem sum_not_ok : ¬ Holds spec prog :=
  not_holds_of_runMain_error (n := 100) (hs := []) (hs' := []) (k := .readOutOfBounds)
    (gv := vals [("len", 3)]) (contents := arrs [("a", [1, 2, 3])]) rfl
    (by simp only [spec]; decide) rfl

end Breeze.Examples.Sum
