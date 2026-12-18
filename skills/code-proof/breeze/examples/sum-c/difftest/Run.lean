/-
The native-run check's encoding side for `sum.c`: `prog` and `spec` repeated
from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter (`Program.exec`). Not the
checked file: `#eval` is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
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

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

/-- One case: the elements of `a`, and `len` is their number. -/
def runCase (xs : List Int) : String :=
  let gvals : List (GVar × Int) := [("len", xs.length)]
  let contents : List (GAVar × Array Int) := [("a", xs.toArray)]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 1000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      s!"{fmt xs} => {e.state.gv "r"} | spec: {sp}"
  | .done (.error _, _) => s!"{fmt xs} => FAULT | spec: no final state"
  | _ => s!"{fmt xs} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Breeze.Examples.Sum
