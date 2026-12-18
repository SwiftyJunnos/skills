/-
The native-run check's encoding side for `argmax.rs`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter (`Program.exec`). Not the
checked file: `#eval` is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Breeze.Examples.Argmax

open LHL LHL.Interp

/-! ## Encoding

The slice is represented by the global array `xs`, whose length is the
global input `len`, forwarded as `n`.  The loop `for i in 1..n` becomes
a `WHILE`; Rust's panic on an out-of-bounds access corresponds to a
fault in the while language.  Elements are only compared, and both
`best` and `i` remain inside `[0, n]`, so `i32` and `usize` are exact
in this setting.  `argmax` returns `best` (`RETURN e`); the harness
stores it in the global `r`. -/

def argmax : Proc where
  params := ["n"]
  locals := ["best", "i"]
  body :=
    "best" ::= 0 ;;
    "i" ::= 1 ;;
    WHILE (V "i" <? V "n")
      (WHEN (A "xs" (V "i") >? A "xs" (V "best")) ("best" ::= V "i") ;;
        "i" ::= V "i" + 1) ;;
    RETURN (V "best")

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "argmax" [G "len"] ;;
    G "r" ::= V "t"

def prog : Program where
  ints := ["len", "r"]
  arrays := [("xs", G "len")]
  procs := [("main", main), ("argmax", argmax)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

"Index of the largest element of `xs`, which must not be empty": for
`len ≥ 1`, `r` must be a valid index and no element may exceed
`xs[r]`.  Since the doc comment is silent about which index is chosen
when ties occur, the specification is silent too. -/

def spec : Spec where
  pre := fun σ => 1 ≤ σ.gv "len"
  post := fun σ e =>
    0 ≤ e.state.gv "r" ∧ e.state.gv "r" < σ.gv "len" ∧
      ∀ k : Nat, k < (σ.arr "xs").length →
        (σ.arr "xs").getD k 0 ≤ (σ.arr "xs").getD (e.state.gv "r").toNat 0

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

/-- One case: the elements of `xs`; `len` is their number. -/
def runCase (xs : List Int) : String :=
  let gvals : List (GVar × Int) := [("len", xs.length)]
  let contents : List (GAVar × Array Int) := [("xs", xs.toArray)]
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

end Breeze.Examples.Argmax
