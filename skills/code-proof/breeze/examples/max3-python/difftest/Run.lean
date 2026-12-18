/-
The native-run check's encoding side: `prog` and `spec` repeated from
`../Verify.lean`, run over `cases.txt` (the file named by `DIFFTEST_CASES`)
with the compiled interpreter (`Program.exec`).
Not the checked file: `#eval` is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Breeze.Examples.Max3

open LHL LHL.Interp

/-! ## Encoding

Each of `max2` and `max3` becomes a procedure returning its result
(`RETURN e`), and the inner call in `max2(max2(a, b), c)` is lifted into
the local `t` (`"t" ::= CALL …`).  Since the source lacks an entry
point, `main` serves as the harness: it invokes `max3(x, y, z)` on the
global inputs and stores the outcome in the global `r`. -/

def max2 : Proc where
  params := ["a", "b"]
  locals := []
  body :=
    IF (V "a" >=? V "b")
      (RETURN (V "a"))
      (RETURN (V "b"))

def max3 : Proc where
  params := ["a", "b", "c"]
  locals := ["t"]
  body :=
    "t" ::= CALL "max2" [V "a", V "b"] ;;
    "t" ::= CALL "max2" [V "t", V "c"] ;;
    RETURN (V "t")

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "max3" [G "x", G "y", G "z"] ;;
    G "r" ::= V "t"

def prog : Program where
  ints := ["x", "y", "z", "r"]
  arrays := []
  procs := [("main", main), ("max3", max3), ("max2", max2)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

"Return the largest of a, b and c": `r` must be no smaller than any
input, and must coincide with one of them. -/

def spec : Spec where
  pre := fun _ => True
  post := fun σ e =>
    σ.gv "x" ≤ e.state.gv "r" ∧ σ.gv "y" ≤ e.state.gv "r" ∧ σ.gv "z" ≤ e.state.gv "r" ∧
      (e.state.gv "r" = σ.gv "x" ∨ e.state.gv "r" = σ.gv "y" ∨ e.state.gv "r" = σ.gv "z")

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

/-- One case: `x y z`. -/
def runCase (xs : List Int) : String :=
  let gvals : List (GVar × Int) := List.zip [GVar.mk "x", GVar.mk "y", GVar.mk "z"] xs
  let contents : List (GAVar × Array Int) := []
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

end Breeze.Examples.Max3
