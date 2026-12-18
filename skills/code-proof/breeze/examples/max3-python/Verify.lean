/-
Worked example: `max3.py`, containing two functions plus a harness,
proved with `WpD`.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Breeze.Examples.Max3

open LHL LHL.WP LHL.Interp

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

/-! ## Checks against the tests

For the encoding, the reference interpreter reproduces the source's
answers.  For the specification, `post` accepts the expected output and
rejects a mutated version of it. -/

def input (x y z : Int) : State :=
  mkEntry prog (vals [("x", x), ("y", y), ("z", z)]) (arrs [])

/-- `r` after running `main` from `input x y z`, or `none` on a fault. -/
def result (x y z : Int) : Option Int :=
  match runMain prog 100 (input x y z) [] with
  | .done (.ok e, _) => some (e.state.gv "r")
  | _ => none

example : result 1 5 3 = some 5 := by decide
example : result (-2) (-7) (-2) = some (-2) := by decide
example : spec.post (input 1 5 3) (.ok ((input 1 5 3).updGVar "r" 5)) := by
  simp only [spec]; decide
example : ¬ spec.post (input 1 5 3) (.ok ((input 1 5 3).updGVar "r" 3)) := by
  simp only [spec]; decide
example : spec.post (input (-2) (-7) (-2)) (.ok ((input (-2) (-7) (-2)).updGVar "r" (-2))) := by
  simp only [spec]; decide
example : ¬ spec.post (input (-2) (-7) (-2)) (.ok ((input (-2) (-7) (-2)).updGVar "r" (-7))) := by
  simp only [spec]; decide

/-! ## Proof: contracts first, then a lemma for each body -/

/-- `max2` returns the larger argument and leaves the globals unchanged. -/
def max2Spec : Contract :=
  .returning (fun _ => True) fun i v γ' =>
    γ' = i.1 ∧ v = max (i.2.headD 0) (i.2.tail.headD 0)

/-- `max3` returns the largest argument and leaves the globals unchanged. -/
def max3Spec : Contract :=
  .returning (fun _ => True) fun i v γ' =>
    γ' = i.1 ∧ v = max (max (i.2.headD 0) (i.2.tail.headD 0)) (i.2.tail.tail.headD 0)

def specs : List (PName × Contract) := [("max2", max2Spec), ("max3", max3Spec)]

theorem body_max2 : ProcWp (specContracts prog.table specs) max2Spec prog.table "max2" := by
  refine ⟨max2, rfl, fun ⟨γ, vs⟩ hlen _ => ?_⟩
  match vs, hlen with
  | [a, b], _ =>
    simp only [max2, max2Spec]
    wp_if h
    · wp_steps; wp_arith
    · wp_steps; wp_arith

theorem body_max3 : ProcWp (specContracts prog.table specs) max3Spec prog.table "max3" := by
  refine ⟨max3, rfl, fun ⟨γ, vs⟩ hlen _ => ?_⟩
  match vs, hlen with
  | [a, b, c], _ =>
    simp only [max3, max3Spec]
    wp_call
    case post =>
      intro v γ' ⟨hγ, hv⟩
      wp_call
      case post =>
        intro w γ'' ⟨hγ', hw⟩
        wp_steps
        wp_eval at *
        subst_vars
        simp

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_max2
  split at hs
  · cases hs; subst_vars; exact body_max3
  · cases hs

/-! ## The final theorem -/

theorem max3_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  simp only [main]
  wp_call
  case post =>
    intro v γ' ⟨hγ, hv⟩
    wp_steps
    wp_eval at *
    subst_vars
    simp only [spec]
    wp_arith

end Breeze.Examples.Max3
