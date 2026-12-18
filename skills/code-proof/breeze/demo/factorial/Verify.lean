/-
`prog.c` contains a recursive `factorial` computed with C's signed
`int` arithmetic.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace BreezeRuns.Factorial

open LHL LHL.WP LHL.Interp

/-! ## Encoding

The recursive routine is modelled as a procedure that returns its
answer (`RETURN e`).  In `n * factorial(n - 1)` the recursive call is
lifted out into the local `t` (`"t" ::= CALL …`).  Each operation whose
result could leave the signed `int` range — namely `n - 1` and `n * t` —
is guarded by an `ASSERT` stating that range, since C leaves signed
overflow undefined and the encoding therefore faults in that case
(ledger: exact).  The source provides no entry point of its own, so
`main` acts as the harness computing the global `r = factorial(x)`
from the global input `x`. -/

def factorial : Proc where
  params := ["n"]
  locals := ["t"]
  body :=
    IF (V "n" ==? 0)
      (RETURN 1)
      (ASSERT ((0 - 2147483648 : Expr) <=? V "n" - 1 &&?
        V "n" - 1 <=? 2147483647) ;;
        "t" ::= CALL "factorial" [V "n" - 1] ;;
        ASSERT ((0 - 2147483648 : Expr) <=? V "n" * V "t" &&?
          V "n" * V "t" <=? 2147483647) ;;
        RETURN (V "n" * V "t"))

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "factorial" [G "x"] ;;
    G "r" ::= V "t"

def prog : Program where
  ints := ["x", "r"]
  arrays := []
  procs := [("main", main), ("factorial", factorial)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

The stated contract is "Return n! = 1 * 2 * ... * n, with 0! = 1.
Requires 0 <= n <= 12": for every `x` between `0` and `12` inclusive —
the entire interval the comment permits, as SPEC.txt requests —
the result `r` must equal `x!`.  Here `fact` is the direct recursive
definition, with `0! = 1` and `(k + 1)! = (k + 1) * k!`. -/

def fact : Nat → Int
  | 0 => 1
  | k + 1 => (k + 1 : Int) * fact k

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "x" ∧ σ.gv "x" ≤ 12
  post := fun σ e => e.state.gv "r" = fact (σ.gv "x").toNat

/-! ## Checks against the tests

On the encoding, the reference interpreter yields the expected result
for each test input (and faults at `13`, where C would overflow).  On
the specification, `post` accepts every expected output and rejects a
mutated version of it. -/

def input (x : Int) : State := mkEntry prog (vals [("x", x)]) (arrs [])

/-- `r` after running `main` from `input x`: `some (some r)`, `some none`
on a fault, `none` when the fuel runs out. -/
def result (x : Int) : Option (Option Int) :=
  match runMain prog 400 (input x) [] with
  | .done (.ok e, _) => some (some (e.state.gv "r"))
  | .done (.error _, _) => some none
  | _ => none

example : result 0 = some (some 1) := by decide
example : result 5 = some (some 120) := by decide
example : result 12 = some (some 479001600) := by decide
example : result 13 = some none := by decide

example : spec.post (input 0) (.ok ((input 0).updGVar "r" 1)) := by simp only [spec]; decide
example : spec.post (input 5) (.ok ((input 5).updGVar "r" 120)) := by simp only [spec]; decide
example : spec.post (input 12) (.ok ((input 12).updGVar "r" 479001600)) := by
  simp only [spec]; decide
example : ¬ spec.post (input 0) (.ok ((input 0).updGVar "r" 0)) := by simp only [spec]; decide
example : ¬ spec.post (input 5) (.ok ((input 5).updGVar "r" 24)) := by simp only [spec]; decide
example : ¬ spec.post (input 12) (.ok ((input 12).updGVar "r" 39916800)) := by
  simp only [spec]; decide

/-! ## Proof: a single recursive contract, applied at the recursive call -/

/-- `factorial(a)` returns `a!` for `0 ≤ a ≤ 12` and leaves the globals
unchanged. -/
def factSpec : Contract :=
  .returning (fun i => 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ 12)
    fun i v γ' => γ' = i.1 ∧ v = fact (i.2.headD 0).toNat

def specs : List (PName × Contract) := [("factorial", factSpec)]

theorem fact_succ (a : Int) (h : 1 ≤ a) : fact a.toNat = a * fact (a - 1).toNat := by
  have : a.toNat = (a - 1).toNat + 1 := by omega
  rw [this, fact]
  congr 1
  omega

/-- The intermediate product stays within `int`, verified by checking
each of the twelve admissible values. -/
theorem fact_bound (a : Int) (h1 : 1 ≤ a) (h2 : a ≤ 12) :
    -2147483648 ≤ a * fact (a - 1).toNat ∧ a * fact (a - 1).toNat ≤ 2147483647 := by
  have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨
      a = 10 ∨ a = 11 ∨ a = 12 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem body_factorial :
    ProcWp (specContracts prog.table specs) factSpec prog.table "factorial" := by
  refine ⟨factorial, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [a], _ =>
    obtain ⟨h0, h12⟩ := hpre
    simp only [List.headD_cons] at h0 h12
    simp only [factorial, factSpec]
    wp_if h
    · wp_steps
      wp_eval at h ⊢
      subst h; rfl
    · wp_steps [h0, h12, h]
      wp_call
      case pre => wp_eval; omega
      case post =>
        intro v γ' ⟨hγ, hv⟩
        subst hγ hv
        have hb := fact_bound a (by omega) h12
        wp_steps [hb.1, hb.2]
        wp_eval
        exact (fact_succ a (by omega)).symm

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_factorial
  · cases hs

/-! ## The final theorem -/

theorem factorial_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ _ hpre => ?_⟩
  simp only [spec] at hpre
  simp only [main]
  wp_call
  case pre => wp_eval; exact hpre
  case post =>
    intro v γ' ⟨hγ, hv⟩
    subst hγ hv
    wp_steps
    simp only [spec]
    wp_eval

end BreezeRuns.Factorial
