/-
Worked example: `argmax.rs`, whose loop is proved by an invariant in
`WpD`.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Breeze.Examples.Argmax

open LHL LHL.WP LHL.Interp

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

/-! ## Checks against the tests

The reference interpreter reproduces the source's answers for the
encoding, while `post` accepts the expected output and rejects a
mutated one for the specification. -/

def input (xs : List Int) : State :=
  mkEntry prog (vals [("len", xs.length)]) (arrs [("xs", xs)])

/-- `r` after running `main` from `input xs`, or `none` on a fault. -/
def result (xs : List Int) : Option Int :=
  match runMain prog 100 (input xs) [] with
  | .done (.ok e, _) => some (e.state.gv "r")
  | _ => none

example : result [3, 9, 2] = some 1 := by decide
example : result [7] = some 0 := by decide
example : spec.post (input [3, 9, 2]) (.ok ((input [3, 9, 2]).updGVar "r" 1)) := by
  simp only [spec]; decide
example : ¬ spec.post (input [3, 9, 2]) (.ok ((input [3, 9, 2]).updGVar "r" 0)) := by
  simp only [spec]; decide
example : spec.post (input [7]) (.ok ((input [7]).updGVar "r" 0)) := by simp only [spec]; decide
example : ¬ spec.post (input [7]) (.ok ((input [7]).updGVar "r" 1)) := by simp only [spec]; decide

/-! ## Proof -/

/-- `xs[best]` is a maximum of the array. -/
def IsMax (xs : List Int) (len best : Int) : Prop :=
  0 ≤ best ∧ best < len ∧ ∀ k : Nat, k < xs.length → xs.getD k 0 ≤ xs.getD best.toNat 0

def argmaxSpec : Contract :=
  .returning (fun i => 1 ≤ i.2.headD 0 ∧ (i.1.arrs "xs").length = (i.2.headD 0).toNat)
    fun i v γ' => γ' = i.1 ∧ IsMax (i.1.arrs "xs") (i.2.headD 0) v

def specs : List (PName × Contract) := [("argmax", argmaxSpec)]

/-- Loop invariant: `xs[best]` attains the maximum of `xs[0..i)`; the
globals are those of the call. -/
def inv (γ : GlobalState) (n : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "n" = n ∧
    0 ≤ τ.lv "best" ∧ τ.lv "best" < τ.lv "i" ∧ τ.lv "i" ≤ n ∧
    ∀ k : Nat, k < (τ.lv "i").toNat →
      (γ.arrs "xs").getD k 0 ≤ (γ.arrs "xs").getD (τ.lv "best").toNat 0

theorem body_argmax : ProcWp (specContracts prog.table specs) argmaxSpec prog.table "argmax" := by
  refine ⟨argmax, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [n], _ =>
    obtain ⟨hn, hxs⟩ := hpre
    simp only [List.headD_cons] at hn hxs
    simp only [argmax, argmaxSpec]
    wp_steps
    wp_while inv γ n
    -- on entry the invariant holds, with `best = 0` and `i = 1`
    case init =>
      simp only [inv]; wp_eval
      refine ⟨hn, fun k hk => ?_⟩
      have : k = 0 := by omega
      subst this; exact Int.le_refl _
    -- the guard reads locals only, so it cannot fault
    case guard => intro τ _; wp_eval
    -- the body keeps the invariant; the guard's reads are in bounds
    case body =>
      rintro ⟨γ', l⟩ ⟨hgl, hnv, hb0, hbi, hin, hmax⟩ hg
      obtain rfl : γ' = γ := hgl
      wp_eval at hg hnv hb0 hbi hin hmax
      wp_if h
      · wp_steps
        wp_eval [inv]
        and_intros
        all_goals try omega
        intro k hk
        by_cases hk' : k < (l "i").toNat
        · have := hmax k hk'; omega
        · have : k = (l "i").toNat := by omega
          subst this; exact Int.le_refl _
      · wp_steps
        wp_eval [inv]
        and_intros
        all_goals try omega
        intro k hk
        by_cases hk' : k < (l "i").toNat
        · exact hmax k hk'
        · have : k = (l "i").toNat := by omega
          subst this; omega
      · omega
    -- once the loop stops, `i = n`: the invariant covers the whole array
    case exit =>
      rintro ⟨γ', l⟩ ⟨hgl, hnv, hb0, hbi, hin, hmax⟩ hg
      obtain rfl : γ' = γ := hgl
      wp_eval at hg hnv hb0 hbi hin hmax
      wp_steps
      wp_eval [IsMax]
      refine ⟨hb0, by omega, fun k hk => hmax k (by omega)⟩

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_argmax
  · cases hs

/-! ## The theorem -/

theorem argmax_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hxs := hlen "xs"
  simp [prog, findSize, evalExpr] at hxs
  simp only [spec] at hpre
  simp only [main]
  wp_call
  case pre => wp_eval; exact ⟨hpre, hxs⟩
  case post =>
    intro v γ' ⟨hγ, hmax⟩
    subst hγ
    wp_steps
    simp only [spec]
    wp_eval [IsMax] at hmax ⊢
    exact hmax

end Breeze.Examples.Argmax
