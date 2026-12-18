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
  Helpers for proving programs with the weakest-precondition method
  (untrusted; nothing is trusted beyond `LHL.Core`).  This module is the
  scope of a task: a task imports it, and its import
  closure is `LHL.Core`, `LHL.Notation`, `LHL.Interp.Sound` (the
  interpreter), the shared library `LHL.Lib.Data` and `LHL.Lib.Eval`
  (namespace `LHL.Lib`: data and evaluation lemmas, tagged into this
  method's simp set below), `LHL.Logic.Tables` and `LHL.WP.WP`
  (`LHL/Tests/WPScope.lean`).  Every helper is proved from the rules of
  `WpD` (or from the definitions of the language); nothing here goes
  through the semantics, and `LHL/WP/WPSoundAndComplete.lean` is not
  imported.

  | Section | Content |
  |---|---|
  | States | `σ.lv`/`σ.gv`/`σ.arr` unfold to `σ.loc`/`σ.glob.vars`/`σ.glob.arrs` (`lv_def`, …); projections of `updLocal`/`updGVar`/`updArr` (`upd` algebra: `Lib.upd_same`, `Lib.upd_other`, …); records folded back into update chains (`fold_*`) |
  | Evaluation | `evalBExpr_or_true`; what evaluation leaves in a rule premise (`ite_error_right_eq_ok`, …); the equations themselves are `LHL.Lib`'s (array reads `l[i.toNat]?.getD 0`) |
  | Consequence, symbolic execution | `WpD.conseq`, `seq_wp`, the `*_seq` steps, `ite_true_seq`/`ite_false_seq`, `ite_cases`/`ite_seq_cases`, `seq_assoc` |
  | Structured rules | `WpD.ite`, `WpD.assume`, `WpD.whileInv`, `WpD.whileDo'` |
  | The iff calculus | `WpD.skip_iff`, …, `WpD.lcall_iff` (one per command but `whileDo`, simp set `wp_calc`); `WpD.while_seq` |
  | Fall-through derivations | `okOnly`, `WpD.ok_conseq`, `WpD.seq_ok`, `WpD.okOnly_mono`: a loop proved in its own lemma |
  | Conjunction, frame | `WpD.conj`, `WpD.frame`, `frame_local`/`frame_gvar`/`frame_arr` |
  | Loops with their frame, unrolling | `Agree`, `WpD.whileInv_framed`, `WpD.while_seq_framed`; `WpD.while_unfold_iff`, `WpD.while_unfold` |
  | Contracts | equations for `Contract.returning/void`; `specContracts_valid`; `programProvable_of_specs`, `programProvable_of_noSpecs`; call rules, `WpD.call_framed`/`lcall_framed` for `Contract.framed`, `*_returning_framed`/`call_void_framed` |
  | Tactics | the simp set `wp_simp_set` and `wp_simp` (= `wp_eval`, also `[h, …]` and `at h`), `wp_eval_omega`, `wp_arith`, `wp_value`, `wp_guard`, `wp_step`, `wp_steps`, `wp_norm_state`, `wp_if`, `wp_vc`, `wp_while`, `wp_while_framed`, `wp_call` |

  ## How to prove `ProgramProvable spec program`, in order

  1. **Open the goal.**  Call-free code:
     `refine programProvable_of_noSpecs ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩`.
     With calls, list the contracts as `Contract`s
     (`Contract.returning` / `Contract.void`) in `specs` and use
     `programProvable_of_specs hbodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩`;
     `hbodies` gives a `ProcWp` per listed name,
     `⟨proc, rfl, fun i hlen hpre => ?_⟩`, a derivation of the body
     (other contracts, itself included, are available at calls: mutual
     recursion).  The goal is `main`'s body from each entry state.
  2. **Execute symbolically.** Loop-free code in one go: `wp_vc` leaves
     one verification condition (loops stay atoms, see 5).
     `;;` associates to the right: step over
     the first command with `wp_step` / `wp_steps`, or by hand with
     `WpD.lassign_seq`, `gassign_seq`, `store_seq`, `havocL_seq`,
     `havocG_seq`, `assert_seq`, `assume_seq`, `skip_seq`, giving each
     evaluation (`rfl` when it computes, `by wp_eval` otherwise).
     A command last in its sequence takes its constructor (`.lassign`,
     `.store`, `.retv`, `.ret`, `.skip`, …).
  3. **Evaluate** with `wp_eval`, `wp_eval [h, …]`, `wp_eval at h`: specs
     and goals end in one form (`σ.loc x`, `σ.glob.vars g`,
     `σ.glob.arrs a`, states as chains of updates), with updates on
     distinct names resolved; `wp_arith` finishes (`wp_eval` everywhere,
     `omega`, `grind`).
  4. **Branch** with `wp_if h`: one goal per value of the guard, with `h`
     the guard as a proposition, and a goal that the guard evaluates when
     it is not closed by computation.  Or by hand: `WpD.ite_cases`,
     `WpD.ite`, `.ite_true` / `.ite_false`.
  5. **Loops**: `wp_while I` (alone or heading a sequence; goals
     `init`, `guard`, `body`, `exit`), or `wp_while_framed I`, whose
     goals also receive `Agree c σ τ`: what the body never writes is as
     at loop entry (`hA.loc "x" rfl`), so `I` need not repeat it.  By
     hand: `WpD.whileInv I h0 step`, `WpD.whileDo'`, `WpD.while_seq`,
     `WpD.whileInv_framed`; `WpD.frame_local` / `frame_gvar` /
     `frame_arr` for one slot; `WpD.while_unfold` peels an iteration.
     A loop in its own lemma: `WpD F Γ loop (okOnly P) σ`, used with
     `WpD.seq_ok` (or `WpD.ok_conseq`).
  6. **Calls** through the table: `wp_call` (goals `pre`, `post`), or
     `WpD.lcall_returning`,
     `call_returning`, `call_void` (or `call_spec`, `lcall_spec` for any
     `Contract`), with `hs := rfl`, the argument values, `F p = some proc`
     by `rfl`, the arity by `rfl`, the precondition, and the continuation
     for every value and final globals the contract admits.
  7. **Glue**: `WpD.conseq` to weaken a postcondition, `WpD.conj` to
     combine two derivations, `seq_assoc` / `seq_assoc'` to regroup,
     `WpD.seq` with an explicit `M` where you want a cut point.
-/

import Lean.Elab.Tactic.Simproc
import LHL.Notation
import LHL.Interp.Sound
import LHL.WP.WP

namespace LHL.WP

open LHL.Lib

/-! ## States

Specifications read states through the notation's accessors
(`σ.lv "x"`, `σ.gv "n"`, `σ.arr "a"`), the rules through the core's
fields (`σ.loc`, `σ.glob.vars`, `σ.glob.arrs`).  The method's simp set
(`wp_simp`, section Tactics) unfolds the accessors (`lv_def`, …), so both
end in the core's form and `omega` sees one atom per variable.  `upd`
algebra (`upd_apply`, `upd_same`, `upd_other`, …) is the shared
`LHL.Lib` one.  No lemma of this file is a global `simp` lemma. -/

theorem lv_def (σ : State) (x : Var) : σ.lv x = σ.loc x := rfl
theorem gv_def (σ : State) (gx : GVar) : σ.gv gx = σ.glob.vars gx := rfl
theorem arr_def (σ : State) (ga : GAVar) : σ.arr ga = σ.glob.arrs ga := rfl
theorem glob_gv_def (γ : GlobalState) (gx : GVar) : γ.gv gx = γ.vars gx := rfl
theorem glob_arr_def (γ : GlobalState) (ga : GAVar) : γ.arr ga = γ.arrs ga := rfl

theorem updLocal_def (σ : State) (x : Var) (v : Int) :
    σ.updLocal x v = ⟨σ.glob, upd σ.loc x v⟩ := rfl

theorem updGVar_def (σ : State) (gx : GVar) (v : Int) :
    σ.updGVar gx v = ⟨⟨upd σ.glob.vars gx v, σ.glob.arrs⟩, σ.loc⟩ := rfl

theorem updArr_def (σ : State) (ga : GAVar) (arr : List Int) :
    σ.updArr ga arr = ⟨⟨σ.glob.vars, upd σ.glob.arrs ga arr⟩, σ.loc⟩ := rfl

theorem calleeEntry_def (γ : GlobalState) (proc : Proc) (vs : List Int) :
    calleeEntry γ proc vs = ⟨γ, assignParams proc.params vs⟩ := rfl

theorem state_ok (σ : State) : (Exit.ok σ).state = σ := rfl
theorem state_ret (mv : Option Int) (σ : State) : (Exit.ret mv σ).state = σ := rfl
theorem retVal_ok (σ : State) : (Exit.ok σ).retVal = none := rfl
theorem retVal_ret (mv : Option Int) (σ : State) : (Exit.ret mv σ).retVal = mv := rfl

theorem updLocal_loc (σ : State) (x : Var) (v : Int) :
    (σ.updLocal x v).loc = upd σ.loc x v := rfl

theorem updLocal_glob (σ : State) (x : Var) (v : Int) :
    (σ.updLocal x v).glob = σ.glob := rfl

theorem updGVar_loc (σ : State) (gx : GVar) (v : Int) :
    (σ.updGVar gx v).loc = σ.loc := rfl

theorem updGVar_glob (σ : State) (gx : GVar) (v : Int) :
    (σ.updGVar gx v).glob = ⟨upd σ.glob.vars gx v, σ.glob.arrs⟩ := rfl

theorem updArr_loc (σ : State) (ga : GAVar) (arr : List Int) :
    (σ.updArr ga arr).loc = σ.loc := rfl

theorem updArr_glob (σ : State) (ga : GAVar) (arr : List Int) :
    (σ.updArr ga arr).glob = ⟨σ.glob.vars, upd σ.glob.arrs ga arr⟩ := rfl

theorem updGVar_vars (σ : State) (gx : GVar) (v : Int) :
    (σ.updGVar gx v).glob.vars = upd σ.glob.vars gx v := rfl

theorem updGVar_arrs (σ : State) (gx : GVar) (v : Int) :
    (σ.updGVar gx v).glob.arrs = σ.glob.arrs := rfl

theorem updArr_vars (σ : State) (ga : GAVar) (arr : List Int) :
    (σ.updArr ga arr).glob.vars = σ.glob.vars := rfl

theorem updArr_arrs (σ : State) (ga : GAVar) (arr : List Int) :
    (σ.updArr ga arr).glob.arrs = upd σ.glob.arrs ga arr := rfl

/-- A second write to one local overwrites the first. -/
theorem updLocal_updLocal (σ : State) (x : Var) (v w : Int) :
    (σ.updLocal x v).updLocal x w = σ.updLocal x w := by
  simp only [State.updLocal, Lib.upd_upd_same]

theorem updGVar_updGVar (σ : State) (gx : GVar) (v w : Int) :
    (σ.updGVar gx v).updGVar gx w = σ.updGVar gx w := by
  simp only [State.updGVar, Lib.upd_upd_same]

theorem updArr_updArr (σ : State) (ga : GAVar) (a b : List Int) :
    (σ.updArr ga a).updArr ga b = σ.updArr ga b := by
  simp only [State.updArr, Lib.upd_upd_same]

/-! The fold lemmas: `wp_eval` computes on states written as records
(`updLocal_def`, … unfold the updates, so that every projection
reduces), then puts the records that are left back as chains of updates
over the state they started from: `{ glob := σ.glob, loc := upd (upd
σ.loc x a) y b }` is shown `(σ.updLocal x a).updLocal y b`. -/

theorem fold_updLocal (γ : GlobalState) (l : Var → Int) (x : Var) (v : Int) :
    ({ glob := γ, loc := upd l x v } : State) = State.updLocal ⟨γ, l⟩ x v := rfl

theorem fold_updGVar (vs : GVar → Int) (as : GAVar → List Int) (l : Var → Int) (gx : GVar)
    (v : Int) :
    ({ glob := ⟨upd vs gx v, as⟩, loc := l } : State) = State.updGVar ⟨⟨vs, as⟩, l⟩ gx v := rfl

theorem fold_updArr (vs : GVar → Int) (as : GAVar → List Int) (l : Var → Int) (ga : GAVar)
    (arr : List Int) :
    ({ glob := ⟨vs, upd as ga arr⟩, loc := l } : State) = State.updArr ⟨⟨vs, as⟩, l⟩ ga arr := rfl

theorem fold_state (σ : State) : State.mk σ.glob σ.loc = σ := rfl

theorem fold_glob (γ : GlobalState) : GlobalState.mk γ.vars γ.arrs = γ := rfl

/-! `wp_eval` folds a record only where it stands for a state of the
program: the state of a `WpD` goal, the state of an exit, the base of
an update.  A record under any other function (an invariant applied to
a state, say) stays as it was. -/

section Fold

variable {F : ProcTable} {Γ : Contracts} {c : Cmd} {Q : Exit → Prop} {mv : Option Int}
  {γ : GlobalState} {l : Var → Int} {x y : Var} {v w : Int} {vs : GVar → Int}
  {as : GAVar → List Int} {gx gy : GVar} {ga gb : GAVar} {arr arr' : List Int} {σ : State}

theorem fold_wp_updLocal : WpD F Γ c Q { glob := γ, loc := upd l x v } =
    WpD F Γ c Q (State.updLocal ⟨γ, l⟩ x v) := rfl
theorem fold_wp_updGVar : WpD F Γ c Q { glob := ⟨upd vs gx v, as⟩, loc := l } =
    WpD F Γ c Q (State.updGVar ⟨⟨vs, as⟩, l⟩ gx v) := rfl
theorem fold_wp_updArr : WpD F Γ c Q { glob := ⟨vs, upd as ga arr⟩, loc := l } =
    WpD F Γ c Q (State.updArr ⟨⟨vs, as⟩, l⟩ ga arr) := rfl
theorem fold_wp_state : WpD F Γ c Q (State.mk σ.glob σ.loc) = WpD F Γ c Q σ := rfl

theorem fold_ok_updLocal : Exit.ok { glob := γ, loc := upd l x v } =
    Exit.ok (State.updLocal ⟨γ, l⟩ x v) := rfl
theorem fold_ok_updGVar : Exit.ok { glob := ⟨upd vs gx v, as⟩, loc := l } =
    Exit.ok (State.updGVar ⟨⟨vs, as⟩, l⟩ gx v) := rfl
theorem fold_ok_updArr : Exit.ok { glob := ⟨vs, upd as ga arr⟩, loc := l } =
    Exit.ok (State.updArr ⟨⟨vs, as⟩, l⟩ ga arr) := rfl
theorem fold_ok_state : Exit.ok (State.mk σ.glob σ.loc) = Exit.ok σ := rfl

theorem fold_ret_updLocal : Exit.ret mv { glob := γ, loc := upd l x v } =
    Exit.ret mv (State.updLocal ⟨γ, l⟩ x v) := rfl
theorem fold_ret_updGVar : Exit.ret mv { glob := ⟨upd vs gx v, as⟩, loc := l } =
    Exit.ret mv (State.updGVar ⟨⟨vs, as⟩, l⟩ gx v) := rfl
theorem fold_ret_updArr : Exit.ret mv { glob := ⟨vs, upd as ga arr⟩, loc := l } =
    Exit.ret mv (State.updArr ⟨⟨vs, as⟩, l⟩ ga arr) := rfl
theorem fold_ret_state : Exit.ret mv (State.mk σ.glob σ.loc) = Exit.ret mv σ := rfl

theorem fold_updLocal_updLocal :
    State.updLocal { glob := γ, loc := upd l x v } y w =
      State.updLocal (State.updLocal ⟨γ, l⟩ x v) y w := rfl
theorem fold_updLocal_updGVar :
    State.updLocal { glob := ⟨upd vs gx v, as⟩, loc := l } y w =
      State.updLocal (State.updGVar ⟨⟨vs, as⟩, l⟩ gx v) y w := rfl
theorem fold_updLocal_updArr :
    State.updLocal { glob := ⟨vs, upd as ga arr⟩, loc := l } y w =
      State.updLocal (State.updArr ⟨⟨vs, as⟩, l⟩ ga arr) y w := rfl
theorem fold_updLocal_state : State.updLocal (State.mk σ.glob σ.loc) y w = σ.updLocal y w := rfl

theorem fold_updGVar_updLocal :
    State.updGVar { glob := γ, loc := upd l x v } gy w =
      State.updGVar (State.updLocal ⟨γ, l⟩ x v) gy w := rfl
theorem fold_updGVar_updGVar :
    State.updGVar { glob := ⟨upd vs gx v, as⟩, loc := l } gy w =
      State.updGVar (State.updGVar ⟨⟨vs, as⟩, l⟩ gx v) gy w := rfl
theorem fold_updGVar_updArr :
    State.updGVar { glob := ⟨vs, upd as ga arr⟩, loc := l } gy w =
      State.updGVar (State.updArr ⟨⟨vs, as⟩, l⟩ ga arr) gy w := rfl
theorem fold_updGVar_state : State.updGVar (State.mk σ.glob σ.loc) gy w = σ.updGVar gy w := rfl

theorem fold_updArr_updLocal :
    State.updArr { glob := γ, loc := upd l x v } gb arr' =
      State.updArr (State.updLocal ⟨γ, l⟩ x v) gb arr' := rfl
theorem fold_updArr_updGVar :
    State.updArr { glob := ⟨upd vs gx v, as⟩, loc := l } gb arr' =
      State.updArr (State.updGVar ⟨⟨vs, as⟩, l⟩ gx v) gb arr' := rfl
theorem fold_updArr_updArr :
    State.updArr { glob := ⟨vs, upd as ga arr⟩, loc := l } gb arr' =
      State.updArr (State.updArr ⟨⟨vs, as⟩, l⟩ ga arr) gb arr' := rfl
theorem fold_updArr_state : State.updArr (State.mk σ.glob σ.loc) gb arr' = σ.updArr gb arr' := rfl

end Fold

/-- A store never changes the length of any array. -/
theorem length_upd_set (arrs : GAVar → List Int) (ga b : GAVar) (i : Nat) (v : Int) :
    (upd arrs ga ((arrs ga).set i v) b).length = (arrs b).length := by
  by_cases h : b = ga
  · subst h; simp [Lib.upd_same]
  · simp [Lib.upd_other h]

/-! ## Evaluation

The evaluation equations are the shared ones of `LHL/Lib/Eval.lean` (one
per constructor; an array read is bounds-checked and reads
`l[i.toNat]?.getD 0`; short-circuit `&&?`/`||?`/`!?` as propositions),
and the operators' values those of `LHL/Lib/Data.lean`; both are tagged
into the method's simp set (section Tactics).  Here: what evaluation
leaves inside a rule premise. -/

section Eval

variable {σ : State}

/-- A disjunction is true as soon as one side is, given that the left
    side evaluates (the right one is reached only when the left is
    false). -/
theorem evalBExpr_or_true {b₁ b₂ : BExpr} (h₁ : ∃ v, evalBExpr b₁ σ = .ok v)
    (h : evalBExpr b₁ σ = .ok true ∨ evalBExpr b₂ σ = .ok true) :
    evalBExpr (.or b₁ b₂) σ = .ok true := by
  obtain ⟨v, hv⟩ := h₁
  cases v with
  | true => exact Lib.evalBExpr_or_of_true hv
  | false =>
      rw [Lib.evalBExpr_or_of_false hv]
      rcases h with h | h
      · rw [hv] at h; cases h
      · exact h

/-- `if` over two values is the value of the `if` (lets `simp` close
    "the guard evaluates" goals). -/
theorem ite_except_ok {ε α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then (.ok a : Except ε α) else .ok b) = .ok (if c then a else b) := by
  split <;> rfl

/-- An `if` compared to a value: both cases.  Not in `wp_simp_set`: on
    nested `if`s (`getD_set`, `upd_apply` on symbolic names) it grows the
    goal exponentially; the two directed lemmas below cover what
    evaluation produces (a fault in one branch). -/
theorem ite_eq_iff' {α : Sort _} (c : Prop) [Decidable c] (a b x : α) :
    ((if c then a else b) = x) ↔ (c ∧ a = x) ∨ (¬ c ∧ b = x) := by
  split <;> simp_all

/-- An evaluation that faults unless `c` (an array read's bounds) has a
    value iff `c` holds and the other branch has it. -/
theorem ite_error_right_eq_ok {ε α : Type} (c : Prop) [Decidable c] (r : Except ε α) (k : ε)
    (v : α) : ((if c then r else .error k) = .ok v) ↔ c ∧ r = .ok v := by
  split <;> simp_all

/-- An evaluation that faults when `c` (a zero divisor) has a value iff
    `c` fails and the other branch has it. -/
theorem ite_error_left_eq_ok {ε α : Type} (c : Prop) [Decidable c] (r : Except ε α) (k : ε)
    (v : α) : ((if c then .error k else r) = .ok v) ↔ ¬ c ∧ r = .ok v := by
  split <;> simp_all

/-- An existential over a value one conjunct of whose first component
    does not mention it (what `ite_error_right_eq_ok` leaves inside the
    `∃ v, evalExpr e σ = .ok v ∧ …` of a rule premise). -/
theorem exists_and_and_left {α : Sort _} (c : Prop) (p q : α → Prop) :
    (∃ v, (c ∧ p v) ∧ q v) ↔ c ∧ ∃ v, p v ∧ q v :=
  ⟨fun ⟨v, ⟨hc, hp⟩, hq⟩ => ⟨hc, v, hp, hq⟩, fun ⟨hc, v, hp, hq⟩ => ⟨v, ⟨hc, hp⟩, hq⟩⟩

end Eval

variable {F : ProcTable} {Γ : Contracts}

/-! ## Consequence -/

/-- **Consequence** (monotonicity in the postcondition). -/
theorem WpD.conseq {c : Cmd} {Q Q' : Exit → Prop} {σ : State}
    (h : WpD F Γ c Q σ) (hq : ∀ e, Q e → Q' e) : WpD F Γ c Q' σ := by
  induction h generalizing Q' with
  | skip h => exact .skip (hq _ h)
  | lassign he h => exact .lassign he (hq _ h)
  | gassign he h => exact .gassign he (hq _ h)
  | store hi hv h0 hlt h => exact .store hi hv h0 hlt (hq _ h)
  | havocL h => exact .havocL fun v => hq _ (h v)
  | havocG h => exact .havocG fun v => hq _ (h v)
  | assert hb h => exact .assert hb (hq _ h)
  | assume_true hb h => exact .assume_true hb (hq _ h)
  | assume_false hb => exact .assume_false hb
  | ret h => exact .ret (hq _ h)
  | retv he h => exact .retv he (hq _ h)
  | seq M _ _ ih₁ ih₂ =>
      refine .seq M (ih₁ fun e he => ?_) fun τ hτ => ih₂ τ hτ hq
      cases e with
      | ok τ => exact he
      | ret mv τ => exact hq _ he
  | ite_true hb _ ih => exact .ite_true hb (ih hq)
  | ite_false hb _ ih => exact .ite_false hb (ih hq)
  | whileDo I hI hg _ hexit ih =>
      refine .whileDo I hI hg (fun τ hτ hb => ih τ hτ hb fun e he => ?_)
        fun τ hτ hb => hq _ (hexit τ hτ hb)
      cases e with
      | ok τ => exact he
      | ret mv τ => exact hq _ he
  | call ha hp hpre hpost => exact .call ha hp hpre fun e he => hq _ (hpost e he)
  | lcall ha hp hpre hpost =>
      exact .lcall ha hp hpre fun e he =>
        let ⟨v, hv, h⟩ := hpost e he; ⟨v, hv, hq _ h⟩

/-- A derivation from every state of a precondition: weaken the
    precondition, strengthen nothing. -/
theorem WpD.of_imp {c : Cmd} {P P' : Assn} {Q : Exit → Prop}
    (h : ∀ σ, P σ → WpD F Γ c Q σ) (hp : ∀ σ, P' σ → P σ) :
    ∀ σ, P' σ → WpD F Γ c Q σ :=
  fun σ hσ => h σ (hp σ hσ)

/-! ## Symbolic execution -/

/-- `seq` with the weakest intermediate assertion: `c₂` derives from
    wherever `c₁` falls through. -/
theorem WpD.seq_wp {c₁ c₂ : Cmd} {Q : Exit → Prop} {σ : State}
    (h : WpD F Γ c₁ (onOk (fun τ => WpD F Γ c₂ Q τ) Q) σ) :
    WpD F Γ (.seq c₁ c₂) Q σ :=
  .seq _ h fun _ hτ => hτ

theorem onOk_ok {M : Assn} {Q : Exit → Prop} {σ : State} :
    onOk M Q (.ok σ) = M σ := rfl

theorem onOk_ret {M : Assn} {Q : Exit → Prop} {mv : Option Int} {σ : State} :
    onOk M Q (.ret mv σ) = Q (.ret mv σ) := rfl

theorem WpD.skip_seq {c : Cmd} {Q : Exit → Prop} {σ : State}
    (h : WpD F Γ c Q σ) : WpD F Γ (.seq .skip c) Q σ :=
  .seq_wp (.skip h)

theorem WpD.lassign_seq {x : Var} {e : Expr} {v : Int} {c : Cmd} {Q : Exit → Prop}
    {σ : State} (he : evalExpr e σ = .ok v) (h : WpD F Γ c Q (σ.updLocal x v)) :
    WpD F Γ (.seq (.lassign x e) c) Q σ :=
  .seq_wp (.lassign he h)

theorem WpD.gassign_seq {gx : GVar} {e : Expr} {v : Int} {c : Cmd} {Q : Exit → Prop}
    {σ : State} (he : evalExpr e σ = .ok v) (h : WpD F Γ c Q (σ.updGVar gx v)) :
    WpD F Γ (.seq (.gassign gx e) c) Q σ :=
  .seq_wp (.gassign he h)

theorem WpD.store_seq {ga : GAVar} {idx val : Expr} {i v : Int} {c : Cmd}
    {Q : Exit → Prop} {σ : State} (hi : evalExpr idx σ = .ok i) (hv : evalExpr val σ = .ok v)
    (h0 : 0 ≤ i) (hlt : i.toNat < (σ.glob.arrs ga).length)
    (h : WpD F Γ c Q (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v))) :
    WpD F Γ (.seq (.store ga idx val) c) Q σ :=
  .seq_wp (.store hi hv h0 hlt h)

theorem WpD.havocL_seq {x : Var} {c : Cmd} {Q : Exit → Prop} {σ : State}
    (h : ∀ v, WpD F Γ c Q (σ.updLocal x v)) : WpD F Γ (.seq (.havocL x) c) Q σ :=
  .seq_wp (.havocL h)

theorem WpD.havocG_seq {gx : GVar} {c : Cmd} {Q : Exit → Prop} {σ : State}
    (h : ∀ v, WpD F Γ c Q (σ.updGVar gx v)) : WpD F Γ (.seq (.havocG gx) c) Q σ :=
  .seq_wp (.havocG h)

theorem WpD.assert_seq {b : BExpr} {c : Cmd} {Q : Exit → Prop} {σ : State}
    (hb : evalBExpr b σ = .ok true) (h : WpD F Γ c Q σ) :
    WpD F Γ (.seq (.assert b) c) Q σ :=
  .seq_wp (.assert hb h)

/-- `assume b ;; c`: `c` is owed only when `b` is true. -/
theorem WpD.assume_seq {b : BExpr} {bv : Bool} {c : Cmd} {Q : Exit → Prop} {σ : State}
    (hb : evalBExpr b σ = .ok bv) (h : bv = true → WpD F Γ c Q σ) :
    WpD F Γ (.seq (.assume b) c) Q σ := by
  cases bv with
  | true => exact .seq_wp (.assume_true hb (h rfl))
  | false => exact .seq_wp (.assume_false hb)

/-- An `ite` followed by more code, with its guard settled: the rest of the
    sequence joins the taken branch. -/
theorem WpD.ite_seq {b : BExpr} {bv : Bool} {c₁ c₂ c : Cmd} {Q : Exit → Prop} {σ : State}
    (hb : evalBExpr b σ = .ok bv) (h : WpD F Γ (.seq (if bv then c₁ else c₂) c) Q σ) :
    WpD F Γ (.seq (.ite b c₁ c₂) c) Q σ := by
  cases h with
  | seq M h₁ h₂ =>
      cases bv with
      | true => exact .seq M (.ite_true hb h₁) h₂
      | false => exact .seq M (.ite_false hb h₁) h₂

/-- An `ite` followed by more code, its guard true. -/
theorem WpD.ite_true_seq {b : BExpr} {c₁ c₂ c : Cmd} {Q : Exit → Prop} {σ : State}
    (hb : evalBExpr b σ = .ok true) (h : WpD F Γ (.seq c₁ c) Q σ) :
    WpD F Γ (.seq (.ite b c₁ c₂) c) Q σ :=
  .ite_seq (bv := true) hb h

/-- An `ite` followed by more code, its guard false. -/
theorem WpD.ite_false_seq {b : BExpr} {c₁ c₂ c : Cmd} {Q : Exit → Prop} {σ : State}
    (hb : evalBExpr b σ = .ok false) (h : WpD F Γ (.seq c₂ c) Q σ) :
    WpD F Γ (.seq (.ite b c₁ c₂) c) Q σ :=
  .ite_seq (bv := false) hb h

/-- `ite` by cases on the guard: each branch under its guard value, and
    the guard evaluates (`wp_if`). -/
theorem WpD.ite_cases {b : BExpr} {c₁ c₂ : Cmd} {Q : Exit → Prop} {σ : State}
    (ht : evalBExpr b σ = .ok true → WpD F Γ c₁ Q σ)
    (hf : evalBExpr b σ = .ok false → WpD F Γ c₂ Q σ)
    (hdef : ∃ bv, evalBExpr b σ = .ok bv) :
    WpD F Γ (.ite b c₁ c₂) Q σ := by
  obtain ⟨bv, hb⟩ := hdef
  cases bv with
  | true => exact .ite_true hb (ht hb)
  | false => exact .ite_false hb (hf hb)

/-- An `ite` followed by more code, by cases on the guard (`wp_if`). -/
theorem WpD.ite_seq_cases {b : BExpr} {c₁ c₂ c : Cmd} {Q : Exit → Prop} {σ : State}
    (ht : evalBExpr b σ = .ok true → WpD F Γ (.seq c₁ c) Q σ)
    (hf : evalBExpr b σ = .ok false → WpD F Γ (.seq c₂ c) Q σ)
    (hdef : ∃ bv, evalBExpr b σ = .ok bv) :
    WpD F Γ (.seq (.ite b c₁ c₂) c) Q σ := by
  obtain ⟨bv, hb⟩ := hdef
  cases bv with
  | true => exact .ite_true_seq hb (ht hb)
  | false => exact .ite_false_seq hb (hf hb)

/-- Regroup a sequence to the left. -/
theorem WpD.seq_assoc {c₁ c₂ c₃ : Cmd} {Q : Exit → Prop} {σ : State}
    (h : WpD F Γ (.seq c₁ (.seq c₂ c₃)) Q σ) : WpD F Γ (.seq (.seq c₁ c₂) c₃) Q σ := by
  cases h with
  | seq M h₁ h₂₃ =>
      refine .seq_wp (.seq M (h₁.conseq fun e he => ?_) fun τ hτ => ?_)
      · cases e with
        | ok τ => exact he
        | ret mv τ => exact he
      · cases h₂₃ τ hτ with
        | seq M' h₂ h₃ =>
            refine h₂.conseq fun e he => ?_
            cases e with
            | ok τ' => exact h₃ τ' he
            | ret mv τ' => exact he

/-- Regroup a sequence to the right. -/
theorem WpD.seq_assoc' {c₁ c₂ c₃ : Cmd} {Q : Exit → Prop} {σ : State}
    (h : WpD F Γ (.seq (.seq c₁ c₂) c₃) Q σ) : WpD F Γ (.seq c₁ (.seq c₂ c₃)) Q σ := by
  cases h with
  | seq M h₁₂ h₃ =>
      cases h₁₂ with
      | seq M' h₁ h₂ =>
          refine .seq M' (h₁.conseq fun e he => ?_) fun τ hτ => .seq M (h₂ τ hτ) h₃
          cases e with
          | ok τ => exact he
          | ret mv τ => exact he

/-! ## Structured rules -/

/-- `ite` with the guard's value named once. -/
theorem WpD.ite {b : BExpr} {bv : Bool} {c₁ c₂ : Cmd} {Q : Exit → Prop} {σ : State}
    (hb : evalBExpr b σ = .ok bv) (h : WpD F Γ (if bv then c₁ else c₂) Q σ) :
    WpD F Γ (.ite b c₁ c₂) Q σ := by
  cases bv with
  | true => exact .ite_true hb h
  | false => exact .ite_false hb h

/-- `assume` with the guard's value named once. -/
theorem WpD.assume {b : BExpr} {bv : Bool} {Q : Exit → Prop} {σ : State}
    (hb : evalBExpr b σ = .ok bv) (h : bv = true → Q (.ok σ)) :
    WpD F Γ (.assume b) Q σ := by
  cases bv with
  | true => exact .assume_true hb (h rfl)
  | false => exact .assume_false hb

/-- The invariant rule with one step premise per invariant state: the
    guard has a value, true continues with the body, false ends in `Q`. -/
theorem WpD.whileInv {b : BExpr} {c : Cmd} {Q : Exit → Prop} {σ : State} (I : Assn)
    (h0 : I σ)
    (step : ∀ τ, I τ → ∃ bv, evalBExpr b τ = .ok bv ∧
      (bv = true → WpD F Γ c (onOk I Q) τ) ∧ (bv = false → Q (.ok τ))) :
    WpD F Γ (.whileDo b c) Q σ := by
  refine .whileDo I h0 (fun τ hτ => ?_) (fun τ hτ hb => ?_) (fun τ hτ hb => ?_)
  · obtain ⟨bv, hb, -⟩ := step τ hτ
    exact ⟨bv, hb⟩
  · obtain ⟨bv, hb', ht, -⟩ := step τ hτ
    rw [hb] at hb'; cases hb'
    exact ht rfl
  · obtain ⟨bv, hb', -, hf⟩ := step τ hτ
    rw [hb] at hb'; cases hb'
    exact hf rfl

/-- The loop rule over an invariant on the guard's truth value, the
    `Hoare`-style form: the body is derived under `I ∧ b`. -/
theorem WpD.whileDo' {b : BExpr} {c : Cmd} {Q : Exit → Prop} {σ : State} (I : Assn)
    (h0 : I σ) (hg : ∀ τ, I τ → ∃ bv, evalBExpr b τ = .ok bv)
    (hbody : ∀ τ, I τ → evalBExpr b τ = .ok true → WpD F Γ c (onOk I Q) τ)
    (hexit : ∀ τ, I τ → evalBExpr b τ = .ok false → Q (.ok τ)) :
    WpD F Γ (.whileDo b c) Q σ :=
  .whileDo I h0 hg hbody hexit

/-! ## The iff calculus (`wp_calc`)

One `↔` per command except `whileDo`: a derivation of the command is
exactly its rule's premises (the judgment is syntax-directed, so each
direction is a `cases` or a constructor).  Read left to right they are
symbolic execution by rewriting: `simp only [wp_calc, wp_simp_set]` (the
tactic `wp_vc`) turns a goal `WpD F Γ c Q σ` over loop-free code into one
verification condition, its evaluations computed; a loop stays an atom
`WpD F Γ (.whileDo b c) Q' σ'` (`wp_while`).  Read right to left (`.mp`)
they invert a `WpD` hypothesis.  An evaluation premise is
`∃ v, evalExpr e σ = .ok v ∧ …`, a guard is "it evaluates, and each value
gives its branch". -/

section Calc

variable {Q : Exit → Prop} {σ : State}

theorem WpD.skip_iff : WpD F Γ .skip Q σ ↔ Q (.ok σ) :=
  ⟨fun h => by cases h with | skip h => exact h, .skip⟩

theorem WpD.lassign_iff {x : Var} {e : Expr} :
    WpD F Γ (.lassign x e) Q σ ↔ ∃ v, evalExpr e σ = .ok v ∧ Q (.ok (σ.updLocal x v)) :=
  ⟨fun h => by cases h with | lassign he h => exact ⟨_, he, h⟩, fun ⟨_, he, h⟩ => .lassign he h⟩

theorem WpD.gassign_iff {gx : GVar} {e : Expr} :
    WpD F Γ (.gassign gx e) Q σ ↔ ∃ v, evalExpr e σ = .ok v ∧ Q (.ok (σ.updGVar gx v)) :=
  ⟨fun h => by cases h with | gassign he h => exact ⟨_, he, h⟩, fun ⟨_, he, h⟩ => .gassign he h⟩

theorem WpD.store_iff {ga : GAVar} {idx val : Expr} :
    WpD F Γ (.store ga idx val) Q σ ↔
      ∃ i, evalExpr idx σ = .ok i ∧ ∃ v, evalExpr val σ = .ok v ∧
        0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length ∧
        Q (.ok (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v))) :=
  ⟨fun h => by cases h with | store hi hv h0 hlt h => exact ⟨_, hi, _, hv, h0, hlt, h⟩,
   fun ⟨_, hi, _, hv, h0, hlt, h⟩ => .store hi hv h0 hlt h⟩

theorem WpD.havocL_iff {x : Var} :
    WpD F Γ (.havocL x) Q σ ↔ ∀ v, Q (.ok (σ.updLocal x v)) :=
  ⟨fun h => by cases h with | havocL h => exact h, .havocL⟩

theorem WpD.havocG_iff {gx : GVar} :
    WpD F Γ (.havocG gx) Q σ ↔ ∀ v, Q (.ok (σ.updGVar gx v)) :=
  ⟨fun h => by cases h with | havocG h => exact h, .havocG⟩

theorem WpD.assert_iff {b : BExpr} :
    WpD F Γ (.assert b) Q σ ↔ evalBExpr b σ = .ok true ∧ Q (.ok σ) :=
  ⟨fun h => by cases h with | assert hb h => exact ⟨hb, h⟩, fun ⟨hb, h⟩ => .assert hb h⟩

/-- `assume b`: the guard evaluates, and `Q` is owed only where it is
    true. -/
theorem WpD.assume_iff {b : BExpr} :
    WpD F Γ (.assume b) Q σ ↔
      (∃ bv, evalBExpr b σ = .ok bv) ∧ (evalBExpr b σ = .ok true → Q (.ok σ)) := by
  constructor
  · intro h
    cases h with
    | assume_true hb h => exact ⟨⟨_, hb⟩, fun _ => h⟩
    | assume_false hb => exact ⟨⟨_, hb⟩, fun h => by rw [hb] at h; cases h⟩
  · rintro ⟨⟨bv, hb⟩, h⟩
    exact .assume hb fun hbv => h (hbv ▸ hb)

theorem WpD.ret_iff : WpD F Γ .ret Q σ ↔ Q (.ret none σ) :=
  ⟨fun h => by cases h with | ret h => exact h, .ret⟩

theorem WpD.retv_iff {e : Expr} :
    WpD F Γ (.retv e) Q σ ↔ ∃ v, evalExpr e σ = .ok v ∧ Q (.ret (some v) σ) :=
  ⟨fun h => by cases h with | retv he h => exact ⟨_, he, h⟩, fun ⟨_, he, h⟩ => .retv he h⟩

/-- `c₁ ;; c₂` with the weakest intermediate assertion: `c₂` from
    wherever `c₁` falls through, `Q` on a return of `c₁`. -/
theorem WpD.seq_iff {c₁ c₂ : Cmd} :
    WpD F Γ (.seq c₁ c₂) Q σ ↔ WpD F Γ c₁ (onOk (fun τ => WpD F Γ c₂ Q τ) Q) σ := by
  refine ⟨fun h => ?_, .seq_wp⟩
  cases h with
  | seq M h₁ h₂ =>
      refine h₁.conseq fun e he => ?_
      cases e with
      | ok τ => exact h₂ τ he
      | ret mv τ => exact he

/-- `ite b c₁ c₂`: the guard evaluates, and each truth value gives its
    branch. -/
theorem WpD.ite_iff {b : BExpr} {c₁ c₂ : Cmd} :
    WpD F Γ (.ite b c₁ c₂) Q σ ↔
      (∃ bv, evalBExpr b σ = .ok bv) ∧ (evalBExpr b σ = .ok true → WpD F Γ c₁ Q σ) ∧
        (evalBExpr b σ = .ok false → WpD F Γ c₂ Q σ) := by
  constructor
  · intro h
    cases h with
    | ite_true hb h => exact ⟨⟨_, hb⟩, fun _ => h, fun h' => by rw [hb] at h'; cases h'⟩
    | ite_false hb h => exact ⟨⟨_, hb⟩, fun h' => (by rw [hb] at h'; cases h'), fun _ => h⟩
  · rintro ⟨hdef, ht, hf⟩
    exact .ite_cases ht hf hdef

/-- A call by contract: the arguments evaluate, the callee exists, its
    precondition holds, and every exit its postcondition admits gives
    `Q` once the caller's locals are back. -/
theorem WpD.call_iff {p : PName} {args : List Expr} :
    WpD F Γ (.call p args) Q σ ↔
      ∃ vs, evalArgs args σ = .ok vs ∧ (∃ proc, F p = some proc) ∧ (Γ p).pre (σ.glob, vs) ∧
        ∀ e, (Γ p).post (σ.glob, vs) e → Q (.ok { glob := e.state.glob, loc := σ.loc }) :=
  ⟨fun h => by cases h with | call ha hp hpre h => exact ⟨_, ha, ⟨_, hp⟩, hpre, h⟩,
   fun ⟨_, ha, ⟨_, hp⟩, hpre, h⟩ => .call ha hp hpre h⟩

/-- `x := p(args)` by contract: as `call_iff`, and every admitted exit
    carries the value `x` receives. -/
theorem WpD.lcall_iff {x : Var} {p : PName} {args : List Expr} :
    WpD F Γ (.lcall x p args) Q σ ↔
      ∃ vs, evalArgs args σ = .ok vs ∧ (∃ proc, F p = some proc) ∧ (Γ p).pre (σ.glob, vs) ∧
        ∀ e, (Γ p).post (σ.glob, vs) e →
          ∃ v, e.retVal = some v ∧ Q (.ok { glob := e.state.glob, loc := upd σ.loc x v }) :=
  ⟨fun h => by cases h with | lcall ha hp hpre h => exact ⟨_, ha, ⟨_, hp⟩, hpre, h⟩,
   fun ⟨_, ha, ⟨_, hp⟩, hpre, h⟩ => .lcall ha hp hpre h⟩

end Calc

/-! ## Loops in sequence position -/

/-- A loop heading a sequence, by invariant (`wp_while`): the rest of the
    sequence runs from every exit state of the loop. -/
theorem WpD.while_seq {b : BExpr} {c c₂ : Cmd} {Q : Exit → Prop} {σ : State} (I : Assn)
    (h0 : I σ) (hg : ∀ τ, I τ → ∃ bv, evalBExpr b τ = .ok bv)
    (hbody : ∀ τ, I τ → evalBExpr b τ = .ok true → WpD F Γ c (onOk I Q) τ)
    (hexit : ∀ τ, I τ → evalBExpr b τ = .ok false → WpD F Γ c₂ Q τ) :
    WpD F Γ (.seq (.whileDo b c) c₂) Q σ := by
  refine .seq (fun τ => I τ ∧ evalBExpr b τ = .ok false)
    (.whileDo I h0 hg (fun τ hτ hb => (hbody τ hτ hb).conseq fun e he => ?_)
      fun τ hτ hb => ⟨hτ, hb⟩) fun τ hτ => hexit τ hτ.1 hτ.2
  cases e with
  | ok τ => exact he
  | ret mv τ => exact he

/-! ## Fall-through derivations: a piece of code as a lemma

`okOnly P`: every exit falls through, into a state satisfying `P`.  A
derivation `WpD F Γ c (okOnly P) σ` is a closed statement about `c` (no
continuation in it), so a loop can be proved in its own lemma, by
`wp_while`, and used where it stands: `WpD.seq_ok` when more code
follows it, `WpD.ok_conseq` when it ends the derivation. -/

/-- Only fall-through exits, into `P`. -/
def okOnly (P : Assn) : Exit → Prop
  | .ok τ => P τ
  | .ret _ _ => False

theorem okOnly_ok {P : Assn} {σ : State} : okOnly P (.ok σ) = P σ := rfl

theorem okOnly_ret {P : Assn} {mv : Option Int} {σ : State} : okOnly P (.ret mv σ) = False := rfl

/-- Inside a fall-through derivation, the rest of a sequence (or of a
    loop body) owes fall-through exits too. -/
theorem onOk_okOnly {M Q : Assn} : onOk M (okOnly Q) = okOnly M := by
  funext e; cases e <;> rfl

/-- A fall-through derivation gives any postcondition its states imply. -/
theorem WpD.ok_conseq {c : Cmd} {P : Assn} {Q : Exit → Prop} {σ : State}
    (h : WpD F Γ c (okOnly P) σ) (hP : ∀ τ, P τ → Q (.ok τ)) : WpD F Γ c Q σ :=
  h.conseq fun e he => match e, he with
    | .ok τ, he => hP τ he

/-- A fall-through derivation of `c₁` followed by `c₂`: `c₂` from every
    state `c₁` ends in. -/
theorem WpD.seq_ok {c₁ c₂ : Cmd} {P : Assn} {Q : Exit → Prop} {σ : State}
    (h : WpD F Γ c₁ (okOnly P) σ) (h₂ : ∀ τ, P τ → WpD F Γ c₂ Q τ) :
    WpD F Γ (.seq c₁ c₂) Q σ :=
  .seq P (h.conseq fun e he => match e, he with
    | .ok _, he => he) h₂

/-- Weaken the states of a fall-through derivation. -/
theorem WpD.okOnly_mono {c : Cmd} {P P' : Assn} {σ : State}
    (h : WpD F Γ c (okOnly P) σ) (hP : ∀ τ, P τ → P' τ) : WpD F Γ c (okOnly P') σ :=
  h.ok_conseq hP

/-! ## Conjunction -/

/-- **Conjunction**: two derivations about one command from one state
    give one for both postconditions. -/
theorem WpD.conj {c : Cmd} {Q₁ Q₂ : Exit → Prop} {σ : State}
    (h₁ : WpD F Γ c Q₁ σ) (h₂ : WpD F Γ c Q₂ σ) :
    WpD F Γ c (fun e => Q₁ e ∧ Q₂ e) σ := by
  induction h₁ generalizing Q₂ with
  | skip h => cases h₂ with | skip h' => exact .skip ⟨h, h'⟩
  | lassign he h =>
      cases h₂ with
      | lassign he' h' => rw [he] at he'; cases he'; exact .lassign he ⟨h, h'⟩
  | gassign he h =>
      cases h₂ with
      | gassign he' h' => rw [he] at he'; cases he'; exact .gassign he ⟨h, h'⟩
  | store hi hv h0 hlt h =>
      cases h₂ with
      | store hi' hv' _ _ h' =>
          rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'
          exact .store hi hv h0 hlt ⟨h, h'⟩
  | havocL h => cases h₂ with | havocL h' => exact .havocL fun v => ⟨h v, h' v⟩
  | havocG h => cases h₂ with | havocG h' => exact .havocG fun v => ⟨h v, h' v⟩
  | assert hb h => cases h₂ with | assert _ h' => exact .assert hb ⟨h, h'⟩
  | assume_true hb h =>
      cases h₂ with
      | assume_true _ h' => exact .assume_true hb ⟨h, h'⟩
      | assume_false hb' => rw [hb] at hb'; cases hb'
  | assume_false hb => exact .assume_false hb
  | ret h => cases h₂ with | ret h' => exact .ret ⟨h, h'⟩
  | retv he h =>
      cases h₂ with
      | retv he' h' => rw [he] at he'; cases he'; exact .retv he ⟨h, h'⟩
  | seq M _ _ ih₁ ih₂ =>
      cases h₂ with
      | seq M' d₁ d₂ =>
          refine .seq (fun τ => M τ ∧ M' τ) ((ih₁ d₁).conseq fun e he => ?_)
            fun τ hτ => ih₂ τ hτ.1 (d₂ τ hτ.2)
          cases e with
          | ok τ => exact he
          | ret mv τ => exact he
  | ite_true hb _ ih =>
      cases h₂ with
      | ite_true _ d => exact .ite_true hb (ih d)
      | ite_false hb' _ => rw [hb] at hb'; cases hb'
  | ite_false hb _ ih =>
      cases h₂ with
      | ite_true hb' _ => rw [hb] at hb'; cases hb'
      | ite_false _ d => exact .ite_false hb (ih d)
  | whileDo I hI hg _ hexit ih =>
      cases h₂ with
      | whileDo I' hI' _ hbody' hexit' =>
          refine .whileDo (fun τ => I τ ∧ I' τ) ⟨hI, hI'⟩ (fun τ hτ => hg τ hτ.1)
            (fun τ hτ hb => (ih τ hτ.1 hb (hbody' τ hτ.2 hb)).conseq fun e he => ?_)
            (fun τ hτ hb => ⟨hexit τ hτ.1 hb, hexit' τ hτ.2 hb⟩)
          cases e with
          | ok τ => exact he
          | ret mv τ => exact he
  | call ha hp hpre hpost =>
      cases h₂ with
      | call ha' _ _ hpost' =>
          rw [ha] at ha'; cases ha'
          exact .call ha hp hpre fun e he => ⟨hpost e he, hpost' e he⟩
  | lcall ha hp hpre hpost =>
      cases h₂ with
      | lcall ha' _ _ hpost' =>
          rw [ha] at ha'; cases ha'
          refine .lcall ha hp hpre fun e he => ?_
          obtain ⟨v, hv, h⟩ := hpost e he
          obtain ⟨v', hv', h'⟩ := hpost' e he
          rw [hv] at hv'; cases hv'
          exact ⟨v, hv, h, h'⟩

/-! ## Frame -/

/-- `Keeps R c`: every state change `c` can make (assignments, stores,
    havocs, the caller's state after a call) is related by `R` to the
    state it starts from. -/
def Keeps (R : State → State → Prop) : Cmd → Prop
  | .lassign x _ | .havocL x => ∀ σ v, R σ (σ.updLocal x v)
  | .gassign gx _ | .havocG gx => ∀ σ v, R σ (σ.updGVar gx v)
  | .store ga _ _ => ∀ σ arr, R σ (σ.updArr ga arr)
  | .call _ _ => ∀ (σ : State) γ, R σ { glob := γ, loc := σ.loc }
  | .lcall x _ _ => ∀ (σ : State) γ v, R σ { glob := γ, loc := upd σ.loc x v }
  | .seq c₁ c₂ | .ite _ c₁ c₂ => Keeps R c₁ ∧ Keeps R c₂
  | .whileDo _ c => Keeps R c
  | _ => True

/-- **Frame**: every exit's state is related to the start state by any
    reflexive, transitive `R` that `c` keeps. -/
theorem WpD.frame {R : State → State → Prop} (hrefl : ∀ σ, R σ σ)
    (htrans : ∀ σ₁ σ₂ σ₃, R σ₁ σ₂ → R σ₂ σ₃ → R σ₁ σ₃)
    {c : Cmd} {Q : Exit → Prop} {σ : State} (h : WpD F Γ c Q σ) (hk : Keeps R c) :
    WpD F Γ c (fun e => Q e ∧ R σ e.state) σ := by
  induction h with
  | skip h => exact .skip ⟨h, hrefl _⟩
  | lassign he h => exact .lassign he ⟨h, hk _ _⟩
  | gassign he h => exact .gassign he ⟨h, hk _ _⟩
  | store hi hv h0 hlt h => exact .store hi hv h0 hlt ⟨h, hk _ _⟩
  | havocL h => exact .havocL fun v => ⟨h v, hk _ _⟩
  | havocG h => exact .havocG fun v => ⟨h v, hk _ _⟩
  | assert hb h => exact .assert hb ⟨h, hrefl _⟩
  | assume_true hb h => exact .assume_true hb ⟨h, hrefl _⟩
  | assume_false hb => exact .assume_false hb
  | ret h => exact .ret ⟨h, hrefl _⟩
  | retv he h => exact .retv he ⟨h, hrefl _⟩
  | @seq Q σ c₁ c₂ M _ _ ih₁ ih₂ =>
      refine .seq (fun τ => M τ ∧ R σ τ) ((ih₁ hk.1).conseq fun e he => ?_)
        fun τ hτ => (ih₂ τ hτ.1 hk.2).conseq fun e he => ⟨he.1, htrans _ _ _ hτ.2 he.2⟩
      cases e with
      | ok τ => exact he
      | ret mv τ => exact he
  | ite_true hb _ ih => exact .ite_true hb (ih hk.1)
  | ite_false hb _ ih => exact .ite_false hb (ih hk.2)
  | @whileDo Q σ b c I hI hg _ hexit ih =>
      refine .whileDo (fun τ => I τ ∧ R σ τ) ⟨hI, hrefl _⟩ (fun τ hτ => hg τ hτ.1)
        (fun τ hτ hb => (ih τ hτ.1 hb hk).conseq fun e he => ?_)
        (fun τ hτ hb => ⟨hexit τ hτ.1 hb, hτ.2⟩)
      cases e with
      | ok τ' => exact ⟨he.1, htrans _ _ _ hτ.2 he.2⟩
      | ret mv τ' => exact ⟨he.1, htrans _ _ _ hτ.2 he.2⟩
  | call ha hp hpre hpost => exact .call ha hp hpre fun e he => ⟨hpost e he, hk _ _⟩
  | lcall ha hp hpre hpost =>
      exact .lcall ha hp hpre fun e he =>
        let ⟨v, hv, h⟩ := hpost e he; ⟨v, hv, h, hk _ _ _⟩

/-- Whether `c` may write the local `x`. -/
def writesLocal (x : Var) : Cmd → Bool
  | .lassign y _ | .havocL y | .lcall y _ _ => decide (y = x)
  | .seq c₁ c₂ | .ite _ c₁ c₂ => writesLocal x c₁ || writesLocal x c₂
  | .whileDo _ c => writesLocal x c
  | _ => false

/-- Whether `c` may write the global scalar `gx`: calls may write any
    global. -/
def writesGVar (gx : GVar) : Cmd → Bool
  | .gassign g _ | .havocG g => decide (g = gx)
  | .call _ _ | .lcall _ _ _ => true
  | .seq c₁ c₂ | .ite _ c₁ c₂ => writesGVar gx c₁ || writesGVar gx c₂
  | .whileDo _ c => writesGVar gx c
  | _ => false

/-- Whether `c` may write the array `ga`: calls may write any global. -/
def writesArr (ga : GAVar) : Cmd → Bool
  | .store a _ _ => decide (a = ga)
  | .call _ _ | .lcall _ _ _ => true
  | .seq c₁ c₂ | .ite _ c₁ c₂ => writesArr ga c₁ || writesArr ga c₂
  | .whileDo _ c => writesArr ga c
  | _ => false

private theorem keeps_local (x : Var) :
    ∀ c, writesLocal x c = false → Keeps (fun σ τ => τ.loc x = σ.loc x) c := by
  intro c
  induction c with
  | lassign y e | havocL y =>
      intro h σ v
      simp only [writesLocal, decide_eq_false_iff_not] at h
      simp [State.updLocal, upd, Ne.symm h]
  | lcall y p args =>
      intro h σ γ v
      simp only [writesLocal, decide_eq_false_iff_not] at h
      simp [upd, Ne.symm h]
  | seq c₁ c₂ ih₁ ih₂ | ite b c₁ c₂ ih₁ ih₂ =>
      intro h
      simp only [writesLocal, Bool.or_eq_false_iff] at h
      exact ⟨ih₁ h.1, ih₂ h.2⟩
  | whileDo b c ih => exact ih
  | gassign | havocG => intro _ _ _; rfl
  | store => intro _ _ _; rfl
  | call => intro _ _ _; rfl
  | _ => intro _; trivial

private theorem keeps_gvar (gx : GVar) :
    ∀ c, writesGVar gx c = false → Keeps (fun σ τ => τ.glob.vars gx = σ.glob.vars gx) c := by
  intro c
  induction c with
  | gassign g e | havocG g =>
      intro h σ v
      simp only [writesGVar, decide_eq_false_iff_not] at h
      simp [State.updGVar, upd, Ne.symm h]
  | call | lcall => intro h; simp [writesGVar] at h
  | seq c₁ c₂ ih₁ ih₂ | ite b c₁ c₂ ih₁ ih₂ =>
      intro h
      simp only [writesGVar, Bool.or_eq_false_iff] at h
      exact ⟨ih₁ h.1, ih₂ h.2⟩
  | whileDo b c ih => exact ih
  | lassign | havocL => intro _ _ _; rfl
  | store => intro _ _ _; rfl
  | _ => intro _; trivial

private theorem keeps_arr (ga : GAVar) :
    ∀ c, writesArr ga c = false → Keeps (fun σ τ => τ.glob.arrs ga = σ.glob.arrs ga) c := by
  intro c
  induction c with
  | store a i e =>
      intro h σ arr
      simp only [writesArr, decide_eq_false_iff_not] at h
      simp [State.updArr, upd, Ne.symm h]
  | call | lcall => intro h; simp [writesArr] at h
  | seq c₁ c₂ ih₁ ih₂ | ite b c₁ c₂ ih₁ ih₂ =>
      intro h
      simp only [writesArr, Bool.or_eq_false_iff] at h
      exact ⟨ih₁ h.1, ih₂ h.2⟩
  | whileDo b c ih => exact ih
  | lassign | havocL => intro _ _ _; rfl
  | gassign | havocG => intro _ _ _; rfl
  | _ => intro _; trivial

/-- A local `c` never writes keeps its value (`writesLocal x c = false`
    is `rfl` on concrete code). -/
theorem WpD.frame_local {c : Cmd} {Q : Exit → Prop} {σ : State} (x : Var)
    (h : WpD F Γ c Q σ) (hx : writesLocal x c = false) :
    WpD F Γ c (fun e => Q e ∧ e.state.loc x = σ.loc x) σ :=
  h.frame (R := fun σ τ => τ.loc x = σ.loc x) (fun _ => rfl)
    (fun _ _ _ h₁ h₂ => h₂.trans h₁) (keeps_local x c hx)

/-- A global scalar `c` never writes keeps its value. -/
theorem WpD.frame_gvar {c : Cmd} {Q : Exit → Prop} {σ : State} (gx : GVar)
    (h : WpD F Γ c Q σ) (hx : writesGVar gx c = false) :
    WpD F Γ c (fun e => Q e ∧ e.state.glob.vars gx = σ.glob.vars gx) σ :=
  h.frame (R := fun σ τ => τ.glob.vars gx = σ.glob.vars gx) (fun _ => rfl)
    (fun _ _ _ h₁ h₂ => h₂.trans h₁) (keeps_gvar gx c hx)

/-- An array `c` never writes keeps its contents. -/
theorem WpD.frame_arr {c : Cmd} {Q : Exit → Prop} {σ : State} (ga : GAVar)
    (h : WpD F Γ c Q σ) (hx : writesArr ga c = false) :
    WpD F Γ c (fun e => Q e ∧ e.state.glob.arrs ga = σ.glob.arrs ga) σ :=
  h.frame (R := fun σ τ => τ.glob.arrs ga = σ.glob.arrs ga) (fun _ => rfl)
    (fun _ _ _ h₁ h₂ => h₂.trans h₁) (keeps_arr ga c hx)

/-! ## Loops with their frame

`Agree c σ τ`: every local, global scalar and array that `c` never
writes has the same value in `τ` as in `σ`.  `whileInv_framed` gives it
to every invariant state, `σ` being the loop's entry state: the
invariant only has to speak of what the loop writes (and may still name
the entry state `σ` as a ghost).  On concrete code the side conditions
`writesLocal x c = false`, … are `rfl` (`Agree.loc`, `Agree.gvar`,
`Agree.arr`). -/

/-- What `c` never writes is the same in `τ` as in `σ`. -/
def Agree (c : Cmd) (σ τ : State) : Prop :=
  (∀ x, writesLocal x c = false → τ.loc x = σ.loc x) ∧
  (∀ gx, writesGVar gx c = false → τ.glob.vars gx = σ.glob.vars gx) ∧
  (∀ ga, writesArr ga c = false → τ.glob.arrs ga = σ.glob.arrs ga)

theorem Agree.loc {c : Cmd} {σ τ : State} (h : Agree c σ τ) (x : Var)
    (hx : writesLocal x c = false) : τ.loc x = σ.loc x := h.1 x hx

theorem Agree.gvar {c : Cmd} {σ τ : State} (h : Agree c σ τ) (gx : GVar)
    (hx : writesGVar gx c = false) : τ.glob.vars gx = σ.glob.vars gx := h.2.1 gx hx

theorem Agree.arr {c : Cmd} {σ τ : State} (h : Agree c σ τ) (ga : GAVar)
    (hx : writesArr ga c = false) : τ.glob.arrs ga = σ.glob.arrs ga := h.2.2 ga hx

theorem Agree.refl (c : Cmd) (σ : State) : Agree c σ σ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Agree.trans {c : Cmd} {σ₁ σ₂ σ₃ : State} (h₁ : Agree c σ₁ σ₂) (h₂ : Agree c σ₂ σ₃) :
    Agree c σ₁ σ₃ :=
  ⟨fun x hx => (h₂.1 x hx).trans (h₁.1 x hx), fun gx hx => (h₂.2.1 gx hx).trans (h₁.2.1 gx hx),
   fun ga hx => (h₂.2.2 ga hx).trans (h₁.2.2 ga hx)⟩

/-- A family of relations each kept by `c` is kept as a whole. -/
private theorem keeps_forall {ι : Sort _} {R : ι → State → State → Prop} :
    ∀ c, (∀ i, Keeps (R i) c) → Keeps (fun σ τ => ∀ i, R i σ τ) c := by
  intro c
  induction c with
  | seq c₁ c₂ ih₁ ih₂ | ite b c₁ c₂ ih₁ ih₂ =>
      intro h; exact ⟨ih₁ fun i => (h i).1, ih₂ fun i => (h i).2⟩
  | whileDo b c ih => exact ih
  | lassign | havocL | gassign | havocG => intro h σ v i; exact h i σ v
  | store => intro h σ arr i; exact h i σ arr
  | call => intro h σ γ i; exact h i σ γ
  | lcall => intro h σ γ v i; exact h i σ γ v
  | _ => intro _; trivial

private theorem keeps_and {R₁ R₂ : State → State → Prop} :
    ∀ c, Keeps R₁ c → Keeps R₂ c → Keeps (fun σ τ => R₁ σ τ ∧ R₂ σ τ) c := by
  intro c
  induction c with
  | seq c₁ c₂ ih₁ ih₂ | ite b c₁ c₂ ih₁ ih₂ =>
      intro h₁ h₂; exact ⟨ih₁ h₁.1 h₂.1, ih₂ h₁.2 h₂.2⟩
  | whileDo b c ih => exact ih
  | lassign | havocL | gassign | havocG => intro h₁ h₂ σ v; exact ⟨h₁ σ v, h₂ σ v⟩
  | store => intro h₁ h₂ σ arr; exact ⟨h₁ σ arr, h₂ σ arr⟩
  | call => intro h₁ h₂ σ γ; exact ⟨h₁ σ γ, h₂ σ γ⟩
  | lcall => intro h₁ h₂ σ γ v; exact ⟨h₁ σ γ v, h₂ σ γ v⟩
  | _ => intro _ _; trivial

/-- `c` keeps `Agree c`. -/
private theorem keeps_agree (c : Cmd) : Keeps (Agree c) c :=
  keeps_and c (keeps_forall c fun x => keeps_forall c fun hx => keeps_local x c hx)
    (keeps_and c (keeps_forall c fun gx => keeps_forall c fun hx => keeps_gvar gx c hx)
      (keeps_forall c fun ga => keeps_forall c fun hx => keeps_arr ga c hx))

/-- **The framed loop rule**: as `whileDo'`, with every invariant state
    `τ` also agreeing with the loop's entry state `σ` on everything the
    body never writes (`Agree c σ τ`). -/
theorem WpD.whileInv_framed {b : BExpr} {c : Cmd} {Q : Exit → Prop} {σ : State} (I : Assn)
    (h0 : I σ) (hg : ∀ τ, I τ → Agree c σ τ → ∃ bv, evalBExpr b τ = .ok bv)
    (hbody : ∀ τ, I τ → Agree c σ τ → evalBExpr b τ = .ok true → WpD F Γ c (onOk I Q) τ)
    (hexit : ∀ τ, I τ → Agree c σ τ → evalBExpr b τ = .ok false → Q (.ok τ)) :
    WpD F Γ (.whileDo b c) Q σ := by
  refine .whileDo (fun τ => I τ ∧ Agree c σ τ) ⟨h0, .refl c σ⟩ (fun τ hτ => hg τ hτ.1 hτ.2)
    (fun τ hτ hb => ?_) fun τ hτ hb => hexit τ hτ.1 hτ.2 hb
  refine ((hbody τ hτ.1 hτ.2 hb).frame (R := Agree c) (Agree.refl c)
    (fun _ _ _ h₁ h₂ => h₁.trans h₂) (keeps_agree c)).conseq fun e he => ?_
  cases e with
  | ok τ' => exact ⟨he.1, hτ.2.trans he.2⟩
  | ret mv τ' => exact he.1

/-- The framed loop rule for a loop heading a sequence
    (`wp_while_framed`). -/
theorem WpD.while_seq_framed {b : BExpr} {c c₂ : Cmd} {Q : Exit → Prop} {σ : State} (I : Assn)
    (h0 : I σ) (hg : ∀ τ, I τ → Agree c σ τ → ∃ bv, evalBExpr b τ = .ok bv)
    (hbody : ∀ τ, I τ → Agree c σ τ → evalBExpr b τ = .ok true → WpD F Γ c (onOk I Q) τ)
    (hexit : ∀ τ, I τ → Agree c σ τ → evalBExpr b τ = .ok false → WpD F Γ c₂ Q τ) :
    WpD F Γ (.seq (.whileDo b c) c₂) Q σ := by
  refine .seq (fun τ => I τ ∧ Agree c σ τ ∧ evalBExpr b τ = .ok false)
    (.whileInv_framed I h0 hg (fun τ hτ hA hb => (hbody τ hτ hA hb).conseq fun e he => ?_)
      fun τ hτ hA hb => ⟨hτ, hA, hb⟩) fun τ hτ => hexit τ hτ.1 hτ.2.1 hτ.2.2
  cases e with
  | ok τ => exact he
  | ret mv τ => exact he

/-! ## Unrolling a loop -/

/-- **Unrolling**: a loop is derivable iff its first iteration, as an
    `ite`, is. -/
theorem WpD.while_unfold_iff {b : BExpr} {c : Cmd} {Q : Exit → Prop} {σ : State} :
    WpD F Γ (.whileDo b c) Q σ ↔ WpD F Γ (.ite b (.seq c (.whileDo b c)) .skip) Q σ := by
  constructor
  · intro h
    cases h with
    | whileDo I hI hg hbody hexit =>
        obtain ⟨bv, hb⟩ := hg σ hI
        cases bv with
        | true =>
            refine .ite_true hb (.seq I (hbody σ hI hb) fun τ hτ => ?_)
            exact .whileDo I hτ hg hbody hexit
        | false => exact .ite_false hb (.skip (hexit σ hI hb))
  · intro h
    refine .whileDo (fun τ => τ = σ ∨ WpD F Γ (.whileDo b c) Q τ) (.inl rfl) ?_ ?_ ?_
    · rintro τ (rfl | hτ)
      · cases h with
        | ite_true hb _ => exact ⟨_, hb⟩
        | ite_false hb _ => exact ⟨_, hb⟩
      · cases hτ with
        | whileDo I hI hg _ _ => exact hg τ hI
    · rintro τ (rfl | hτ) hb
      · cases h with
        | ite_true _ h =>
            cases h with
            | seq M h₁ h₂ =>
                refine h₁.conseq fun e he => ?_
                cases e with
                | ok τ' => exact .inr (h₂ τ' he)
                | ret mv τ' => exact he
        | ite_false hb' _ => rw [hb] at hb'; cases hb'
      · cases hτ with
        | whileDo I hI hg hbody hexit =>
            refine (hbody τ hI hb).conseq fun e he => ?_
            cases e with
            | ok τ' => exact .inr (.whileDo I he hg hbody hexit)
            | ret mv τ' => exact he
    · rintro τ (rfl | hτ) hb
      · cases h with
        | ite_true hb' _ => rw [hb] at hb'; cases hb'
        | ite_false _ h => cases h with | skip h => exact h
      · cases hτ with
        | whileDo I hI _ _ hexit => exact hexit τ hI hb

/-- Unrolling, the direction that proves a loop. -/
theorem WpD.while_unfold {b : BExpr} {c : Cmd} {Q : Exit → Prop} {σ : State}
    (h : WpD F Γ (.ite b (.seq c (.whileDo b c)) .skip) Q σ) : WpD F Γ (.whileDo b c) Q σ :=
  WpD.while_unfold_iff.2 h

/-! ## Contracts of returning and void procedures -/

theorem returning_pre {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} :
    (Contract.returning pre post).pre = pre := rfl

theorem returning_post_ret_some {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {i v σ} :
    (Contract.returning pre post).post i (.ret (some v) σ) = post i v σ.glob := rfl

theorem returning_post_ret_none {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {i σ} :
    (Contract.returning pre post).post i (.ret none σ) = False := rfl

theorem returning_post_ok {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {i σ} :
    (Contract.returning pre post).post i (.ok σ) = False := rfl

theorem void_pre {pre : InitialState → Prop}
    {post : InitialState → GlobalState → Prop} :
    (Contract.void pre post).pre = pre := rfl

theorem void_post_ok {pre : InitialState → Prop}
    {post : InitialState → GlobalState → Prop} {i σ} :
    (Contract.void pre post).post i (.ok σ) = post i σ.glob := rfl

theorem void_post_ret_none {pre : InitialState → Prop}
    {post : InitialState → GlobalState → Prop} {i σ} :
    (Contract.void pre post).post i (.ret none σ) = post i σ.glob := rfl

theorem void_post_ret_some {pre : InitialState → Prop}
    {post : InitialState → GlobalState → Prop} {i v σ} :
    (Contract.void pre post).post i (.ret (some v) σ) = False := rfl

/-! ## Contract tables from `Contract`s

A list of `(name, Contract)` pairs becomes a contract table
(`specContracts`, `LHL/Logic/Tables.lean`): a
call of a listed procedure must pass the declared number of arguments
and meet the precondition; an unlisted procedure cannot be called.  The
arity sits in the contract's precondition, not in the call rule, so
completeness needs no well-formedness.  Each listed contract is derived
by its body under the whole table (`ProcWp`, mutual recursion allowed).
A table mixing in contracts proved some other way is in
`LHL/WP/WPSoundAndComplete.lean`, not in a task's scope. -/

/-- A table of `Contract`s is valid when every listed contract is derived
    by its body under the table (mutual recursion allowed). -/
theorem specContracts_valid {specs : List (PName × Contract)}
    (h : ∀ p s, specOf specs p = some s → ProcWp (specContracts F specs) s F p) :
    Valid F (specContracts F specs) := by
  intro p proc i hp hpre
  cases hs : specOf specs p with
  | none => rw [specContracts_none hs] at hpre; exact hpre.elim
  | some s =>
      rw [specContracts_of hs] at hpre ⊢
      obtain ⟨proc', hp', hb⟩ := h p s hs
      rw [hp] at hp'; cases hp'
      exact hb i (hpre.1 proc hp) hpre.2

/-- **The task statement from `Contract`s**: every listed contract derived
    by its body under the table, and `main`'s body derived under it. -/
theorem programProvable_of_specs {prog : Program} {specs : List (PName × Contract)}
    (h : ∀ p s, specOf specs p = some s → ProcWp (specContracts prog.table specs) s prog.table p)
    {sp : Spec} (hmain : ProgramWp (specContracts prog.table specs) sp prog) :
    ProgramProvable sp prog :=
  ⟨_, specContracts_valid h, hmain⟩

/-- **The task statement for call-free code**: `main`'s body derived
    under the empty table (no procedure can be called). -/
theorem programProvable_of_noSpecs {prog : Program} {sp : Spec}
    (hmain : ProgramWp (specContracts prog.table []) sp prog) : ProgramProvable sp prog :=
  programProvable_of_specs (fun _ _ h => by simp [specOf] at h) hmain

/-- A void call of a listed procedure, through its `Contract`. -/
theorem WpD.call_spec {specs : List (PName × Contract)} {p : PName} {s : Contract}
    {args : List Expr} {vs : List Int} {proc : Proc} {Q : Exit → Prop} {σ : State}
    (hs : specOf specs p = some s) (ha : evalArgs args σ = .ok vs) (hp : F p = some proc)
    (hlen : vs.length = proc.params.length) (hpre : s.pre (σ.glob, vs))
    (h : ∀ e, s.post (σ.glob, vs) e → Q (.ok { glob := e.state.glob, loc := σ.loc })) :
    WpD F (specContracts F specs) (.call p args) Q σ := by
  refine .call ha hp ?_ ?_
  · exact specContracts_pre hs hp hlen hpre
  · rw [specContracts_post hs]; exact h

/-- `x := p(args)` for a listed procedure, through its `Contract`. -/
theorem WpD.lcall_spec {specs : List (PName × Contract)} {x : Var} {p : PName}
    {s : Contract} {args : List Expr} {vs : List Int} {proc : Proc} {Q : Exit → Prop}
    {σ : State} (hs : specOf specs p = some s) (ha : evalArgs args σ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : s.pre (σ.glob, vs))
    (h : ∀ e, s.post (σ.glob, vs) e →
      ∃ v, e.retVal = some v ∧ Q (.ok { glob := e.state.glob, loc := upd σ.loc x v })) :
    WpD F (specContracts F specs) (.lcall x p args) Q σ := by
  refine .lcall ha hp ?_ ?_
  · exact specContracts_pre hs hp hlen hpre
  · rw [specContracts_post hs]; exact h

/-- `x := p(args)` for a `returning` contract: the value and final globals
    the contract admits give `Q`. -/
theorem WpD.lcall_returning {specs : List (PName × Contract)} {x : Var} {p : PName}
    {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop}
    {args : List Expr} {vs : List Int} {proc : Proc} {Q : Exit → Prop} {σ : State}
    (hs : specOf specs p = some (.returning pre post)) (ha : evalArgs args σ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : pre (σ.glob, vs))
    (h : ∀ v γ', post (σ.glob, vs) v γ' → Q (.ok { glob := γ', loc := upd σ.loc x v })) :
    WpD F (specContracts F specs) (.lcall x p args) Q σ :=
  .lcall_spec hs ha hp hlen hpre fun e he =>
    match e, he with
    | .ret (some v) σ', he => ⟨v, rfl, h v σ'.glob he⟩

/-- `call p(args)` for a `returning` contract: the value is dropped. -/
theorem WpD.call_returning {specs : List (PName × Contract)} {p : PName}
    {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop}
    {args : List Expr} {vs : List Int} {proc : Proc} {Q : Exit → Prop} {σ : State}
    (hs : specOf specs p = some (.returning pre post)) (ha : evalArgs args σ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : pre (σ.glob, vs))
    (h : ∀ v γ', post (σ.glob, vs) v γ' → Q (.ok { glob := γ', loc := σ.loc })) :
    WpD F (specContracts F specs) (.call p args) Q σ :=
  .call_spec hs ha hp hlen hpre fun e he =>
    match e, he with
    | .ret (some v) σ', he => h v σ'.glob he

/-- `call p(args)` for a `void` contract. -/
theorem WpD.call_void {specs : List (PName × Contract)} {p : PName}
    {pre : InitialState → Prop}
    {post : InitialState → GlobalState → Prop}
    {args : List Expr} {vs : List Int} {proc : Proc} {Q : Exit → Prop} {σ : State}
    (hs : specOf specs p = some (.void pre post)) (ha : evalArgs args σ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : pre (σ.glob, vs))
    (h : ∀ γ', post (σ.glob, vs) γ' → Q (.ok { glob := γ', loc := σ.loc })) :
    WpD F (specContracts F specs) (.call p args) Q σ :=
  .call_spec hs ha hp hlen hpre fun e he =>
    match e, he with
    | .ok σ', he => h σ'.glob he
    | .ret none σ', he => h σ'.glob he

/-- `call p(args)` for a framed contract (`Contract.framed vars arrs c`,
    `LHL/Logic/Tables.lean`): the continuation also learns that every
    global scalar outside `vars` and every array outside `arrs` is as the
    call found it. -/
theorem WpD.call_framed {specs : List (PName × Contract)} {p : PName} {vars : List GVar}
    {arrs : List GAVar} {c : Contract} {args : List Expr} {vs : List Int} {proc : Proc}
    {Q : Exit → Prop} {σ : State}
    (hs : specOf specs p = some (c.framed vars arrs)) (ha : evalArgs args σ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : c.pre (σ.glob, vs))
    (h : ∀ e, c.post (σ.glob, vs) e →
      (∀ g, g ∉ vars → e.state.glob.vars g = σ.glob.vars g) →
      (∀ a, a ∉ arrs → e.state.glob.arrs a = σ.glob.arrs a) →
      Q (.ok { glob := e.state.glob, loc := σ.loc })) :
    WpD F (specContracts F specs) (.call p args) Q σ :=
  .call_spec hs ha hp hlen hpre fun e he => h e he.1 he.2.1 he.2.2

/-- `x := p(args)` for a framed contract: as `call_framed`, and every
    admitted exit carries the value `x` receives. -/
theorem WpD.lcall_framed {specs : List (PName × Contract)} {x : Var} {p : PName}
    {vars : List GVar} {arrs : List GAVar} {c : Contract} {args : List Expr} {vs : List Int}
    {proc : Proc} {Q : Exit → Prop} {σ : State}
    (hs : specOf specs p = some (c.framed vars arrs)) (ha : evalArgs args σ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : c.pre (σ.glob, vs))
    (h : ∀ e, c.post (σ.glob, vs) e →
      (∀ g, g ∉ vars → e.state.glob.vars g = σ.glob.vars g) →
      (∀ a, a ∉ arrs → e.state.glob.arrs a = σ.glob.arrs a) →
      ∃ v, e.retVal = some v ∧ Q (.ok { glob := e.state.glob, loc := upd σ.loc x v })) :
    WpD F (specContracts F specs) (.lcall x p args) Q σ :=
  .lcall_spec hs ha hp hlen hpre fun e he => h e he.1 he.2.1 he.2.2

/-- `x := p(args)` for a framed `returning` contract: the value and final
    globals the contract admits, with the frame, give `Q`. -/
theorem WpD.lcall_returning_framed {specs : List (PName × Contract)} {x : Var} {p : PName}
    {vars : List GVar} {arrs : List GAVar} {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {args : List Expr} {vs : List Int}
    {proc : Proc} {Q : Exit → Prop} {σ : State}
    (hs : specOf specs p = some ((Contract.returning pre post).framed vars arrs))
    (ha : evalArgs args σ = .ok vs) (hp : F p = some proc)
    (hlen : vs.length = proc.params.length) (hpre : pre (σ.glob, vs))
    (h : ∀ v γ', post (σ.glob, vs) v γ' →
      (∀ g, g ∉ vars → γ'.vars g = σ.glob.vars g) →
      (∀ a, a ∉ arrs → γ'.arrs a = σ.glob.arrs a) →
      Q (.ok { glob := γ', loc := upd σ.loc x v })) :
    WpD F (specContracts F specs) (.lcall x p args) Q σ :=
  .lcall_framed hs ha hp hlen hpre fun e he hv ha' =>
    match e, he with
    | .ret (some v) σ', he => ⟨v, rfl, h v σ'.glob he hv ha'⟩

/-- `call p(args)` for a framed `returning` contract: the value is
    dropped. -/
theorem WpD.call_returning_framed {specs : List (PName × Contract)} {p : PName}
    {vars : List GVar} {arrs : List GAVar} {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {args : List Expr} {vs : List Int}
    {proc : Proc} {Q : Exit → Prop} {σ : State}
    (hs : specOf specs p = some ((Contract.returning pre post).framed vars arrs))
    (ha : evalArgs args σ = .ok vs) (hp : F p = some proc)
    (hlen : vs.length = proc.params.length) (hpre : pre (σ.glob, vs))
    (h : ∀ v γ', post (σ.glob, vs) v γ' →
      (∀ g, g ∉ vars → γ'.vars g = σ.glob.vars g) →
      (∀ a, a ∉ arrs → γ'.arrs a = σ.glob.arrs a) →
      Q (.ok { glob := γ', loc := σ.loc })) :
    WpD F (specContracts F specs) (.call p args) Q σ :=
  .call_framed hs ha hp hlen hpre fun e he hv ha' =>
    match e, he with
    | .ret (some v) σ', he => h v σ'.glob he hv ha'

/-- `call p(args)` for a framed `void` contract. -/
theorem WpD.call_void_framed {specs : List (PName × Contract)} {p : PName}
    {vars : List GVar} {arrs : List GAVar} {pre : InitialState → Prop}
    {post : InitialState → GlobalState → Prop} {args : List Expr} {vs : List Int}
    {proc : Proc} {Q : Exit → Prop} {σ : State}
    (hs : specOf specs p = some ((Contract.void pre post).framed vars arrs))
    (ha : evalArgs args σ = .ok vs) (hp : F p = some proc)
    (hlen : vs.length = proc.params.length) (hpre : pre (σ.glob, vs))
    (h : ∀ γ', post (σ.glob, vs) γ' →
      (∀ g, g ∉ vars → γ'.vars g = σ.glob.vars g) →
      (∀ a, a ∉ arrs → γ'.arrs a = σ.glob.arrs a) →
      Q (.ok { glob := γ', loc := σ.loc })) :
    WpD F (specContracts F specs) (.call p args) Q σ :=
  .call_framed hs ha hp hlen hpre fun e he hv ha' =>
    match e, he with
    | .ok σ', he => h σ'.glob he hv ha'
    | .ret none σ', he => h σ'.glob he hv ha'

/-! ## Tactics

They only build terms the kernel checks against the rules.

* `wp_simp`, `wp_simp [h, …]`, `wp_simp … at h`: `simp only` over the
  method's simp set (below); `wp_eval` is the same tactic, named for its
  main use: the state updates and operators unfolded, for the leaf premises of the rules
  (`evalExpr e σ = .ok v`, guards), for postconditions over updated
  states, and for guard hypotheses.  Accessors end in the core's form
  (`σ.loc x`, `σ.glob.vars g`, `σ.glob.arrs a`), updates on distinct
  literal names are resolved, and an evaluation that faults in one
  branch of an `if` (an array read, a division) has a value iff the `if`
  takes the other branch (`ite_error_right_eq_ok`/`_left_`; a general
  `if` compared to a value is left alone: `ite_eq_iff'` is not in the
  set).
* `wp_step`: one step of symbolic execution on a goal `WpD F Γ c Q σ`:
  the rule (or `*_seq` shortcut) of the first command, its evaluation
  premises closed by `rfl` (that is, by definitional unfolding in the
  kernel's reduction, which can be slow on wide bit-vector literals:
  `wp_step [h, …]` or `wp_vc` evaluate by rewriting instead); a sequence nested
  on the left is regrouped.  It fails, leaving the goal alone, when an
  evaluation is stuck (a division, an array read, a guard over unknown
  values: a guard must compute to `true` or `false`), a choice is needed
  (`seq`'s `M`, a loop invariant, a call, a store) or the
  command faults.  An `assume` whose guard computes to `false` closes
  the goal.
* `wp_step [h, …]`: as `wp_step`, and where computation is stuck, the
  evaluation premises by `wp_value [h, …]`, guards by `wp_guard [h, …]`,
  a store's bounds by `omega` (after `wp_eval [h, …]`): array reads,
  divisions and guards whose value the hypotheses settle.
* `wp_value [h, …]`, `wp_guard [h, …]`: close one evaluation premise
  (`evalExpr e σ = .ok v`, `v` possibly still unknown) or one guard
  (`evalBExpr b σ = .ok true`/`false`); `wp_eval_omega [h, …]`:
  `wp_eval` with `omega` discharging side conditions (an `if` on an
  array read's bounds or on a divisor, decided by the hypotheses in
  context).
* `wp_steps`, `wp_steps [h, …]`: `wp_step` as long as it applies, the
  state normalised once at the end (`wp_norm_state`: a chain of updates
  over the start state); stopped at a command it could take with more
  facts, it says (as an info message) what that command needs.
* `wp_arith`, `wp_arith [h, …]`: `wp_eval` on the goal and every
  hypothesis, then `omega`, then `grind`.
* `wp_if h` (or `wp_if`): on a goal whose command is `ite b c₁ c₂`, or
  `ite b c₁ c₂ ;; c`, one goal per truth value of `b`, in order
  `true` then `false`, with the hypothesis `h : evalBExpr b σ = .ok bv`
  simplified by `wp_eval at h` (a branch the guard cannot take is
  closed); then a goal `∃ bv, evalBExpr b σ = .ok bv` when the guard
  does not evaluate by computation or `wp_eval`.
* `wp_vc`, `wp_vc [h, …]`, `wp_vc … at h`: `wp_simp` with the
  per-command `↔` lemmas (`wp_calc`): a goal `WpD F Γ c Q σ` over
  loop-free code becomes one verification condition (a hypothesis, one
  inverted derivation); a loop stays an atom.
* `wp_while I`, `wp_while_framed I`: the invariant rule (plain, or with
  `Agree c σ τ` given to each premise) on a loop, alone or heading a
  sequence; goals tagged `init`, `guard`, `body`, `exit`, universally
  quantified over the invariant state.
* `wp_call`: a call through `specContracts`, alone or heading a
  sequence; goals tagged `pre` and `post`.
* `wp_while`, `wp_if`, `wp_call` on a goal whose first command is not
  theirs say which command it is, and why `wp_steps` stopped there. -/

/-! ### The method's simp set

`wp_simp_set` (registered in `LHL/WP/WP.lean`) holds the helpers of this
file, the equations of the state updates (as `rfl` theorems), the shared
`LHL.Lib` lemmas that rewrite in one direction (evaluation equations,
operator values as `Int` formulas, array reads in the normal form
`l[i]?.getD 0`, reads after stores, `upd`, `assignParams_cons'`), the
abbreviations of the notation, and a few logical
facts of Lean's core (equalities of constructors, `decide`, `and`/`or`
with `True`/`False`, existentials over an equation).  `wp_simp` is
`simp only` over that set and Lean's simprocs for literals (integer
arithmetic and comparisons, string equality), constructor disequality,
and `if`s on a decided condition.  Nothing here is a global `simp`
lemma: plain `simp` is Lean's default set, unchanged. -/

-- states
attribute [wp_simp_set] lv_def gv_def arr_def glob_gv_def glob_arr_def updLocal_def updGVar_def
   updArr_def length_upd_set calleeEntry_def state_ok state_ret retVal_ok retVal_ret onOk_ok
   onOk_ret okOnly_ok okOnly_ret onOk_okOnly Lib.upd_apply Lib.assignParams_nil Lib.assignParams_cons' List.tail_cons
   List.tail_nil List.headD_cons List.headD_nil

-- the notation
attribute [wp_simp_set] Expr.ofNat_def Expr.neg_def Expr.add_def Expr.sub_def Expr.mul_def
   Expr.div_def Expr.mod_def

-- evaluation (the shared equations, `LHL/Lib/Eval.lean`)
attribute [wp_simp_set] Lib.bind_ok Lib.bind_error Lib.ite_bind Lib.evalExpr_lit Lib.evalExpr_lvar
   Lib.evalExpr_gvar Lib.evalExpr_aread Lib.evalExpr_intBinop Lib.evalExpr_intUnop
   Lib.evalExpr_bvLit Lib.evalExpr_bvCast Lib.evalExpr_bvSCast Lib.evalExpr_bvUnop
   Lib.evalExpr_bvBinop Lib.evalArgs_nil Lib.evalArgs_cons Lib.evalBExpr_tt Lib.evalBExpr_ff
   Lib.evalBExpr_intCmp Lib.evalBExpr_bvCmp Lib.evalBExpr_not Lib.evalBExpr_and Lib.evalBExpr_or
   ite_except_ok ite_error_right_eq_ok ite_error_left_eq_ok exists_and_and_left

-- operators: their values as `Int` formulas (`LHL/Lib/Data.lean`)
attribute [wp_simp_set] Lib.intBinop_add Lib.intBinop_sub Lib.intBinop_mul Lib.intBinop_div
   Lib.intBinop_mod Lib.intUnop_neg Lib.intCmp_eq Lib.intCmp_ne Lib.intCmp_lt Lib.intCmp_le
   Lib.intCmp_gt Lib.intCmp_ge Lib.bvUnop_neg Lib.bvUnop_not Lib.bvBinop_add Lib.bvBinop_sub
   Lib.bvBinop_mul Lib.bvBinop_udiv Lib.bvBinop_urem Lib.bvBinop_sdiv Lib.bvBinop_srem
   Lib.bvBinop_and Lib.bvBinop_or Lib.bvBinop_xor Lib.bvBinop_shl Lib.bvBinop_lshr
   Lib.bvBinop_ashr Lib.bvCmp_eq Lib.bvCmp_ne Lib.bvCmp_ult Lib.bvCmp_ule Lib.bvCmp_ugt
   Lib.bvCmp_uge Lib.bvCmp_slt Lib.bvCmp_sle Lib.bvCmp_sgt Lib.bvCmp_sge Lib.val_ofVal
   Lib.toInt_ofVal Lib.ofVal_val

-- arrays in the normal form `l[i]?.getD 0` (`LHL/Lib/Data.lean`); a
-- specification's `l.getD i 0` is put in it by core's `List.getD_eq_getElem?_getD`
attribute [wp_simp_set] List.getD_eq_getElem?_getD Lib.getD_set Lib.set_getD_self Lib.getD_nil
   Lib.getD_cons_zero Lib.getD_cons_succ Lib.toNat_natCast

-- contracts
attribute [wp_simp_set] returning_pre returning_post_ret_some returning_post_ret_none
   returning_post_ok void_pre void_post_ok void_post_ret_none void_post_ret_some

-- Lean core: constructors, decide, propositional logic
attribute [wp_simp_set] Var.mk.injEq GVar.mk.injEq GAVar.mk.injEq PName.mk.injEq Except.ok.injEq
   Except.error.injEq List.cons.injEq List.length_set decide_eq_true_eq decide_eq_false_iff_not
   decide_true decide_false decide_not Bool.not_eq_true' Bool.not_eq_false' Bool.not_true
   Bool.not_false Bool.true_eq_false Bool.false_eq_true eq_self_iff_true ne_eq not_true_eq_false
   not_false_eq_true Decidable.not_not true_and and_true false_and and_false true_or or_true
   false_or or_false true_implies false_implies implies_true imp_self forall_const exists_eq exists_eq'
   exists_const exists_prop exists_and_left exists_and_right exists_eq_left exists_eq_right
   exists_eq_left' exists_eq_right' Option.some.injEq
   ite_true ite_false ite_self Int.not_le Int.not_lt Int.le_refl Int.lt_irrefl and_self or_self

-- the per-command `↔` lemmas (`wp_calc`, registered in `LHL/WP/WP.lean`)
attribute [wp_calc] WpD.skip_iff WpD.lassign_iff WpD.gassign_iff WpD.store_iff WpD.havocL_iff
   WpD.havocG_iff WpD.assert_iff WpD.assume_iff WpD.ret_iff WpD.retv_iff WpD.seq_iff WpD.ite_iff
   WpD.call_iff WpD.lcall_iff

-- `&&?`, `||?`, `!?` compared to a truth value, and their definedness: before
-- the subterms are visited
attribute [wp_simp_set ↓] Lib.evalBExpr_not_eq Lib.evalBExpr_and_eq_true
   Lib.evalBExpr_and_eq_false Lib.evalBExpr_or_eq_true Lib.evalBExpr_or_eq_false
   Lib.evalBExpr_not_defined Lib.evalBExpr_and_defined Lib.evalBExpr_or_defined

/-- The method's simp set (see above), with extra lemmas and a location;
    `wp_eval` is the same tactic. -/
syntax "wp_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

/-- Evaluation, state updates and guards: `wp_simp` (see the section
    header). -/
syntax "wp_eval" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

/-- `wp_simp` with `omega` as the side-condition discharger: an `if`
    whose condition follows linearly from the hypotheses in context (an
    array read's bounds, a divisor's sign) is resolved. -/
syntax "wp_eval_omega" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

/-- Lean's simprocs used by `wp_simp`, after the subterms. -/
def wpSimprocs : Array Lean.Name := #[
    `String.reduceEq, `reduceCtorEq, `Int.reduceAdd, `Int.reduceSub, `Int.reduceMul,
    `Int.reduceDiv, `Int.reduceMod, `Int.reduceNeg, `Int.reduceLT, `Int.reduceLE, `Int.reduceGT,
    `Int.reduceGE, `Int.reduceEq, `Int.reduceNe, `Int.reduceToNat, `Int.reducePow, `Nat.reduceAdd, `Nat.reduceSub,
    `Nat.reduceMul, `Nat.reduceLT, `Nat.reduceLeDiff, `Nat.reduceEqDiff]

/-- See `wpSimprocs`. -/
def wpPreSimprocs : Array Lean.Name := #[`reduceIte, `reduceDIte]

/-- `wp_norm_state`'s second pass: records of states back into chains of
    updates (section States). -/
def wpFoldLemmas : Array Lean.Name := #[`LHL.WP.fold_updLocal, `LHL.WP.fold_updGVar,
    `LHL.WP.fold_updArr, `LHL.WP.fold_state, `LHL.WP.fold_glob, `LHL.Lib.upd_upd_same]

/-- `wp_norm_state`'s first pass: what the values of a state need (reads
    through updates, literal names compared, literal arithmetic). -/
def wpStateLemmas : Array Lean.Name := #[`LHL.WP.updLocal_def, `LHL.WP.updGVar_def,
    `LHL.WP.updArr_def, `LHL.Lib.upd_apply, `LHL.Var.mk.injEq, `LHL.GVar.mk.injEq,
    `LHL.GAVar.mk.injEq, `String.reduceEq, `reduceIte, `ite_true, `ite_false, `Int.reduceAdd,
    `Int.reduceSub, `Int.reduceMul, `Int.reduceNeg, `Int.reduceToNat, `Nat.reduceAdd]

/-- `wp_simp`'s second pass: as `wpFoldLemmas`, only for the records that
    stand for a program state (of a `WpD` goal, of an exit, under an
    update). -/
def wpFoldInLemmas : Array Lean.Name :=
  #[`LHL.WP.fold_glob, `LHL.Lib.upd_upd_same] ++
  (#["wp", "ok", "ret", "updLocal", "updGVar", "updArr"].flatMap fun g =>
    #["updLocal", "updGVar", "updArr", "state"].map fun k =>
      Lean.Name.mkStr2 "LHL" "WP" |>.str s!"fold_{g}_{k}")

/-- The common expansion of `wp_simp`, `wp_eval` and `wp_eval_omega`
    (`omega` as discharger when the flag is given): `simp only` over
    `wp_simp_set` and the simprocs.  The names are spliced as global
    identifiers: elaborating hygienic ones costs more at every call. -/
syntax "wp_simp_core" (" omega")? (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (Lean.Parser.Tactic.location)? : tactic

open Lean in
macro_rules
  | `(tactic| wp_simp_core $[omega%$o]? $[[$xs?,*]]? $[$loc?]?) => do
      let set ← `(Lean.Parser.Tactic.simpLemma| $(mkIdent `wp_simp_set):ident)
      let post ← wpSimprocs.mapM fun n =>
        `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
      let pre ← wpPreSimprocs.mapM fun n =>
        `(Lean.Parser.Tactic.simpLemma| ↓ $(mkIdent n):ident)
      let xs := #[set] ++ pre ++ post ++ (xs?.map (·.getElems)).getD #[]
      let d ← match o with
        | some _ => some <$> `(Lean.Parser.Tactic.discharger| (disch := omega))
        | none => pure none
      let folds ← wpFoldInLemmas.mapM fun n =>
        `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
      `(tactic| (simp $[$d]? only [$xs,*] $[$loc?]?; try simp only [$folds,*] $[$loc?]?))

macro_rules
  | `(tactic| wp_simp $[[$xs?,*]]? $[$loc?]?) => `(tactic| wp_simp_core $[[$xs?,*]]? $[$loc?]?)
  | `(tactic| wp_eval $[[$xs?,*]]? $[$loc?]?) => `(tactic| wp_simp_core $[[$xs?,*]]? $[$loc?]?)
  | `(tactic| wp_eval_omega $[[$xs?,*]]? $[$loc?]?) => do
      let xs := (xs?.map (·.getElems)).getD #[]
      let xs := #[← `(Lean.Parser.Tactic.simpLemma| ite_eq_left),
        ← `(Lean.Parser.Tactic.simpLemma| ite_eq_right)] ++ xs
      `(tactic| wp_simp_core omega [$xs,*] $[$loc?]?)

/-- The finishing tactic: `wp_eval [h, …]` on the goal and on every
    hypothesis (one spelling everywhere: `σ.loc x`, `σ.glob.vars g`,
    `σ.glob.arrs a`; states and reads through updates resolved), then
    `omega`, and `grind` when `omega` fails. -/
syntax "wp_arith" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| wp_arith) => `(tactic| ((try wp_eval at *) <;> first | omega | grind))
  | `(tactic| wp_arith [$xs,*]) =>
      `(tactic| ((try wp_eval [$xs,*] at *) <;> first | omega | grind))

/-- Close `evalExpr e σ = .ok v` (`v` possibly still to be found):
    `wp_eval_omega [h, …]`, then `rfl`. -/
syntax "wp_value" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- Close `evalBExpr b σ = .ok true` (or `false`, or a definedness
    goal): `wp_eval_omega [h, …]`, then `omega`. -/
syntax "wp_guard" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| wp_value) => `(tactic| (wp_eval_omega <;> rfl))
  | `(tactic| wp_value [$xs,*]) => `(tactic| (wp_eval_omega [$xs,*] <;> rfl))
  | `(tactic| wp_guard) => `(tactic| (wp_eval_omega <;> omega))
  | `(tactic| wp_guard [$xs,*]) => `(tactic| (wp_eval_omega [$xs,*] <;> omega))

/-- Put the state of a goal `WpD F Γ c Q σ` in normal form (`wp_step`
    runs it after its step, `wp_steps` after its last one): a chain of
    `updLocal`/`updGVar`/`updArr` over the state it started from, every
    value in it reading that state (reads through the chain resolved,
    literal arithmetic done, a write right after a write to the same name
    dropped).  Nothing else of the goal changes; it never fails. -/
syntax "wp_norm_state" : tactic

open Lean in
macro_rules
  | `(tactic| wp_norm_state) => do
      let xs ← wpStateLemmas.mapM fun n =>
        `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
      let folds ← wpFoldLemmas.mapM fun n =>
        `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
      `(tactic| try (conv => arg 5; (simp only [$xs,*]); try (simp only [$folds,*])))

/-- One symbolic-execution step: see the section header. -/
syntax "wp_step" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `wp_step` as long as it applies. -/
syntax "wp_steps" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `wp_step` without `wp_norm_state` (what `wp_steps` repeats). -/
syntax "wp_step_raw" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| wp_step) => `(tactic| (wp_step_raw <;> wp_norm_state))
  | `(tactic| wp_step [$xs,*]) => `(tactic| (wp_step_raw [$xs,*] <;> wp_norm_state))

macro_rules
  | `(tactic| wp_step_raw) => `(tactic| (first
      | refine WpD.seq_assoc ?_
      | refine WpD.skip_seq ?_
      | refine WpD.lassign_seq rfl ?_
      | refine WpD.gassign_seq rfl ?_
      | refine WpD.havocL_seq fun _ => ?_
      | refine WpD.havocG_seq fun _ => ?_
      | refine WpD.assert_seq rfl ?_
      | refine WpD.assume_seq (bv := true) rfl fun _ => ?_
      | exact WpD.assume_seq (bv := false) rfl fun h => absurd h Bool.false_ne_true
      | refine WpD.ite_true_seq rfl ?_
      | refine WpD.ite_false_seq rfl ?_
      | refine WpD.skip ?_
      | refine WpD.lassign rfl ?_
      | refine WpD.gassign rfl ?_
      | refine WpD.havocL fun _ => ?_
      | refine WpD.havocG fun _ => ?_
      | refine WpD.assert rfl ?_
      | refine WpD.assume_true rfl ?_
      | exact WpD.assume_false rfl
      | refine WpD.ite_true rfl ?_
      | refine WpD.ite_false rfl ?_
      | refine WpD.ret ?_
      | refine WpD.retv rfl ?_))
  | `(tactic| wp_step_raw [$xs,*]) => `(tactic| (first
      | wp_step_raw
      | refine WpD.lassign_seq (by wp_value [$xs,*]) ?_
      | refine WpD.gassign_seq (by wp_value [$xs,*]) ?_
      | refine WpD.store_seq (by wp_value [$xs,*]) (by wp_value [$xs,*])
          (by first | omega | (wp_eval [$xs,*] <;> omega))
          (by first | omega | (wp_eval [$xs,*] <;> omega)) ?_
      | refine WpD.assert_seq (by wp_guard [$xs,*]) ?_
      | refine WpD.assume_seq (bv := true) (by wp_guard [$xs,*]) fun _ => ?_
      | exact WpD.assume_seq (bv := false) (by wp_guard [$xs,*]) fun h => absurd h Bool.false_ne_true
      | refine WpD.ite_true_seq (by wp_guard [$xs,*]) ?_
      | refine WpD.ite_false_seq (by wp_guard [$xs,*]) ?_
      | refine WpD.lassign (by wp_value [$xs,*]) ?_
      | refine WpD.gassign (by wp_value [$xs,*]) ?_
      | refine WpD.store (by wp_value [$xs,*]) (by wp_value [$xs,*])
          (by first | omega | (wp_eval [$xs,*] <;> omega))
          (by first | omega | (wp_eval [$xs,*] <;> omega)) ?_
      | refine WpD.assert (by wp_guard [$xs,*]) ?_
      | refine WpD.assume_true (by wp_guard [$xs,*]) ?_
      | exact WpD.assume_false (by wp_guard [$xs,*])
      | refine WpD.ite_true (by wp_guard [$xs,*]) ?_
      | refine WpD.ite_false (by wp_guard [$xs,*]) ?_
      | refine WpD.retv (by wp_value [$xs,*]) ?_))

/-- Symbolic execution by rewriting: `wp_simp` with the per-command `↔`
    lemmas (`simp only [wp_calc, wp_simp_set]` and the simprocs).  On a
    goal `WpD F Γ c Q σ` over loop-free code it leaves one verification
    condition; a loop stays `WpD F Γ (.whileDo b c) Q' σ'` (`wp_while`). -/
syntax "wp_vc" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

open Lean in
macro_rules
  | `(tactic| wp_vc $[[$xs?,*]]? $[$loc?]?) => do
      let xs := #[← `(Lean.Parser.Tactic.simpLemma| $(mkIdent `wp_calc):ident)] ++
        (xs?.map (·.getElems)).getD #[]
      `(tactic| wp_simp_core [$xs,*] $[$loc?]?)

/-- `wp_if` once the command is known to be an `ite` (see `wp_if`). -/
syntax "wp_if_core" ident : tactic

macro_rules
  | `(tactic| wp_if_core $h:ident) => `(tactic|
      ((first
        | refine WpD.ite_seq_cases (fun $h => ?wpThen) (fun $h => ?wpElse) ?wpGuard
        | refine WpD.ite_cases (fun $h => ?wpThen) (fun $h => ?wpElse) ?wpGuard)
       try (case' wpGuard => first | exact ⟨_, rfl⟩ | wp_eval)
       try (case' wpElse => wp_eval at $h:ident)
       try (case' wpThen => wp_eval at $h:ident)))

/-! ### Where symbolic execution stands

`wp_steps` says where it stopped when the command it stopped at is one
it could take with more facts (an assignment, a store, an assertion, an
`assume`, a `return e`): what its evaluation needs, as `wp_eval_omega`
leaves it.  `wp_while` and `wp_if` check the command they are given
and, when it is not a loop (an `ite`), say which command it is and, as
`wp_steps` does, why symbolic execution stopped there.  The loop's goals
are named by their tags (`init`, `guard`, `body`, `exit`), so loops
nest. -/

open Lean Meta Elab Tactic

/-- The arguments `F Γ c Q σ` of a goal `WpD F Γ c Q σ`. -/
def wpParts? (tgt : Lean.Expr) : MetaM (Option (Array Lean.Expr)) := do
  let tgt ← whnfR (← instantiateMVars tgt)
  return if tgt.isAppOfArity ``WpD 5 then some tgt.getAppArgs else none

/-- The first command of `c`, through sequences nested on the left: as
    written (to show it), and in weak head normal form (to read it). -/
partial def wpFirstCmd (c : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let c' ← whnf c
  if c'.isAppOfArity ``Cmd.seq 2 then wpFirstCmd c'.appFn!.appArg! else return (c, c')

/-- What the first command `head` needs to be taken from `σ`, when it is
    one `wp_step [h, …]` takes with the right facts: a proposition that
    `wp_eval_omega` reduces to the side conditions. -/
def wpObligation? (head σ : Lean.Expr) : TermElabM (Option Lean.Expr) := do
  let σS ← Term.exprToSyntax σ
  let stx? : Option Term ← match head.getAppFnArgs with
    | (``Cmd.lassign, #[_, e]) | (``Cmd.gassign, #[_, e]) | (``Cmd.retv, #[e]) => do
        let eS ← Term.exprToSyntax e
        pure (some (← `(∃ v, LHL.evalExpr $eS $σS = .ok v)))
    | (``Cmd.store, #[ga, idx, val]) => do
        let gaS ← Term.exprToSyntax ga
        let iS ← Term.exprToSyntax idx
        let vS ← Term.exprToSyntax val
        pure (some (← `(∃ i, LHL.evalExpr $iS $σS = .ok i ∧ (∃ v, LHL.evalExpr $vS $σS = .ok v) ∧
          0 ≤ i ∧ i.toNat < ((LHL.State.glob $σS).arrs $gaS).length)))
    | (``Cmd.assert, #[b]) => do
        let bS ← Term.exprToSyntax b
        pure (some (← `(LHL.evalBExpr $bS $σS = .ok true)))
    | (``Cmd.assume, #[b]) | (``Cmd.ite, #[b, _, _]) => do
        let bS ← Term.exprToSyntax b
        pure (some (← `(∃ bv, LHL.evalBExpr $bS $σS = .ok bv)))
    | _ => pure none
  match stx? with
  | some stx => return some (← Term.elabTerm stx (some (mkSort .zero)))
  | none => return none

/-- Why `head` cannot be taken from `σ`: its obligation after
    `wp_eval_omega [xs]` (in the main goal's context), or `none` when it
    has none or computation settles it.  Nothing of the proof state
    changes. -/
def wpWhyStuck? (head σ : Lean.Expr) (xs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    TacticM (Option MessageData) := withMainContext do
  let s ← saveState
  try
    let some ty ← Term.withoutErrToSorry (wpObligation? head σ) | s.restore; return none
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    let left ← try
        Tactic.run m.mvarId! (withoutRecover (evalTactic (← `(tactic| wp_eval_omega [$xs,*]))))
      catch _ => pure [m.mvarId!]
    let fmts ← left.mapM fun g => do ppExpr (← instantiateMVars (← g.getType))
    let closes ← left.allM fun g => do
      try
        let r ← Tactic.run g (withoutRecover (evalTactic (← `(tactic| wp_arith))))
        pure r.isEmpty
      catch _ => pure false
    s.restore
    let fs := Format.joinSep fmts Format.line
    if fmts.isEmpty && xs.isEmpty then return none
    return some <| if fmts.isEmpty then
        m!"its evaluation follows from the given facts by rewriting (`wp_step [h, …]`)"
      else if fmts.length == 1 && fs.pretty == "False" then m!"it faults here"
      else if closes then
        m!"its evaluation needs{indentD fs}\nwhich follows from the hypotheses (`wp_arith`) \
          but not by computation: prove it as `h`, then `wp_steps [h]`"
      else
        m!"its evaluation needs{indentD fs}\nwhich is not settled by computation{
          if xs.isEmpty then m!"" else m!" and the given facts"}: prove it as `h`, then \
          `wp_steps [h]`"
  catch _ =>
    s.restore
    return none

/-- The first command of the main goal, if it is a `WpD` goal, with its
    state. -/
def wpHead? : TacticM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := withMainContext do
  let some args ← wpParts? (← getMainTarget) | return none
  let (shown, head) ← wpFirstCmd args[2]!
  return some (shown, head, args[4]!)

/-- `tac`'s description of a goal whose first command is not the one it
    takes: the command, and why `wp_steps` stopped there. -/
def wpWrongHead (tac what : String) : TacticM MessageData := do
  match ← wpHead? with
  | none =>
      return m!"{tac}: the goal is not a `WpD` derivation:{indentExpr (← getMainTarget)}"
  | some (shown, head, σ) =>
      let why ← wpWhyStuck? head σ #[]
      return m!"{tac}: the first command of the goal is{indentExpr shown}\nnot {what}" ++
        (match why with
         | some w => m!"; symbolic execution (`wp_steps`) stops there: {w}"
         | none => m!"") ++ m!"\nStep to it first (`wp_steps`, `wp_step [h, …]`, `wp_if`)."

/-- Regroup `(c₁ ;; c₂) ;; c₃` to the right until the goal's command does
    not start with a sequence. -/
def wpRegroup : TacticM Unit := do
  for _ in [0:64] do
    let some args ← withMainContext (wpParts? (← getMainTarget)) | return
    let c ← whnf args[2]!
    unless c.isAppOfArity ``Cmd.seq 2 && (← whnf c.appFn!.appArg!).isAppOfArity ``Cmd.seq 2 do
      return
    evalTactic (← `(tactic| refine LHL.WP.WpD.seq_assoc ?_))

/-- Apply `rule I ?_ ?_ ?_ ?_` (the first of `rules` that applies) and tag
    the four new goals `init`, `guard`, `body`, `exit`. -/
def wpLoopRule (tac : String) (rules : Array Ident) (I : Term) : TacticM Unit := do
  wpRegroup
  let isLoop ← match ← wpHead? with
    | some (_, head, _) => pure (head.isAppOfArity ``Cmd.whileDo 2)
    | none => pure false
  unless isLoop do throwError (← wpWrongHead tac "a loop (`WHILE`)")
  let before := (← getGoals).length
  let rec go (i : Nat) : TacticM Unit := do
    if h : i < rules.size then
      try evalTactic (← `(tactic| refine $(rules[i]) $I ?_ ?_ ?_ ?_))
      catch e => if i + 1 < rules.size then go (i + 1) else throw e
  go 0
  let gs ← getGoals
  let n := gs.length + 1 - before
  for g in gs.take n, t in [`init, `guard, `body, `exit] do
    g.setTag t

set_option linter.unusedVariables false in
/-- `wp_while I`: the invariant rule on a goal whose command is a loop, or
    a loop heading a sequence (`WpD.while_seq`).  Goals, in order:
    `init` (`I σ`), `guard` (the guard evaluates under `I`), `body` (the
    body from `I` and a true guard back into `onOk I Q`) and `exit` (a
    false guard under `I` gives `Q`, or the rest of the sequence).  The
    goals are tagged `init`, `guard`, `body`, `exit` (`case body => …`);
    a loop nested in a body takes its own. -/
elab "wp_while " I:term : tactic =>
  wpLoopRule "wp_while" #[mkIdent ``WpD.while_seq, mkIdent ``WpD.whileDo'] I

/-- `wp_while_framed I`: as `wp_while`, through `WpD.whileInv_framed` /
    `WpD.while_seq_framed`: `guard`, `body` and `exit` also receive
    `Agree c σ τ` (what the body never writes is as at loop entry). -/
elab "wp_while_framed " I:term : tactic =>
  wpLoopRule "wp_while_framed"
    #[mkIdent ``WpD.while_seq_framed, mkIdent ``WpD.whileInv_framed] I

/-- The call rules tried by `wp_call`, most specific first. -/
def wpCallRules : Array Lean.Name := #[``WpD.lcall_returning, ``WpD.call_returning,
  ``WpD.call_void, ``WpD.lcall_returning_framed, ``WpD.call_returning_framed,
  ``WpD.call_void_framed, ``WpD.lcall_framed, ``WpD.call_framed, ``WpD.lcall_spec,
  ``WpD.call_spec]

/-- `wp_call`: a call (`call p(args)` or `x := p(args)`), alone or heading
    a sequence, through a table `specContracts F specs`: the contract by
    `rfl` (`returning`, `void`, either one framed, `Contract.framed`, or
    any `Contract`),
    the callee by `rfl`,
    the argument values by `wp_value` (else `rfl`), the arity by `rfl`.
    Goals left: `pre` (the precondition on the caller's globals and the
    argument values) and `post` (the continuation, for every value and
    final globals the contract admits), the precondition of a
    `returning`/`void`/`framed` contract and the contract's `match` on
    the call's initial state reduced; `ha`/`hlen` too when the arguments do
    not evaluate without hypotheses.  The goals are tagged (`case post =>
    …`); a call in a continuation takes its own. -/
elab "wp_call" : tactic => do
  wpRegroup
  let isCall ← match ← wpHead? with
    | some (_, head, _) => pure (head.isAppOfArity ``Cmd.call 2 || head.isAppOfArity ``Cmd.lcall 3)
    | none => pure false
  unless isCall do throwError (← wpWrongHead "wp_call" "a call")
  if let some args ← withMainContext (wpParts? (← getMainTarget)) then
    if (← whnf args[2]!).isAppOfArity ``Cmd.seq 2 then
      evalTactic (← `(tactic| refine LHL.WP.WpD.seq_wp ?_))
  let k := ((← mkFreshId).components.getLast?.map (·.toString (escape := false))).getD "0"
  let tags := #[`vs, `ha, `hlen, `pre, `post]
  let hole (t : Lean.Name) : Lean.Name := Lean.Name.mkSimple s!"wp_call_{t}_{k}"
  let [vs, ha, hlen, pre, post] := tags.toList.map fun t => mkIdent (hole t) | unreachable!
  let rec go (i : Nat) : TacticM Unit := do
    if h : i < wpCallRules.size then
      let r := mkIdent wpCallRules[i]
      try evalTactic (← `(tactic| refine $r (vs := ?$vs) rfl ?$ha rfl ?$hlen ?$pre ?$post))
      catch e => if i + 1 < wpCallRules.size then go (i + 1) else throw e
  go 0
  for g in ← getGoals do
    for t in tags do
      if (← g.getTag) == hole t then g.setTag t
  evalTactic (← `(tactic| (
    try (case ha => first | wp_value | rfl)
    try (case hlen => rfl)
    try (case' pre => simp only [LHL.WP.returning_pre, LHL.WP.void_pre, LHL.Contract.framed_pre])
    try (case' post => simp only [LHL.WP.onOk_ok]))))

/-- Case on an `ite`'s guard: see the section header. -/
syntax "wp_if" (ppSpace colGt ident)? : tactic

elab_rules : tactic
  | `(tactic| wp_if $[$h?:ident]?) => do
      wpRegroup
      let isIte ← match ← wpHead? with
        | some (_, head, _) => pure (head.isAppOfArity ``Cmd.ite 3)
        | none => pure false
      unless isIte do throwError (← wpWrongHead "wp_if" "an `IF`/`WHEN`")
      let h := h?.getD (mkIdent `hguard)
      evalTactic (← `(tactic| wp_if_core $h))

elab_rules : tactic
  | `(tactic| wp_steps $[[$xs?,*]]?) => do
      let xs := (xs?.map (·.getElems)).getD #[]
      if xs.isEmpty then evalTactic (← `(tactic| repeat wp_step_raw))
      else evalTactic (← `(tactic| repeat wp_step_raw [$xs,*]))
      evalTactic (← `(tactic| wp_norm_state))
      let some (shown, head, σ) ← wpHead? | return
      unless head.isAppOf ``Cmd.lassign || head.isAppOf ``Cmd.gassign ||
          head.isAppOf ``Cmd.store || head.isAppOf ``Cmd.assert ||
          head.isAppOf ``Cmd.assume || head.isAppOf ``Cmd.retv do return
      let some why ← wpWhyStuck? head σ xs | return
      logInfo m!"wp_steps stopped at{indentExpr shown}\n{why}"

end LHL.WP
