/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.Safety

/-!
# Safety reflection through a semantics that is determinate modulo pure steps

CompCert turns a forward simulation into a backward one when the target
semantics is determinate.  Csem is not determinate, even for programs accepted
by `VerifierWF`: `*p + *q` has two distinct silent successors.  This module
replaces determinacy by the weaker property that such programs do satisfy:

* two distinct transitions from the same state are either both *pure* (silent,
  well-founded, and locally confluent, with stuckness absorbing the other
  branch) or both *impure* (the same head redex resolved by the environment);
* a strategy transition expands to `P* · h · P*` in the nondeterministic
  semantics, and the strategy can resolve an impure head `h` in any way the
  nondeterministic semantics can.

Under these hypotheses safety of the strategy reflects to safety of the
nondeterministic semantics.  The development is language-independent; the
C instantiation supplies the local lemmas.
-/

namespace SafeCompCert
namespace ConfluentReflection

open CompCert
open CompCert.Smallstep

universe u

/-- Reflexive-transitive closure of the pure relation. -/
inductive PStar {σ : Type u} (P : σ → σ → Prop) : σ → σ → Prop where
  | refl (s : σ) : PStar P s s
  | step {s₁ s₂ s₃ : σ} : P s₁ s₂ → PStar P s₂ s₃ → PStar P s₁ s₃

/-- Two pure successors of the same state can be closed in at most one pure
step on each side, or one of them is stuck and absorbs the other. -/
def Join (S : Semantics.{u}) (P : S.State → S.State → Prop)
    (s₁ s₂ : S.State) : Prop :=
  (∃ s₃, P s₁ s₃ ∧ P s₂ s₃) ∨
    (Safety.Stuck S s₁ ∧ P s₂ s₁) ∨
    (Safety.Stuck S s₂ ∧ P s₁ s₂)

/-- The strategy semantics, sharing the state space of `S`. -/
def strategy (S : Semantics.{u}) (stepT : S.State → Trace → S.State → Prop)
    (initT : S.State → Prop) (finalT : S.State → I32 → Prop) : Semantics.{u} where
  State := S.State
  step := stepT
  initialState := initT
  finalState := finalT

/-- `s` reaches a stuck state in exactly `n` transitions. -/
def BadN (S : Semantics.{u}) (n : Nat) (s : S.State) : Prop :=
  ∃ t u, StarN S.step n s t u ∧ Safety.Stuck S u

theorem badN_zero_of_stuck {S : Semantics.{u}} {s : S.State}
    (h : Safety.Stuck S s) : BadN S 0 s :=
  ⟨[], s, .zero s, h⟩

theorem badN_succ {S : Semantics.{u}} {s s' : S.State} {t : Trace} {n : Nat}
    (hstep : S.step s t s') (h : BadN S n s') : BadN S (n + 1) s := by
  obtain ⟨t', u, hsteps, hstuck⟩ := h
  exact ⟨t ++ t', u, .succ hstep hsteps, hstuck⟩

/-- Every strategy state reachable from `q` can make progress. -/
def TOK (S : Semantics.{u}) (stepT : S.State → Trace → S.State → Prop)
    (initT : S.State → Prop) (finalT : S.State → I32 → Prop) (q : S.State) : Prop :=
  ∀ t q', Star stepT q t q' → Safety.Progress (strategy S stepT initT finalT) q'

/-- Hypotheses of the reflection theorem.  `Inv` is a runtime invariant of the
nondeterministic semantics; every other obligation is only required on
states satisfying it. -/
structure Hyps (S : Semantics.{u}) (stepT : S.State → Trace → S.State → Prop)
    (initT : S.State → Prop) (finalT : S.State → I32 → Prop) where
  Inv : S.State → Prop
  P : S.State → S.State → Prop
  rank : S.State → Nat
  inv_init : ∀ s, S.initialState s → Inv s
  inv_step : ∀ s t s', Inv s → S.step s t s' → Inv s'
  init_T : ∀ s, S.initialState s → initT s
  final_T : ∀ s r, Inv s → finalT s r → S.finalState s r
  final_nostep : ∀ s r, Inv s → S.finalState s r → S.Nostep s
  p_step : ∀ s s', Inv s → P s s' → S.step s [] s'
  p_rank : ∀ s s', Inv s → P s s' → rank s' < rank s
  local_conf : ∀ s t₁ s₁ t₂ s₂, Inv s →
    S.step s t₁ s₁ → S.step s t₂ s₂ →
      (t₁ = t₂ ∧ s₁ = s₂) ∨
      (P s s₁ ∧ P s s₂ ∧ Join S P s₁ s₂) ∨
      (¬ P s s₁ ∧ ¬ P s s₂)
  t_shape : ∀ q t q', Inv q → stepT q t q' →
    ∃ v w, PStar P q v ∧ S.step v t w ∧ PStar P w q' ∧
      ∀ t₁ u₁, S.step v t₁ u₁ → ¬ P v u₁ →
        ∃ q'', stepT q t₁ q'' ∧ PStar P u₁ q''

namespace Hyps

variable {S : Semantics.{u}} {stepT : S.State → Trace → S.State → Prop}
  {initT : S.State → Prop} {finalT : S.State → I32 → Prop}
  (H : Hyps S stepT initT finalT)

theorem pstar_inv {s s' : S.State} (hs : H.Inv s) (h : PStar H.P s s') :
    H.Inv s' := by
  induction h with
  | refl => exact hs
  | step hp _ ih => exact ih (H.inv_step _ _ _ hs (H.p_step _ _ hs hp))

theorem pstar_rank {s s' : S.State} (hs : H.Inv s) (h : PStar H.P s s') :
    H.rank s' ≤ H.rank s := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hp _ ih =>
      have hlt := H.p_rank _ _ hs hp
      have := ih (H.inv_step _ _ _ hs (H.p_step _ _ hs hp))
      omega

/-- Strip lemma: a pure transition preserves the ability to reach a stuck
state, without lengthening the witness. -/
theorem strip {n : Nat} :
    ∀ {s s' : S.State}, H.Inv s → H.P s s' → BadN S n s →
      ∃ m, m ≤ n ∧ BadN S m s' := by
  induction n with
  | zero =>
      intro s s' hs hp hbad
      obtain ⟨t, u, hsteps, hstuck⟩ := hbad
      cases hsteps
      exact absurd (H.p_step _ _ hs hp) (hstuck.1 _ _)
  | succ n ih =>
      intro s s' hs hp hbad
      obtain ⟨t, u, hsteps, hstuck⟩ := hbad
      obtain ⟨u₁, t₁, t₂, hfirst, hrest, _⟩ := StarN.succ_inv hsteps
      have hu₁ : H.Inv u₁ := H.inv_step _ _ _ hs hfirst
      rcases H.local_conf _ _ _ _ _ hs hfirst (H.p_step _ _ hs hp) with
        ⟨_, rfl⟩ | ⟨_, _, hjoin⟩ | ⟨_, hnp⟩
      · exact ⟨n, Nat.le_succ n, t₂, u, hrest, hstuck⟩
      · rcases hjoin with ⟨s₃, hp₁, hp₂⟩ | ⟨hstuck₁, hp₂⟩ | ⟨hstuck₂, _⟩
        · obtain ⟨m, hm, hbad₃⟩ := ih hu₁ hp₁ ⟨t₂, u, hrest, hstuck⟩
          have hs' : H.Inv s' := H.inv_step _ _ _ hs (H.p_step _ _ hs hp)
          exact ⟨m + 1, by omega, badN_succ (H.p_step _ _ hs' hp₂) hbad₃⟩
        · have hs' : H.Inv s' := H.inv_step _ _ _ hs (H.p_step _ _ hs hp)
          exact ⟨1, by omega,
            badN_succ (H.p_step _ _ hs' hp₂) (badN_zero_of_stuck hstuck₁)⟩
        · exact ⟨0, Nat.zero_le _, badN_zero_of_stuck hstuck₂⟩
      · exact absurd hp hnp

theorem strip_star {s s' : S.State} (hs : H.Inv s) (h : PStar H.P s s') :
    ∀ {n}, BadN S n s → ∃ m, m ≤ n ∧ BadN S m s' := by
  induction h with
  | refl => intro n hbad; exact ⟨n, Nat.le_refl n, hbad⟩
  | step hp _ ih =>
      intro n hbad
      obtain ⟨m, hm, hbad'⟩ := H.strip hs hp hbad
      obtain ⟨k, hk, hbad''⟩ :=
        ih (H.inv_step _ _ _ hs (H.p_step _ _ hs hp)) hbad'
      exact ⟨k, by omega, hbad''⟩

theorem tok_step {q q' : S.State} {t : Trace} (h : TOK S stepT initT finalT q)
    (hstep : stepT q t q') : TOK S stepT initT finalT q' :=
  fun t' q'' hsteps => h (t ++ t') q'' (Star.step hstep hsteps)

theorem inv_stepT {q q' : S.State} {t : Trace} (hq : H.Inv q)
    (hstep : stepT q t q') : H.Inv q' := by
  obtain ⟨v, w, hv, hw, hq', _⟩ := H.t_shape _ _ _ hq hstep
  exact H.pstar_inv (H.inv_step _ _ _ (H.pstar_inv hq hv) hw) hq'

/-- Core argument: lexicographic induction on the length of the stuck witness
and on the pure rank of the current strategy state. -/
theorem no_bad (n : Nat) :
    ∀ q, TOK S stepT initT finalT q → H.Inv q → ∀ m, m ≤ n → BadN S m q → False := by
  induction n using Nat.strongRecOn with
  | _ n outer =>
  suffices ∀ k q, H.rank q = k → TOK S stepT initT finalT q → H.Inv q →
      ∀ m, m ≤ n → BadN S m q → False from
    fun q => this _ q rfl
  intro k
  induction k using Nat.strongRecOn with
  | _ k inner =>
  intro q hrank htok hq m hm hbad
  rcases htok [] q (Star.refl q) with ⟨r, hfinal⟩ | ⟨t, q', hstepT⟩
  · have hnostep := H.final_nostep _ _ hq (H.final_T _ _ hq hfinal)
    obtain ⟨t, u, hsteps, hstuck⟩ := hbad
    cases hsteps with
    | zero => exact hstuck.2 r (H.final_T _ _ hq hfinal)
    | succ hs _ => exact hnostep _ _ hs
  · have htok' := tok_step htok hstepT
    have hq' := H.inv_stepT hq hstepT
    obtain ⟨v, w, hv, hw, hwq, hmirror⟩ := H.t_shape _ _ _ hq hstepT
    have hvinv := H.pstar_inv hq hv
    have hwinv := H.inv_step _ _ _ hvinv hw
    have hrv := H.pstar_rank hq hv
    obtain ⟨m₁, hm₁, hbadv⟩ := H.strip_star hq hv hbad
    obtain ⟨t', u, hsteps, hstuck⟩ := hbadv
    cases m₁ with
    | zero =>
        cases hsteps
        exact hstuck.1 _ _ hw
    | succ m₂ =>
        obtain ⟨u₁, t₁, t₂, hfirst, hrest, _⟩ := StarN.succ_inv hsteps
        have hbadu₁ : BadN S m₂ u₁ := ⟨t₂, u, hrest, hstuck⟩
        have hu₁ : H.Inv u₁ := H.inv_step _ _ _ hvinv hfirst
        rcases H.local_conf _ _ _ _ _ hvinv hw hfirst with
          ⟨_, rfl⟩ | ⟨hpw, _, hjoin⟩ | ⟨_, hnp⟩
        · obtain ⟨m₃, hm₃, hbad'⟩ := H.strip_star hwinv hwq hbadu₁
          exact outer m₃ (by omega) q' htok' hq' m₃ (Nat.le_refl _) hbad'
        · have hbadw : ∃ m', m' ≤ m₂ + 1 ∧ BadN S m' w := by
            rcases hjoin with ⟨s₃, hp₁, hp₂⟩ | ⟨hstuckw, _⟩ | ⟨hstuck₁, hp₁⟩
            · obtain ⟨m₄, hm₄, hbad₃⟩ := H.strip hu₁ hp₂ hbadu₁
              exact ⟨m₄ + 1, by omega,
                badN_succ (H.p_step _ _ hwinv hp₁) hbad₃⟩
            · exact ⟨0, Nat.zero_le _, badN_zero_of_stuck hstuckw⟩
            · exact ⟨1, by omega,
                badN_succ (H.p_step _ _ hwinv hp₁)
                  (badN_zero_of_stuck hstuck₁)⟩
          obtain ⟨m', hm', hbadw'⟩ := hbadw
          obtain ⟨m₅, hm₅, hbad'⟩ := H.strip_star hwinv hwq hbadw'
          have hrw := H.p_rank _ _ hvinv hpw
          have hrq' := H.pstar_rank hwinv hwq
          exact inner (H.rank q') (by omega) q' rfl htok' hq' m₅ (by omega) hbad'
        · obtain ⟨q'', hstepT'', hu₁q''⟩ := hmirror _ _ hfirst hnp
          obtain ⟨m₆, hm₆, hbad'⟩ := H.strip_star hu₁ hu₁q'' hbadu₁
          exact outer m₆ (by omega) q'' (tok_step htok hstepT'')
            (H.inv_stepT hq hstepT'') m₆ (Nat.le_refl _) hbad'

include H in
/-- Safety reflection: whole-program safety of the strategy implies
whole-program safety of the nondeterministic semantics. -/
theorem safe_reflect
    (hT : Safety.ProgramSafe (strategy S stepT initT finalT)) :
    Safety.ProgramSafe S := by
  rw [Safety.programSafe_iff_no_reachable_stuck]
  rintro u ⟨i, t, hinit, hsteps⟩ hstuck
  obtain ⟨n, hn⟩ := StarN.exists_of_star hsteps
  have htok : TOK S stepT initT finalT i := by
    intro t' q' hsteps'
    exact (Safety.safeAlong_iff_reachable_progress (strategy S stepT initT finalT) i).mp
      (hT i (H.init_T i hinit)) t' q' hsteps'
  exact H.no_bad n i htok (H.inv_init i hinit) n (Nat.le_refl n) ⟨t, u, hn, hstuck⟩

end Hyps

end ConfluentReflection
end SafeCompCert
