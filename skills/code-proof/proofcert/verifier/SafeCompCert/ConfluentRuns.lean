/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.ConfluentReflection
import SafeCompCert.CallRun

/-!
# Outcome reflection through a semantics confluent modulo pure steps

`ConfluentReflection` / `ConfluentReflectionR2Spike` reflect *safety* from a
strategy semantics to a nondeterministic one.  This module reflects
*terminating runs with their outcome*: every run of the nondeterministic
semantics from an invariant state to a terminal state `f` (a state without
successors, e.g. a return to `Kstop`) is matched by a run of the strategy
from the same state, with **the same trace and the same final state**.

The hypotheses (`RHyps`) are the run counterparts of `Hyps2`:

* `p_conf`: two pure successors are equal or join (`JoinD`, with "dead"
  instead of "stuck": a dead state has no successor);
* `mixed_good` / `postpone_good`: run versions of `mixed_strip` / `postpone`,
  which keep the trace and the end state (derived from a debt interface,
  `DebtRuns`, exactly as in the safety package);
* `mixed_live`: next to an impure step, a pure successor is not dead (so a
  pure step into a dead state is never "cured" by an effect);
* `progressT`: an invariant, non-terminal state from which the
  nondeterministic semantics reaches a terminal state can make a strategy
  step (in the safety package this came for free from strategy safety);
* `t_shape`: the strategy step decomposes as `P* · h · P*` and mirrors every
  impure step of its head (unchanged).

`good_reflect` is the main theorem; `runUntil_reflect` restates it for
`CallRun.RunUntil` when the stop predicate is the terminal predicate.

The key extra ingredient w.r.t. safety is `no_doom`: a state with a pure step
into a dead state reaches no terminal state.  It lets the stuck-absorbing
cases of `JoinD` be discharged (a terminating run never meets a stuck redex,
and stuck redexes are never cured by other steps).
-/

namespace SafeCompCert
namespace ConfluentRuns

open CompCert
open CompCert.Smallstep
open ConfluentReflection (PStar)

universe u

section Defs

variable {σ : Type u}

/-- `s` reaches the terminal state `f` in exactly `n` transitions, with
trace `t`. -/
def GoodN (step : σ → Trace → σ → Prop) (Fin : σ → Prop) (n : Nat) (s : σ) (t : Trace)
    (f : σ) : Prop :=
  StarN step n s t f ∧ Fin f

/-- A state without successor. -/
def Dead (step : σ → Trace → σ → Prop) (s : σ) : Prop :=
  ∀ t s', ¬ step s t s'

/-- Join of two pure successors, with "dead" in place of "stuck". -/
def JoinD (step : σ → Trace → σ → Prop) (P : σ → σ → Prop) (s₁ s₂ : σ) : Prop :=
  (∃ s₃, P s₁ s₃ ∧ P s₂ s₃) ∨ (Dead step s₁ ∧ P s₂ s₁) ∨ (Dead step s₂ ∧ P s₁ s₂)

end Defs

/-- Hypotheses of the outcome-reflection theorem. -/
structure RHyps {σ : Type u} (step stepT : σ → Trace → σ → Prop) (Fin : σ → Prop) where
  Inv : σ → Prop
  P : σ → σ → Prop
  rank : σ → Nat
  inv_step : ∀ s t s', Inv s → step s t s' → Inv s'
  fin_nostep : ∀ s t s', Fin s → ¬ step s t s'
  p_not_fin : ∀ s s', P s s' → ¬ Fin s'
  p_step : ∀ s s', Inv s → P s s' → step s [] s'
  p_trace : ∀ s t s', Inv s → P s s' → step s t s' → t = []
  p_rank : ∀ s s', Inv s → P s s' → rank s' < rank s
  p_conf : ∀ s s₁ s₂, Inv s → P s s₁ → P s s₂ → s₁ = s₂ ∨ JoinD step P s₁ s₂
  mixed_live : ∀ s s₁ t s₂, Inv s → P s s₁ → step s t s₂ → ¬ P s s₂ →
    ∃ t' s₃, step s₁ t' s₃
  mixed_good : ∀ s s₁ t s₂ n t' f, Inv s → P s s₁ → step s t s₂ → ¬ P s s₂ →
    GoodN step Fin n s₂ t' f → ∃ m, m ≤ n + 1 ∧ GoodN step Fin m s₁ (t ++ t') f
  postpone_good : ∀ v t w u₁ n t' f, Inv v → step v t w → ¬ P v w → P v u₁ →
    GoodN step Fin n u₁ t' f →
    ∃ t₀ t₁ w₀ m, t' = t₀ ++ t₁ ∧ step v t₀ w₀ ∧ ¬ P v w₀ ∧ m ≤ n ∧
      GoodN step Fin m w₀ t₁ f
  progressT : ∀ q n t f, Inv q → ¬ Fin q → GoodN step Fin n q t f → ∃ t' q', stepT q t' q'
  t_shape : ∀ q t q', Inv q → stepT q t q' →
    ∃ v w, PStar P q v ∧ step v t w ∧ PStar P w q' ∧
      ∀ t₁ u₁, step v t₁ u₁ → ¬ P v u₁ →
        ∃ q'', stepT q t₁ q'' ∧ PStar P u₁ q''

namespace GoodN

variable {σ : Type u} {step : σ → Trace → σ → Prop} {Fin : σ → Prop}

theorem succ {n : Nat} {s s' f : σ} {t t' : Trace} (hs : step s t s')
    (h : GoodN step Fin n s' t' f) : GoodN step Fin (n + 1) s (t ++ t') f :=
  ⟨.succ hs h.1, h.2⟩

theorem succ_inv {n : Nat} {s f : σ} {t : Trace} (h : GoodN step Fin (n + 1) s t f) :
    ∃ s₁ t₁ t₂, step s t₁ s₁ ∧ GoodN step Fin n s₁ t₂ f ∧ t = t₁ ++ t₂ := by
  obtain ⟨s₁, t₁, t₂, h1, h2, h3⟩ := StarN.succ_inv h.1
  exact ⟨s₁, t₁, t₂, h1, ⟨h2, h.2⟩, h3⟩

theorem zero_inv {s f : σ} {t : Trace} (h : GoodN step Fin 0 s t f) :
    s = f ∧ t = [] ∧ Fin f := by
  obtain ⟨h1, h2⟩ := h
  cases h1
  exact ⟨rfl, rfl, h2⟩

/-- A state reaching a terminal state is terminal itself or has a step. -/
theorem live {n : Nat} {s f : σ} {t : Trace} (h : GoodN step Fin n s t f) :
    Fin s ∨ ∃ t' s', step s t' s' := by
  cases n with
  | zero => obtain ⟨rfl, -, hf⟩ := zero_inv h; exact Or.inl hf
  | succ n =>
      obtain ⟨s₁, t₁, -, h1, -, -⟩ := succ_inv h
      exact Or.inr ⟨t₁, s₁, h1⟩

end GoodN

namespace RHyps

variable {σ : Type u} {step stepT : σ → Trace → σ → Prop} {Fin : σ → Prop}
  (H : RHyps step stepT Fin)

theorem pstar_inv {s s' : σ} (hs : H.Inv s) (h : PStar H.P s s') : H.Inv s' := by
  induction h with
  | refl => exact hs
  | step hp _ ih => exact ih (H.inv_step _ _ _ hs (H.p_step _ _ hs hp))

theorem pstar_rank {s s' : σ} (hs : H.Inv s) (h : PStar H.P s s') : H.rank s' ≤ H.rank s := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hp _ ih =>
      have hlt := H.p_rank _ _ hs hp
      have := ih (H.inv_step _ _ _ hs (H.p_step _ _ hs hp))
      omega

/-- A pure successor that reaches a terminal state is not dead (pure
successors are never terminal). -/
theorem good_not_dead_target {n : Nat} {s s' f : σ} {t : Trace} (hp : H.P s' s)
    (hd : Dead step s) (h : GoodN step Fin n s t f) : False := by
  rcases h.live with hf | ⟨t', s'', hs⟩
  · exact H.p_not_fin _ _ hp hf
  · exact hd _ _ hs

/-- **No doom.**  A state with a pure step into a dead state reaches no
terminal state: stuck redexes are never cured. -/
theorem no_doom (n : Nat) :
    ∀ {x y f : σ} {t : Trace}, H.Inv x → H.P x y → Dead step y →
      GoodN step Fin n x t f → False := by
  induction n with
  | zero =>
      intro x y f t hx hp _ h
      obtain ⟨rfl, -, hf⟩ := h.zero_inv
      exact H.fin_nostep _ _ _ hf (H.p_step _ _ hx hp)
  | succ n ih =>
      intro x y f t hx hp hd h
      obtain ⟨x₁, t₁, t₂, h1, h2, -⟩ := h.succ_inv
      have hx₁ := H.inv_step _ _ _ hx h1
      have hy := H.inv_step _ _ _ hx (H.p_step _ _ hx hp)
      by_cases hp₁ : H.P x x₁
      · rcases H.p_conf _ _ _ hx hp hp₁ with rfl | hj
        · exact H.good_not_dead_target hp hd h2
        · rcases hj with ⟨s₃, hy₃, -⟩ | ⟨-, hp'⟩ | ⟨-, hp'⟩
          · exact hd _ _ (H.p_step _ _ hy hy₃)
          · exact ih hx₁ hp' hd h2
          · exact hd _ _ (H.p_step _ _ hy hp')
      · obtain ⟨t', s₃, hs₃⟩ := H.mixed_live _ _ _ _ hx hp h1 hp₁
        exact hd _ _ hs₃

/-- **Strip.**  A pure step keeps a terminating run (same trace, same end),
without lengthening it. -/
theorem strip (n : Nat) :
    ∀ {s s' f : σ} {t : Trace}, H.Inv s → H.P s s' → GoodN step Fin n s t f →
      ∃ m, m ≤ n ∧ GoodN step Fin m s' t f := by
  induction n with
  | zero =>
      intro s s' f t hs hp h
      obtain ⟨rfl, -, hf⟩ := h.zero_inv
      exact (H.fin_nostep _ _ _ hf (H.p_step _ _ hs hp)).elim
  | succ n ih =>
      intro s s' f t hs hp h
      obtain ⟨u₁, t₁, t₂, h1, h2, rfl⟩ := h.succ_inv
      have hu₁ := H.inv_step _ _ _ hs h1
      by_cases hpu : H.P s u₁
      · have ht₁ := H.p_trace _ _ _ hs hpu h1
        subst ht₁
        rcases H.p_conf _ _ _ hs hpu hp with rfl | hj
        · exact ⟨n, Nat.le_succ n, h2⟩
        · rcases hj with ⟨s₃, hp₁, hp₂⟩ | ⟨hd, hp'⟩ | ⟨hd, hp'⟩
          · obtain ⟨m, hm, h3⟩ := ih hu₁ hp₁ h2
            have hs' := H.inv_step _ _ _ hs (H.p_step _ _ hs hp)
            exact ⟨m + 1, by omega, by simpa using h3.succ (H.p_step _ _ hs' hp₂)⟩
          · exact (H.good_not_dead_target hp' hd h2).elim
          · exact (H.no_doom n hu₁ hp' hd h2).elim
      · exact H.mixed_good _ _ _ _ _ _ _ hs hp h1 hpu h2

theorem strip_star {s s' : σ} (hs : H.Inv s) (h : PStar H.P s s') :
    ∀ {n f t}, GoodN step Fin n s t f → ∃ m, m ≤ n ∧ GoodN step Fin m s' t f := by
  induction h with
  | refl => intro n f t h; exact ⟨n, Nat.le_refl n, h⟩
  | step hp _ ih =>
      intro n f t h
      obtain ⟨m, hm, h'⟩ := H.strip _ hs hp h
      obtain ⟨k, hk, h''⟩ := ih (H.inv_step _ _ _ hs (H.p_step _ _ hs hp)) h'
      exact ⟨k, by omega, h''⟩

theorem inv_stepT {q q' : σ} {t : Trace} (hq : H.Inv q) (hstep : stepT q t q') : H.Inv q' := by
  obtain ⟨v, w, hv, hw, hq', _⟩ := H.t_shape _ _ _ hq hstep
  exact H.pstar_inv (H.inv_step _ _ _ (H.pstar_inv hq hv) hw) hq'

/-- **Core argument**: lexicographic induction on the length of the
terminating run and on the pure rank of the current state. -/
theorem reflect (n : Nat) :
    ∀ q t f, H.Inv q → ∀ m, m ≤ n → GoodN step Fin m q t f → Star stepT q t f := by
  induction n using Nat.strongRecOn with
  | _ n outer =>
  suffices ∀ k q t f, H.rank q = k → H.Inv q → ∀ m, m ≤ n → GoodN step Fin m q t f →
      Star stepT q t f from
    fun q t f => this _ q t f rfl
  intro k
  induction k using Nat.strongRecOn with
  | _ k inner =>
  intro q t f hrank hq m hm hgood
  by_cases hfin : Fin q
  · cases m with
    | zero =>
        obtain ⟨rfl, rfl, -⟩ := hgood.zero_inv
        exact .refl _
    | succ m =>
        obtain ⟨_, _, _, h1, -, -⟩ := hgood.succ_inv
        exact (H.fin_nostep _ _ _ hfin h1).elim
  obtain ⟨tq, q', hstepT⟩ := H.progressT _ _ _ _ hq hfin hgood
  obtain ⟨v, w, hv, hw, hwq, hmirror⟩ := H.t_shape _ _ _ hq hstepT
  have hvinv := H.pstar_inv hq hv
  have hwinv := H.inv_step _ _ _ hvinv hw
  have hrv := H.pstar_rank hq hv
  obtain ⟨m₁, hm₁, hgv⟩ := H.strip_star hq hv hgood
  cases m₁ with
  | zero =>
      obtain ⟨rfl, -, hf⟩ := hgv.zero_inv
      exact (H.fin_nostep _ _ _ hf hw).elim
  | succ m₂ =>
      obtain ⟨u₁, t₁, t₂, hfirst, hgu₁, rfl⟩ := hgv.succ_inv
      have hu₁ : H.Inv u₁ := H.inv_step _ _ _ hvinv hfirst
      -- the mirror closes any impure step from `v` with a terminating
      -- suffix of length `≤ m₂`
      have close_impure : ∀ t₀ u₀ m₀ t'', step v t₀ u₀ → ¬ H.P v u₀ → m₀ ≤ m₂ →
          GoodN step Fin m₀ u₀ t'' f → Star stepT q (t₀ ++ t'') f := by
        intro t₀ u₀ m₀ t'' hstep₀ hnp₀ hm₀ hg₀
        obtain ⟨q'', hstepT'', hu₀q''⟩ := hmirror _ _ hstep₀ hnp₀
        obtain ⟨m₆, hm₆, hg'⟩ := H.strip_star (H.inv_step _ _ _ hvinv hstep₀) hu₀q'' hg₀
        exact .step hstepT''
          (outer m₆ (by omega) q'' t'' f (H.inv_stepT hq hstepT'') m₆ (Nat.le_refl _) hg')
      by_cases hpu : H.P v u₁
      · have ht₁ := H.p_trace _ _ _ hvinv hpu hfirst
        subst ht₁
        by_cases hpw : H.P v w
        · have htq := H.p_trace _ _ _ hvinv hpw hw
          subst htq
          rcases H.p_conf _ _ _ hvinv hpw hpu with rfl | hj
          · obtain ⟨m₃, hm₃, hg'⟩ := H.strip_star hwinv hwq hgu₁
            exact .step hstepT
              (outer m₃ (by omega) q' t₂ f (H.inv_stepT hq hstepT) m₃ (Nat.le_refl _) hg')
          · rcases hj with ⟨s₃, hp₁, hp₂⟩ | ⟨hd, hp'⟩ | ⟨hd, hp'⟩
            · obtain ⟨m₄, hm₄, hg₃⟩ := H.strip _ hu₁ hp₂ hgu₁
              have hgw : GoodN step Fin (m₄ + 1) w t₂ f := by
                simpa using hg₃.succ (H.p_step _ _ hwinv hp₁)
              obtain ⟨m₅, hm₅, hg'⟩ := H.strip_star hwinv hwq hgw
              have hrw := H.p_rank _ _ hvinv hpw
              have hrq' := H.pstar_rank hwinv hwq
              exact .step hstepT (inner (H.rank q') (by omega) q' t₂ f rfl
                (H.inv_stepT hq hstepT) m₅ (by omega) hg')
            · exact (H.no_doom _ hu₁ hp' hd hgu₁).elim
            · exact (H.good_not_dead_target hp' hd hgu₁).elim
        · obtain ⟨t₀, t₁', w₀, m₀, rfl, hstep₀, hnp₀, hm₀, hg₀⟩ :=
            H.postpone_good _ _ _ _ _ _ _ hvinv hw hpw hpu hgu₁
          simpa using close_impure t₀ w₀ m₀ t₁' hstep₀ hnp₀ hm₀ hg₀
      · exact close_impure t₁ u₁ m₂ t₂ hfirst hpu (Nat.le_refl _) hgu₁

/-- **Outcome reflection.**  Every terminating run of the nondeterministic
semantics from an invariant state is a run of the strategy, with the same
trace and the same final state. -/
theorem good_reflect {n : Nat} {q f : σ} {t : Trace} (hq : H.Inv q)
    (h : GoodN step Fin n q t f) : Star stepT q t f :=
  H.reflect n q t f hq n (Nat.le_refl n) h

end RHyps

/-! ## `RunUntil` form -/

section RunUntil

variable {σ : Type u} {step : σ → Trace → σ → Prop} {stop : σ → Prop}

theorem goodN_of_runUntil {s s' : σ} {t : Trace} (h : CallRun.RunUntil step stop s t s') :
    ∃ n, GoodN step stop n s t s' := by
  obtain ⟨n, hn⟩ := StarN.exists_of_star h.star
  exact ⟨n, hn, h.stop_end⟩

/-- **Outcome reflection, `RunUntil` form**, for a terminal stop predicate. -/
theorem runUntil_reflect {stepT : σ → Trace → σ → Prop} (H : RHyps step stepT stop)
    (htermT : ∀ s t s', stop s → ¬ stepT s t s') {q f : σ} {t : Trace} (hq : H.Inv q)
    (h : CallRun.RunUntil step stop q t f) : CallRun.RunUntil stepT stop q t f := by
  obtain ⟨n, hn⟩ := goodN_of_runUntil h
  exact CallRun.RunUntil.of_star_terminal (fun s hs t s' => htermT s t s' hs)
    (H.good_reflect hq hn) hn.2

end RunUntil

/-! ## Debt interface for runs

Run counterpart of `ConfluentReflectionR2Spike.DebtHyps`: the transports of
the debt relation now carry the trace and the terminal state, inert steps
are silent, and the step replayed from the pure successor (`mixed`) and from
the pending state (`pend_step`) has the same trace. -/

/-- What the language must provide to derive `mixed_good`, `mixed_live` and
`postpone_good`. -/
structure DebtRuns {σ : Type u} (step : σ → Trace → σ → Prop) (Fin : σ → Prop)
    (Inv : σ → Prop) (P : σ → σ → Prop) where
  Ahead : Nat → σ → σ → Prop
  ahead_good : ∀ j b a n t f, Ahead j b a → GoodN step Fin n b t f →
    ∃ m, m ≤ n ∧ GoodN step Fin m a t f
  behind_good : ∀ j b a n t f, Ahead j b a → GoodN step Fin n a t f →
    ∃ m, m ≤ n + j ∧ GoodN step Fin m b t f
  Pend : Nat → σ → σ → Prop
  pend_start : ∀ v t w u₁, Inv v → step v t w → ¬ P v w → P v u₁ → Pend 1 v u₁
  pend_step : ∀ j v x t y, Pend j v x → step x t y →
    (t = [] ∧ Pend (j + 1) v y) ∨ ∃ w', step v t w' ∧ ¬ P v w' ∧ Ahead j w' y
  pend_not_fin : ∀ j v x, Pend j v x → ¬ Fin x
  mixed : ∀ s s₁ t s₂, Inv s → P s s₁ → step s t s₂ → ¬ P s s₂ →
    ∃ s₃, step s₁ t s₃ ∧ Ahead 1 s₂ s₃

namespace DebtRuns

variable {σ : Type u} {step : σ → Trace → σ → Prop} {Fin : σ → Prop}
  {Inv : σ → Prop} {P : σ → σ → Prop} (D : DebtRuns step Fin Inv P)

/-- Generalised `postpone` with exact accounting. -/
theorem postpone_gen (r : Nat) :
    ∀ j v x t f, 1 ≤ j → D.Pend j v x → GoodN step Fin r x t f →
      ∃ t₀ t₁ w₀ m, t = t₀ ++ t₁ ∧ step v t₀ w₀ ∧ ¬ P v w₀ ∧ m + 1 ≤ r + j ∧
        GoodN step Fin m w₀ t₁ f := by
  induction r with
  | zero =>
      intro j v x t f _ hp h
      obtain ⟨rfl, -, hf⟩ := h.zero_inv
      exact (D.pend_not_fin _ _ _ hp hf).elim
  | succ r ih =>
      intro j v x t f hj hp h
      obtain ⟨y, t₁, t₂, hfirst, hy, rfl⟩ := h.succ_inv
      rcases D.pend_step _ _ _ _ _ hp hfirst with ⟨rfl, hp'⟩ | ⟨w', hstep, hnp, hA⟩
      · obtain ⟨t₀, t₁', w₀, m, heq, h1, h2, hm, h3⟩ := ih (j + 1) v y t₂ f (by omega) hp' hy
        exact ⟨t₀, t₁', w₀, m, by simpa using heq, h1, h2, by omega, h3⟩
      · obtain ⟨m, hm, hgw⟩ := D.behind_good _ _ _ _ _ _ hA hy
        exact ⟨t₁, t₂, w', m, rfl, hstep, hnp, by omega, hgw⟩

include D in
theorem postpone_good : ∀ v t w u₁ n t' f, Inv v → step v t w → ¬ P v w → P v u₁ →
    GoodN step Fin n u₁ t' f →
    ∃ t₀ t₁ w₀ m, t' = t₀ ++ t₁ ∧ step v t₀ w₀ ∧ ¬ P v w₀ ∧ m ≤ n ∧
      GoodN step Fin m w₀ t₁ f := by
  intro v t w u₁ n t' f hv hw hnp hpu h
  obtain ⟨t₀, t₁, w₀, m, h0, h1, h2, hm, h3⟩ :=
    D.postpone_gen n 1 v u₁ t' f (Nat.le_refl _) (D.pend_start _ _ _ _ hv hw hnp hpu) h
  exact ⟨t₀, t₁, w₀, m, h0, h1, h2, by omega, h3⟩

include D in
theorem mixed_good : ∀ s s₁ t s₂ n t' f, Inv s → P s s₁ → step s t s₂ → ¬ P s s₂ →
    GoodN step Fin n s₂ t' f → ∃ m, m ≤ n + 1 ∧ GoodN step Fin m s₁ (t ++ t') f := by
  intro s s₁ t s₂ n t' f hs hp hstep hnp h
  obtain ⟨s₃, hstep₃, hA⟩ := D.mixed _ _ _ _ hs hp hstep hnp
  obtain ⟨m, hm, h₃⟩ := D.ahead_good _ _ _ _ _ _ hA h
  exact ⟨m + 1, by omega, h₃.succ hstep₃⟩

include D in
theorem mixed_live : ∀ s s₁ t s₂, Inv s → P s s₁ → step s t s₂ → ¬ P s s₂ →
    ∃ t' s₃, step s₁ t' s₃ := by
  intro s s₁ t s₂ hs hp hstep hnp
  obtain ⟨s₃, hstep₃, -⟩ := D.mixed _ _ _ _ hs hp hstep hnp
  exact ⟨t, s₃, hstep₃⟩

end DebtRuns

/-- Assembling `RHyps` from the debt interface plus the remaining fields. -/
def RHyps.ofDebt {σ : Type u} {step stepT : σ → Trace → σ → Prop} {Fin : σ → Prop}
    (Inv : σ → Prop) (P : σ → σ → Prop) (rank : σ → Nat)
    (D : DebtRuns step Fin Inv P)
    (inv_step : ∀ s t s', Inv s → step s t s' → Inv s')
    (fin_nostep : ∀ s t s', Fin s → ¬ step s t s')
    (p_not_fin : ∀ s s', P s s' → ¬ Fin s')
    (p_step : ∀ s s', Inv s → P s s' → step s [] s')
    (p_trace : ∀ s t s', Inv s → P s s' → step s t s' → t = [])
    (p_rank : ∀ s s', Inv s → P s s' → rank s' < rank s)
    (p_conf : ∀ s s₁ s₂, Inv s → P s s₁ → P s s₂ → s₁ = s₂ ∨ JoinD step P s₁ s₂)
    (progressT : ∀ q n t f, Inv q → ¬ Fin q → GoodN step Fin n q t f →
      ∃ t' q', stepT q t' q')
    (t_shape : ∀ q t q', Inv q → stepT q t q' →
      ∃ v w, PStar P q v ∧ step v t w ∧ PStar P w q' ∧
        ∀ t₁ u₁, step v t₁ u₁ → ¬ P v u₁ →
          ∃ q'', stepT q t₁ q'' ∧ PStar P u₁ q'') :
    RHyps step stepT Fin :=
  { Inv, P, rank, inv_step, fin_nostep, p_not_fin, p_step, p_trace, p_rank, p_conf,
    progressT, t_shape,
    mixed_live := D.mixed_live, mixed_good := D.mixed_good,
    postpone_good := D.postpone_good }

end ConfluentRuns
end SafeCompCert
