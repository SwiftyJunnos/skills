/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.ConfluentReflection

/-!
# R2 spike: reflection without the mixed diamond, and the `postpone` count

Under the R2 relaxation of `unorderedEffect`, a pure step (an inert sibling
such as `&x` or a decaying array) and the effectful step (a call) of the same
state no longer close a diamond: they re-join only after the callee returns.
`ConfluentReflection.Hyps.local_conf` is therefore replaced by three weaker
obligations:

* `p_conf`: two pure successors are equal or `Join`;
* `mixed_strip`: a bad execution after the effectful step transports to the
  pure successor at rank cost at most one;
* `postpone`: a bad execution after the pure step is rewritten into one that
  performs an effectful step first, **with no larger rank**.

`Hyps2.no_bad` / `Hyps2.safe_reflect` prove that these suffice (same
statements as in `ConfluentReflection`).

The second half derives `postpone` and `mixed_strip` at the LTS level from an
abstract *debt* interface (`DebtHyps`): a relation `Ahead j b a` ("`b` still
owes `j` inert steps that `a` has done") with the two transports of the R2
plan (§4)

* `ahead_transport : Ahead j b a → BadN n b → ∃ m ≤ n, BadN m a`
* `behind_transport : Ahead j b a → BadN n a → ∃ m ≤ n + j, BadN m b`

and a `Pend j v x` relation ("`x` is `v` after `j` pure steps, with `v`'s
effectful redex still pending").  The exact rank accounting
(`r + j - 1`, `postpone_gen`) shows that `postpone` holds with `m ≤ n`; the
lexicographic fallback is not needed.
-/

namespace SafeCompCert
namespace ConfluentReflectionR2Spike

open CompCert
open CompCert.Smallstep
open ConfluentReflection

universe u

/-- Hypotheses of the R2 reflection theorem.  Identical to
`ConfluentReflection.Hyps` except that `local_conf` is replaced by
`p_conf`, `mixed_strip` and `postpone`. -/
structure Hyps2 (S : Semantics.{u}) (stepT : S.State → Trace → S.State → Prop)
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
  p_conf : ∀ s s₁ s₂, Inv s → P s s₁ → P s s₂ → s₁ = s₂ ∨ Join S P s₁ s₂
  mixed_strip : ∀ s s₁ t s₂ n, Inv s → P s s₁ → S.step s t s₂ → ¬ P s s₂ →
    BadN S n s₂ → ∃ m, m ≤ n + 1 ∧ BadN S m s₁
  postpone : ∀ v t w u₁ n, Inv v → S.step v t w → ¬ P v w → P v u₁ →
    BadN S n u₁ → ∃ t' w' m, S.step v t' w' ∧ ¬ P v w' ∧ m ≤ n ∧ BadN S m w'
  t_shape : ∀ q t q', Inv q → stepT q t q' →
    ∃ v w, PStar P q v ∧ S.step v t w ∧ PStar P w q' ∧
      ∀ t₁ u₁, S.step v t₁ u₁ → ¬ P v u₁ →
        ∃ q'', stepT q t₁ q'' ∧ PStar P u₁ q''

/-- The old package embeds: under `local_conf` the mixed fields are vacuous. -/
def _root_.SafeCompCert.ConfluentReflection.Hyps.toHyps2
    {S : Semantics.{u}} {stepT : S.State → Trace → S.State → Prop}
    {initT : S.State → Prop} {finalT : S.State → I32 → Prop}
    (H : Hyps S stepT initT finalT) : Hyps2 S stepT initT finalT where
  Inv := H.Inv
  P := H.P
  rank := H.rank
  inv_init := H.inv_init
  inv_step := H.inv_step
  init_T := H.init_T
  final_T := H.final_T
  final_nostep := H.final_nostep
  p_step := H.p_step
  p_rank := H.p_rank
  p_conf := by
    intro s s₁ s₂ hs h1 h2
    rcases H.local_conf _ _ _ _ _ hs (H.p_step _ _ hs h1) (H.p_step _ _ hs h2) with
      ⟨_, rfl⟩ | ⟨_, _, hj⟩ | ⟨hn, _⟩
    · exact Or.inl rfl
    · exact Or.inr hj
    · exact absurd h1 hn
  mixed_strip := by
    intro s s₁ t s₂ n hs h1 h2 hn _
    rcases H.local_conf _ _ _ _ _ hs (H.p_step _ _ hs h1) h2 with
      ⟨_, rfl⟩ | ⟨_, hp, _⟩ | ⟨hn1, _⟩
    · exact absurd h1 hn
    · exact absurd hp hn
    · exact absurd h1 hn1
  postpone := by
    intro v t w u₁ n hv hw hn hu _
    rcases H.local_conf _ _ _ _ _ hv hw (H.p_step _ _ hv hu) with
      ⟨_, rfl⟩ | ⟨hp, _, _⟩ | ⟨_, hn1⟩
    · exact absurd hu hn
    · exact absurd hp hn
    · exact absurd hu hn1
  t_shape := H.t_shape

namespace Hyps2

variable {S : Semantics.{u}} {stepT : S.State → Trace → S.State → Prop}
  {initT : S.State → Prop} {finalT : S.State → I32 → Prop}
  (H : Hyps2 S stepT initT finalT)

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

/-- Strip lemma: a pure first step goes to `p_conf`, an impure one to
`mixed_strip`. -/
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
      have hbadu₁ : BadN S n u₁ := ⟨t₂, u, hrest, hstuck⟩
      by_cases hpu : H.P s u₁
      · rcases H.p_conf _ _ _ hs hpu hp with rfl | hjoin
        · exact ⟨n, Nat.le_succ n, hbadu₁⟩
        · have hs' : H.Inv s' := H.inv_step _ _ _ hs (H.p_step _ _ hs hp)
          rcases hjoin with ⟨s₃, hp₁, hp₂⟩ | ⟨hstuck₁, hp₂⟩ | ⟨hstuck₂, _⟩
          · obtain ⟨m, hm, hbad₃⟩ := ih hu₁ hp₁ hbadu₁
            exact ⟨m + 1, by omega, badN_succ (H.p_step _ _ hs' hp₂) hbad₃⟩
          · exact ⟨1, by omega,
              badN_succ (H.p_step _ _ hs' hp₂) (badN_zero_of_stuck hstuck₁)⟩
          · exact ⟨0, Nat.zero_le _, badN_zero_of_stuck hstuck₂⟩
      · exact H.mixed_strip _ _ _ _ _ hs hp hfirst hpu hbadu₁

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

theorem inv_stepT {q q' : S.State} {t : Trace} (hq : H.Inv q)
    (hstep : stepT q t q') : H.Inv q' := by
  obtain ⟨v, w, hv, hw, hq', _⟩ := H.t_shape _ _ _ hq hstep
  exact H.pstar_inv (H.inv_step _ _ _ (H.pstar_inv hq hv) hw) hq'

/-- Core argument: lexicographic induction on the length of the stuck witness
and on the pure rank of the current strategy state.  The three-way case split
of the plan (§3): impure first bad step → mirror; pure/pure → `p_conf`;
pure bad step against an impure strategy step → `postpone`, then mirror. -/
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
  · have htok' := Hyps.tok_step htok hstepT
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
        -- the mirror closes any impure step from `v` with a bad suffix of
        -- length `≤ m₂`
        have close_impure : ∀ t₀ u₀ m₀, S.step v t₀ u₀ → ¬ H.P v u₀ → m₀ ≤ m₂ →
            BadN S m₀ u₀ → False := by
          intro t₀ u₀ m₀ hstep₀ hnp₀ hm₀ hbad₀
          obtain ⟨q'', hstepT'', hu₀q''⟩ := hmirror _ _ hstep₀ hnp₀
          obtain ⟨m₆, hm₆, hbad'⟩ :=
            H.strip_star (H.inv_step _ _ _ hvinv hstep₀) hu₀q'' hbad₀
          exact outer m₆ (by omega) q'' (Hyps.tok_step htok hstepT'')
            (H.inv_stepT hq hstepT'') m₆ (Nat.le_refl _) hbad'
        by_cases hpu : H.P v u₁
        · by_cases hpw : H.P v w
          · rcases H.p_conf _ _ _ hvinv hpw hpu with rfl | hjoin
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
          · obtain ⟨t₀, w₀, m₀, hstep₀, hnp₀, hm₀, hbad₀⟩ :=
              H.postpone _ _ _ _ _ hvinv hw hpw hpu hbadu₁
            exact close_impure t₀ w₀ m₀ hstep₀ hnp₀ hm₀ hbad₀
        · exact close_impure t₁ u₁ m₂ hfirst hpu (Nat.le_refl _) hbadu₁

include H in
/-- Safety reflection under `Hyps2`. -/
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

end Hyps2

/-! ## Abstract debt interface and the `postpone` count -/

/-- What the C side must provide (U6 + U7) to discharge `postpone` and
`mixed_strip`.

* `Ahead j b a`: `b` and `a` differ by `j` inert reductions that `b` still
  owes (U6).
* `Pend j v x`: `x` is `v` after `j ≥ 1` pure (inert) steps; `v`'s effectful
  redex is still ready in `x` (U7, from the position classification).
* `pend_step`: a step from such an `x` is either one more inert step, or the
  pending effect itself, which `v` can perform too, landing `j` inert steps
  behind (U7: the call is `Callred`-deterministic, a builtin reuses the same
  outcome since inert steps leave memory unchanged; the frame debt is
  `istepN_split`).
* `pend_nostuck`: `x` cannot be stuck (the effect is ready). -/
structure DebtHyps (S : Semantics.{u}) (Inv : S.State → Prop)
    (P : S.State → S.State → Prop) where
  Ahead : Nat → S.State → S.State → Prop
  ahead_transport : ∀ j b a n, Ahead j b a → BadN S n b → ∃ m, m ≤ n ∧ BadN S m a
  behind_transport : ∀ j b a n, Ahead j b a → BadN S n a → ∃ m, m ≤ n + j ∧ BadN S m b
  Pend : Nat → S.State → S.State → Prop
  pend_start : ∀ v t w u₁, Inv v → S.step v t w → ¬ P v w → P v u₁ → Pend 1 v u₁
  pend_step : ∀ j v x t y, Pend j v x → S.step x t y →
    Pend (j + 1) v y ∨ ∃ t' w', S.step v t' w' ∧ ¬ P v w' ∧ Ahead j w' y
  pend_nostuck : ∀ j v x, Pend j v x → ¬ Safety.Stuck S x
  /-- The mixed diamond closes up to one unit of debt: the effect fires from
  the pure successor too, landing one inert step ahead. -/
  mixed : ∀ s s₁ t s₂, Inv s → P s s₁ → S.step s t s₂ → ¬ P s s₂ →
    ∃ t' s₃, S.step s₁ t' s₃ ∧ Ahead 1 s₂ s₃

namespace DebtHyps

variable {S : Semantics.{u}} {Inv : S.State → Prop} {P : S.State → S.State → Prop}
  (D : DebtHyps S Inv P)

/-- Generalised `postpone` with exact accounting: after `j ≥ 1` pending inert
steps, a bad execution of rank `r` yields an impure step of `v` followed by a
bad execution of rank `≤ r + j - 1`. -/
theorem postpone_gen (r : Nat) :
    ∀ j v x, 1 ≤ j → D.Pend j v x → BadN S r x →
      ∃ t' w' m, S.step v t' w' ∧ ¬ P v w' ∧ m + 1 ≤ r + j ∧ BadN S m w' := by
  induction r with
  | zero =>
      intro j v x _ hp hbad
      obtain ⟨t, u, hsteps, hstuck⟩ := hbad
      cases hsteps
      exact absurd hstuck (D.pend_nostuck _ _ _ hp)
  | succ r ih =>
      intro j v x hj hp hbad
      obtain ⟨t, u, hsteps, hstuck⟩ := hbad
      obtain ⟨y, t₁, t₂, hfirst, hrest, _⟩ := StarN.succ_inv hsteps
      have hbady : BadN S r y := ⟨t₂, u, hrest, hstuck⟩
      rcases D.pend_step _ _ _ _ _ hp hfirst with hp' | ⟨t', w', hstep, hnp, hA⟩
      · obtain ⟨t'', w'', m, h1, h2, hm, h3⟩ := ih (j + 1) v y (by omega) hp' hbady
        exact ⟨t'', w'', m, h1, h2, by omega, h3⟩
      · obtain ⟨m, hm, hbadw⟩ := D.behind_transport _ _ _ _ hA hbady
        exact ⟨t', w', m, hstep, hnp, by omega, hbadw⟩

include D in
/-- `Hyps2.postpone` with `m ≤ n`, from the debt interface. -/
theorem postpone : ∀ v t w u₁ n, Inv v → S.step v t w → ¬ P v w → P v u₁ →
    BadN S n u₁ → ∃ t' w' m, S.step v t' w' ∧ ¬ P v w' ∧ m ≤ n ∧ BadN S m w' := by
  intro v t w u₁ n hv hw hnp hpu hbad
  obtain ⟨t', w', m, h1, h2, hm, h3⟩ :=
    D.postpone_gen n 1 v u₁ (Nat.le_refl _) (D.pend_start _ _ _ _ hv hw hnp hpu) hbad
  exact ⟨t', w', m, h1, h2, by omega, h3⟩

include D in
/-- `Hyps2.mixed_strip` from the debt interface. -/
theorem mixed_strip : ∀ s s₁ t s₂ n, Inv s → P s s₁ → S.step s t s₂ → ¬ P s s₂ →
    BadN S n s₂ → ∃ m, m ≤ n + 1 ∧ BadN S m s₁ := by
  intro s s₁ t s₂ n hs hp hstep hnp hbad
  obtain ⟨t', s₃, hstep₃, hA⟩ := D.mixed _ _ _ _ hs hp hstep hnp
  obtain ⟨m, hm, hbad₃⟩ := D.ahead_transport _ _ _ _ hA hbad
  exact ⟨m + 1, by omega, badN_succ hstep₃ hbad₃⟩

end DebtHyps

/-- Assembling `Hyps2` from the debt interface plus the unchanged fields. -/
def Hyps2.ofDebt {S : Semantics.{u}} {stepT : S.State → Trace → S.State → Prop}
    {initT : S.State → Prop} {finalT : S.State → I32 → Prop}
    (Inv : S.State → Prop) (P : S.State → S.State → Prop) (rank : S.State → Nat)
    (D : DebtHyps S Inv P)
    (inv_init : ∀ s, S.initialState s → Inv s)
    (inv_step : ∀ s t s', Inv s → S.step s t s' → Inv s')
    (init_T : ∀ s, S.initialState s → initT s)
    (final_T : ∀ s r, Inv s → finalT s r → S.finalState s r)
    (final_nostep : ∀ s r, Inv s → S.finalState s r → S.Nostep s)
    (p_step : ∀ s s', Inv s → P s s' → S.step s [] s')
    (p_rank : ∀ s s', Inv s → P s s' → rank s' < rank s)
    (p_conf : ∀ s s₁ s₂, Inv s → P s s₁ → P s s₂ → s₁ = s₂ ∨ Join S P s₁ s₂)
    (t_shape : ∀ q t q', Inv q → stepT q t q' →
      ∃ v w, PStar P q v ∧ S.step v t w ∧ PStar P w q' ∧
        ∀ t₁ u₁, S.step v t₁ u₁ → ¬ P v u₁ →
          ∃ q'', stepT q t₁ q'' ∧ PStar P u₁ q'') :
    Hyps2 S stepT initT finalT :=
  { Inv, P, rank, inv_init, inv_step, init_T, final_T, final_nostep, p_step, p_rank,
    p_conf, t_shape, mixed_strip := D.mixed_strip, postpone := D.postpone }

end ConfluentReflectionR2Spike
end SafeCompCert
