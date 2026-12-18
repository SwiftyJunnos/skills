/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.ConfluentRuns
import SafeCompCert.CsemStrategyReflectR2

/-!
# Csem runs to a `Kstop` return are Cstrategy runs (R2), modulo progress

Instantiation of the abstract outcome reflection `ConfluentRuns` for Csem and
Cstrategy under the R2 discipline.  The terminal predicate is `KstopRet`
(a `Returnstate` to `Kstop`), which has no Csem nor Cstrategy successor; with
it `CallRun.RunUntil` is just "a run reaching a return to `Kstop`".

Provided here:

* the terminal-state facts (`kstopRet_nostep`, `kstopRet_nostepT`,
  `pstep_not_kstopRet`);
* `pstep_trace`: a step whose target is also a pure successor is silent;
* `p_conf_runs`: `CsemConfluenceR2.p_conf` with dead states;
* the run transports of the inert debt (`ahead_good`, `behind_good`), the
  trace-preserving versions of `CsemConfluenceR2.mixed` / `pend_step`
  (`mixed_runs`, `pend_step_runs`) and the debt interface `debtRuns`;
* `rhyps_of_progress`: the `RHyps` package, given the strategy progress
  property `ProgressT`;
* `runUntil_reflect_of_progress`: the call-level transfer, conditional on
  `ProgressT`.

`ProgressT` is discharged in `CsemCallTransferR2` (`progressT_of_program`),
which also states the unconditional transfer theorems.
-/

namespace SafeCompCert
namespace CsemRunsR2

open CompCert
open CompCert.Smallstep
open VerifierWF
open VerifierWFProofs
open UnorderedR2
open CsemPureStep
open CsemPositions
open CsemPositionsR2
open CsemConfluence
open CsemConfluenceR2
open InertDebt (InertRed IStep IStepN Ahead Sync)
open ConfluentRuns

/-! ## The terminal predicate -/

/-- A return to the empty continuation: the end of a call made from `Kstop`. -/
abbrev KstopRet (s : CState) : Prop :=
  ∃ v m, s = .Returnstate v .Kstop m

section Terminal

variable {S : ExtSpec} {ge : CGenv}

theorem kstopRet_nostep {s s' : CState} {t : Trace} (hs : KstopRet s) :
    ¬ Step S ge s t s' := by
  obtain ⟨v, m, rfl⟩ := hs
  rintro (h | h) <;> cases h

theorem kstopRet_nostepT {s s' : CState} {t : Trace} (hs : KstopRet s) :
    ¬ Cstrategy.Step S ge s t s' := by
  obtain ⟨v, m, rfl⟩ := hs
  rintro (h | h) <;> cases h

theorem pstep_not_kstopRet {s s' : CState} (h : PStep S ge s s') : ¬ KstopRet s' := by
  rintro ⟨v, m, rfl⟩
  cases h

end Terminal

/-! ## Pure steps are silent, also as plain steps -/

section Trace

variable {S : ExtSpec} {p : CsyntaxProgram} {Inv : CState → Prop}

/-- A Csem step whose target is a pure successor is silent. -/
theorem pstep_trace (hI : FocusInv S p Inv) {s s' : CState} {t : Trace} (hs : Inv s)
    (hp : PStep S (globalenvC p) s s') (h : Step S (globalenvC p) s t s') : t = E0 := by
  obtain ⟨f, E, k, e, m, rfl⟩ := pstep_source hp
  obtain ⟨hgood, hnv⟩ := hI.focus hs
  rcases h with h | h
  · cases h with
    | step_lred => rfl
    | step_rred C _ a _ _ _ t a' m' hr hC =>
        by_cases hb : IsBuiltin a
        · exact absurd hp (builtin_not_pstep hgood hC hb hr)
        · exact rred_silent (NonvolatileCsem.nonvolatile_of_context hC a hnv) hb hr
    | step_call => rfl
    | step_stuck => rfl
  · have hv := sstep_exprState_val h
    obtain ⟨C, a, K, hC, rfl, o⟩ := pstep_inv hp
    exact (o.not_ready (ready_of_ctx_val hC hv)).elim

/-- `CsemConfluenceR2.p_conf` with dead states in place of stuck ones. -/
theorem p_conf_runs (hI : FocusInv S p Inv) :
    ∀ s s₁ s₂, Inv s → PStep S (globalenvC p) s s₁ → PStep S (globalenvC p) s s₂ →
      s₁ = s₂ ∨ JoinD (Step S (globalenvC p)) (PStep S (globalenvC p)) s₁ s₂ := by
  intro s s₁ s₂ hs h1 h2
  rcases CsemConfluenceR2.p_conf hI s s₁ s₂ hs h1 h2 with h | h
  · exact Or.inl h
  · right
    rcases h with h | ⟨hst, h⟩ | ⟨hst, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hst.1, h⟩)
    · exact Or.inr (Or.inr ⟨hst.1, h⟩)

end Trace

/-! ## Run transports of the inert debt -/

section Transport

variable {S : ExtSpec} {ge : CGenv}

theorem ahead_kstopRet {j : Nat} {b a : CState} (hr : Ahead ge j b a) (hb : KstopRet b) :
    a = b := by
  obtain ⟨v, m, rfl⟩ := hb
  cases hr with
  | ret hk => cases hk; rfl

theorem sync_kstopRet {j : Nat} {b a : CState} (hr : Sync ge j b a) (ha : KstopRet a) :
    b = a := by
  obtain ⟨v, m, rfl⟩ := ha
  cases hr with
  | ret hk => cases hk; rfl

/-- **Ahead transport for runs.**  A terminating run of the lagging state
yields one of the leading state, with the same trace and end, no longer. -/
theorem ahead_good :
    ∀ (n j : Nat) (b a : CState) (t : Trace) (f : CState), Ahead ge j b a →
      GoodN (Step S ge) KstopRet n b t f →
      ∃ m, m ≤ n ∧ GoodN (Step S ge) KstopRet m a t f := by
  intro n
  induction n with
  | zero =>
      intro j b a t f hr h
      obtain ⟨rfl, rfl, hf⟩ := h.zero_inv
      obtain rfl := ahead_kstopRet hr hf
      exact ⟨0, Nat.le_refl _, .zero _, hf⟩
  | succ n ih =>
      intro j b a t f hr h
      obtain ⟨b', t₁, t₂, hstep, h', rfl⟩ := h.succ_inv
      rcases InertDebt.ahead_step hr hstep with ⟨rfl, j', hr'⟩ | ⟨a', j', ha, hr'⟩
      · obtain ⟨m, hm, hm'⟩ := ih j' b' a t₂ f hr' h'
        exact ⟨m, by omega, by simpa [E0] using hm'⟩
      · obtain ⟨m, hm, hm'⟩ := ih j' b' a' t₂ f hr' h'
        exact ⟨m + 1, by omega, hm'.succ ha⟩

/-- **Behind transport for runs.**  A terminating run of the leading state
yields one of the lagging state, with the same trace and end, longer by at
most the debt. -/
theorem behind_good :
    ∀ (n j : Nat) (b a : CState) (t : Trace) (f : CState), Ahead ge j b a →
      GoodN (Step S ge) KstopRet n a t f →
      ∃ m, m ≤ n + j ∧ GoodN (Step S ge) KstopRet m b t f := by
  suffices H : ∀ N n j b a t f, n + j = N → Ahead ge j b a →
      GoodN (Step S ge) KstopRet n a t f →
      ∃ m, m ≤ n + j ∧ GoodN (Step S ge) KstopRet m b t f from
    fun n j b a t f => H _ n j b a t f rfl
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
      intro n j b a t f hN hr h
      rcases InertDebt.pay_or_sync (S := S) hr with ⟨b', j', hb, hr', hj'⟩ | hsync
      · obtain ⟨m, hm, hm'⟩ := ih (n + j') (by omega) n j' b' a t f rfl hr' h
        exact ⟨m + 1, by omega, by simpa [E0] using hm'.succ hb⟩
      · cases n with
        | zero =>
            obtain ⟨rfl, rfl, hf⟩ := h.zero_inv
            obtain rfl := sync_kstopRet hsync hf
            exact ⟨0, Nat.zero_le _, .zero _, hf⟩
        | succ n =>
            obtain ⟨a', t₁, t₂, hstep, h', rfl⟩ := h.succ_inv
            obtain ⟨b', j', hb, hr', hj'⟩ := InertDebt.sync_behind_step hsync hstep
            obtain ⟨m, hm, hm'⟩ := ih (n + j') (by omega) n j' b' a' t₂ f rfl hr' h'
            exact ⟨m + 1, by omega, hm'.succ hb⟩

end Transport

/-! ## Trace-preserving mixed step and pending step -/

section Debt

variable {S : ExtSpec} {p : CsyntaxProgram} {Inv : CState → Prop}

/-- `CsemConfluenceR2.mixed`, keeping the trace of the replayed step. -/
theorem mixed_runs (hI : FocusInv S p Inv) :
    ∀ s s₁ t s₂, Inv s → PStep S (globalenvC p) s s₁ → Step S (globalenvC p) s t s₂ →
      ¬ PStep S (globalenvC p) s s₂ →
      ∃ s₃, Step S (globalenvC p) s₁ t s₃ ∧ Ahead (globalenvC p) 1 s₂ s₃ := by
  intro s s₁ t s₂ hs hp hstep hnp
  obtain ⟨f, E, k, e, m, rfl⟩ := pstep_source hp
  obtain ⟨hgood, hnv⟩ := hI.focus hs
  obtain ⟨C, h, hC, rfl, heff, hes, hns⟩ := impure_effect hnv hp hstep hnp
  obtain ⟨a', hi, rfl⟩ := pstep_effect_inert hgood hC heff hp
  rcases InertDebt.istep_strip hi hes with ⟨-, rfl⟩ | ⟨s₃, hs₃, hc⟩
  · exact absurd hp hnp
  · exact ⟨s₃, Or.inl hs₃, commute_ahead hc hns⟩

/-- `CsemConfluenceR2.pend_step`, with silent inert steps and the same trace
for the replayed effect. -/
theorem pend_step_runs (hI : FocusInv S p Inv) :
    ∀ j v x t y, Pend S p Inv j v x → Step S (globalenvC p) x t y →
      (t = E0 ∧ Pend S p Inv (j + 1) v y) ∨
        ∃ w', Step S (globalenvC p) v t w' ∧ ¬ PStep S (globalenvC p) v w' ∧
          Ahead (globalenvC p) j w' y := by
  rintro j v x t y ⟨hv, hx, f, C, h, k, e, m, a, rfl, hC, heff, hi, rfl⟩ hstep
  obtain ⟨C', hC', rfl, hsteps⟩ := InertDebt.istepN_split hC heff.frozen hi
  have hgx := (hI.focus hx).1
  have hgv := (hI.focus hv).1
  have hy := hI.step hx hstep
  have hred : HasRed S (globalenvC p) e m .RV h := heff.hasRed
  have hnef := heff.not_effectFree
  have hk := InertDebt.ContRel.refl (R := fun e n x y => IStepN (globalenvC p) e n x y)
    (fun _ a => IStepN.zero a) k
  have more : ∀ {K₂ : Kind} {C₂ : Expr → Expr} {r₂ r₂' : Expr}, Context K₂ .RV C₂ →
      C₂ r₂ = C' h → InertRed (globalenvC p) e K₂ r₂ r₂' →
      Inv (.ExprState f (C₂ r₂') k e m) →
      Pend S p Inv (j + 1) (.ExprState f (C h) k e m) (.ExprState f (C₂ r₂') k e m) :=
    fun hC₂ heq hir hy =>
      ⟨hv, hy, f, C, h, k, e, m, _, rfl, hC, heff,
        hi.trans (.one ⟨_, _, _, _, hC₂, hir, heq.symm, rfl⟩), rfl⟩
  rcases hstep with hs | hs
  · generalize hxe : C' h = E at hs
    cases hs with
    | step_lred C₂ _ r₂ _ _ _ r₂' m' hl hC₂ =>
        rcases effect_unique2 hC' hC₂ hgx hred hnef hxe.symm with
          ⟨hK, -⟩ | ⟨-, hnot⟩ | ⟨hin, -⟩
        · cases hK
        · exact absurd ⟨_, _, hl⟩ hnot
        · obtain ⟨hir, rfl⟩ := InertSem.inertK_lred hin (.ctx_top _) rfl hl
          exact Or.inl ⟨rfl, more hC₂ hxe.symm hir hy⟩
    | step_rred C₂ _ r₂ _ _ _ t r₂' m' hr hC₂ =>
        rcases effect_unique2 hC' hC₂ hgx hred hnef hxe.symm with
          ⟨-, rfl, hCC⟩ | ⟨-, hnot⟩ | ⟨hin, -⟩
        · rcases heff with ⟨_, _, _, hc⟩ | ⟨hb, -⟩
          · cases hc; cases hr
          · refine Or.inr ⟨.ExprState f (C r₂') k e m',
              Or.inl (.step_rred C f _ k e m t r₂' m' hr hC),
              builtin_not_pstep hgv hC hb hr, ?_⟩
            have := InertDebt.StateRel.expr
              (Rx := fun e n x y => IStepN (globalenvC p) e n x y)
              (f := f) (m := m') (hsteps r₂') hk
            rw [Nat.add_zero, ← funext hCC] at this
            exact this
        · exact absurd (Or.inl ⟨_, _, _, hr⟩) hnot
        · obtain ⟨hir, rfl, rfl⟩ := InertSem.inertK_rred hin (.ctx_top _) rfl hr
          exact Or.inl ⟨rfl, more hC₂ hxe.symm hir hy⟩
    | step_call C₂ _ r₂ _ _ _ fd vs ty hc hC₂ =>
        rcases effect_unique2 hC' hC₂ hgx hred hnef hxe.symm with
          ⟨-, rfl, hCC⟩ | ⟨-, hnot⟩ | ⟨hin, -⟩
        · refine Or.inr ⟨.Callstate fd vs (.Kcall f e C ty k) m,
            Or.inl (.step_call C f _ k e m fd vs ty hc hC), pstep_not_callstate, ?_⟩
          have := InertDebt.StateRel.call
            (Rx := fun e n x y => IStepN (globalenvC p) e n x y)
            (fd := fd) (vs := vs) (m := m)
            (InertDebt.ContRel.kcall (f := f) (ty := ty) (fun v => hsteps (.Eval v ty)) hk)
          rw [Nat.add_zero, ← funext hCC] at this
          exact this
        · exact absurd (Or.inr ⟨_, _, _, hc⟩) hnot
        · exact absurd hc (InertSem.inertK_not_callred hin (.ctx_top _) rfl)
    | step_stuck C₂ _ r₂ _ _ _ K₂ hC₂ hns =>
        rcases effect_unique2 hC' hC₂ hgx hred hnef hxe.symm with
          ⟨rfl, rfl, -⟩ | ⟨hsafe, -⟩ | ⟨hin, -⟩
        · exact absurd (context_immSafe (.ctx_top _) hred) hns
        · exact absurd hsafe hns
        · exact absurd (InertSem.inertK_immSafe hin m) hns
  · exact absurd hred (ready_not_hasRed (ready_of_ctx_val hC' (sstep_exprState_val hs)))

theorem pend_not_kstopRet : ∀ j v x, Pend S p Inv j v x → ¬ KstopRet x := by
  rintro j v x ⟨-, -, f, C, h, k, e, m, a, -, -, -, -, rfl⟩ ⟨v', m', heq⟩
  cases heq

/-- **The debt interface for Csem runs** under an abstract R2 invariant. -/
def debtRuns (hI : FocusInv S p Inv) :
    DebtRuns (Step S (globalenvC p)) KstopRet Inv (PStep S (globalenvC p)) where
  Ahead := Ahead (globalenvC p)
  ahead_good j b a n t f h hb := ahead_good n j b a t f h hb
  behind_good j b a n t f h hb := behind_good n j b a t f h hb
  Pend := Pend S p Inv
  pend_start := pend_start hI
  pend_step := pend_step_runs hI
  pend_not_fin := pend_not_kstopRet
  mixed := mixed_runs hI

end Debt

/-! ## The package, given strategy progress -/

section Package

variable {S : ExtSpec} {p : CsyntaxProgram}

/-- **Strategy progress before a `Kstop` return** (the remaining obligation):
an `Inv2` state that is not a `Kstop` return and from which Csem reaches a
`Kstop` return can take a Cstrategy step. -/
def ProgressT (S : ExtSpec) (p : CsyntaxProgram) : Prop :=
  ∀ (q : CState) (n : Nat) (t : Trace) (f : CState), Inv2 p q → ¬ KstopRet q →
    GoodN (Step S (globalenvC p)) KstopRet n q t f →
    ∃ t' q', Cstrategy.Step S (globalenvC p) q t' q'

/-- The outcome-reflection package for Csem and Cstrategy, from the
program-level R2 hypotheses and strategy progress. -/
def rhyps_of_progress (hgood : RuntimeWFR2.ProgramGood2 p)
    (hnv : VerifierWFProofs.ProgramNonvolatile p) (hprog : ProgressT S p) :
    RHyps (Step S (globalenvC p)) (Cstrategy.Step S (globalenvC p)) KstopRet :=
  RHyps.ofDebt (Inv2 p) (PStep S (globalenvC p)) rank
    (debtRuns (CsemStrategyReflectR2.focusInv_of_program hgood hnv))
    (fun _ _ _ hs hstep => CsemStrategyReflectR2.inv2_step_of_program hgood hnv hs hstep)
    (fun _ _ _ hs => kstopRet_nostep hs)
    (fun _ _ h => pstep_not_kstopRet h)
    (fun _ _ _ h => pstep_step h)
    (fun _ _ _ hs hp h => pstep_trace (CsemStrategyReflectR2.focusInv_of_program hgood hnv)
      hs hp h)
    (fun _ _ _ h => pstep_rank h)
    (p_conf_runs (CsemStrategyReflectR2.focusInv_of_program hgood hnv))
    hprog
    (fun _ _ _ hq h => CsemStrategyReflectR2.t_shape_inv2 hgood hnv hq h)

/-- **Call-level outcome transfer, conditional on `ProgressT`.**  A Csem run
from an `Inv2` state up to a return to `Kstop` is a Cstrategy run with the
same trace and the same final state. -/
theorem runUntil_reflect_of_progress (hgood : RuntimeWFR2.ProgramGood2 p)
    (hnv : VerifierWFProofs.ProgramNonvolatile p) (hprog : ProgressT S p)
    {q f : CState} {t : Trace} (hq : Inv2 p q)
    (h : CallRun.RunUntil (Step S (globalenvC p)) KstopRet q t f) :
    CallRun.RunUntil (Cstrategy.Step S (globalenvC p)) KstopRet q t f :=
  runUntil_reflect (rhyps_of_progress hgood hnv hprog)
    (fun _ _ _ hs => kstopRet_nostepT hs) hq h

end Package

end CsemRunsR2
end SafeCompCert
