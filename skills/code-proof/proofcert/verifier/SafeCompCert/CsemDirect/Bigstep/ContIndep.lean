/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.Cstrategy
import SafeCompCert.CallRun

/-!
# Continuation independence of Csem and Cstrategy steps

A replacement, for the Csem-direct stack, of the verifier module `CsemContIndep`; written from the
LGPL port definitions
only (`Cfrontend/Csem.lean`: `Cont`, `CState`, `callCont`, `isCallCont`, `findLabel`;
`Cfrontend/CsemRel.lean`: `Estep`, `Sstep`, `Step`; `Cfrontend/Cstrategy.lean`: `Cstrategy.Estep`,
`Cstrategy.Step`) and the `CallRun.RunUntil`.

A computation started with the empty continuation `Kstop` can be replayed under any call
continuation `k0` (`Kstop` or a `Kcall`): `plug k0 k` puts `k0` in place of the `Kstop` at the
bottom of `k`, and `plugState k0` does so in the continuation of a state.

* `step_plug` / `stepT_plug`: a Csem / Cstrategy step of `s` is a step of `plugState k0 s`;
* `step_unplug` / `stepT_unplug`: conversely, a step of `plugState k0 s` comes from a step of `s`,
  unless `s` is a return to `Kstop` (`RetAtStop s`), whose image returns into `k0`;
* `runUntil_plug_call` / `runUntilT_plug_call` / `runUntil_unplug_call`: the run of a call up to
  its own return (`CallRun.RunUntil`), from `Kstop` and from any call continuation, are the same;
* `retAtStop_no_step` / `retAtStop_no_stepT`: a return to `Kstop` has no step;
  `callCont_eq_self`: `callCont` is the identity on call continuations.

The interface relation is `Plugged k0 s s'` (`s'` is `s` with `k0` plugged at the bottom of its
continuation), an equation `plugState k0 s = s'`.
-/

namespace SafeCompCert
namespace CsemDirect
namespace Bigstep

open CompCert
open CompCert.Smallstep
open CallRun

/-! ## Plugging a continuation at the bottom of another -/

/-- `plug k0 k`: the continuation `k` with `k0` in place of its bottom `Kstop`. -/
def plug (k0 : Cont) : Cont → Cont
  | .Kstop => k0
  | .Kdo k => .Kdo (plug k0 k)
  | .Kseq s k => .Kseq s (plug k0 k)
  | .Kifthenelse s1 s2 k => .Kifthenelse s1 s2 (plug k0 k)
  | .Kwhile1 r s k => .Kwhile1 r s (plug k0 k)
  | .Kwhile2 r s k => .Kwhile2 r s (plug k0 k)
  | .Kdowhile1 r s k => .Kdowhile1 r s (plug k0 k)
  | .Kdowhile2 r s k => .Kdowhile2 r s (plug k0 k)
  | .Kfor2 e2 s3 s k => .Kfor2 e2 s3 s (plug k0 k)
  | .Kfor3 e2 s3 s k => .Kfor3 e2 s3 s (plug k0 k)
  | .Kfor4 e2 s3 s k => .Kfor4 e2 s3 s (plug k0 k)
  | .Kswitch1 ls k => .Kswitch1 ls (plug k0 k)
  | .Kswitch2 k => .Kswitch2 (plug k0 k)
  | .Kreturn k => .Kreturn (plug k0 k)
  | .Kcall f e C ty k => .Kcall f e C ty (plug k0 k)

/-- `plugState k0 s`: the state `s` with `k0` plugged at the bottom of its continuation. -/
def plugState (k0 : Cont) : CState → CState
  | .State f s k e m => .State f s (plug k0 k) e m
  | .ExprState f a k e m => .ExprState f a (plug k0 k) e m
  | .Callstate fd args k m => .Callstate fd args (plug k0 k) m
  | .Returnstate v k m => .Returnstate v (plug k0 k) m
  | .Stuckstate => .Stuckstate

/-- `s'` is `s` with `k0` plugged at the bottom of its continuation. -/
abbrev Plugged (k0 : Cont) (s s' : CState) : Prop := plugState k0 s = s'

/-- `s` returns (a value, to continuation `k`). -/
abbrev RetAt (k : Cont) (s : CState) : Prop := ∃ v m, s = .Returnstate v k m

/-- `s` returns to the empty continuation. -/
abbrev RetAtStop (s : CState) : Prop := RetAt .Kstop s

/-- A call from `Kstop`, plugged: the same call from `k0`. -/
theorem plugged_kstop_callstate {k0 : Cont} {fd : CFundefC} {args : List Val} {m : Mem} :
    Plugged k0 (.Callstate fd args .Kstop m) (.Callstate fd args k0 m) := rfl

@[simp] theorem plug_stop (k : Cont) : plug .Kstop k = k := by
  induction k <;> simp_all [plug]

theorem sizeOf_le_plug (k0 : Cont) : ∀ k : Cont, sizeOf k0 ≤ sizeOf (plug k0 k) := by
  intro k
  induction k <;> simp only [plug] <;> simp <;> omega

/-- Plugging `k0` into `k` gives back `k0` only for `k = Kstop`. -/
theorem eq_stop_of_plug_eq {k0 k : Cont} (h : plug k0 k = k0) : k = .Kstop := by
  cases k with
  | Kstop => rfl
  | _ =>
      rename_i k'
      have hle := sizeOf_le_plug k0 k'
      have hs := congrArg sizeOf h
      simp only [plug] at hs
      simp at hs
      omega

theorem plugState_ret_inv {k0 : Cont} {s : CState} {v : Val} {m : Mem}
    (h : plugState k0 s = .Returnstate v k0 m) : s = .Returnstate v .Kstop m := by
  cases s with
  | Returnstate v' k m' =>
      simp only [plugState, CState.Returnstate.injEq] at h
      obtain ⟨rfl, hk, rfl⟩ := h
      rw [eq_stop_of_plug_eq hk]
  | _ => simp [plugState] at h

/-- The image of a state that does not return to `Kstop` does not return to `k0`. -/
theorem not_retAt_plug {k0 : Cont} {s : CState} (h : ¬ RetAtStop s) :
    ¬ RetAt k0 (plugState k0 s) := by
  rintro ⟨v, m, hv⟩
  exact h ⟨v, m, plugState_ret_inv hv⟩

/-! ## `callCont`, `isCallCont`, `findLabel` under `plug` -/

/-- `callCont` is the identity on call continuations. -/
theorem callCont_eq_self {k : Cont} (hk : isCallCont k = true) : callCont k = k := by
  cases k <;> first | rfl | simp [isCallCont] at hk

theorem isCallCont_plug {k0 : Cont} (hk0 : isCallCont k0 = true) (k : Cont) :
    isCallCont (plug k0 k) = isCallCont k := by
  cases k with
  | Kstop => simp only [plug]; rw [hk0]; rfl
  | _ => rfl

theorem callCont_plug {k0 : Cont} (hk0 : isCallCont k0 = true) :
    ∀ k : Cont, callCont (plug k0 k) = plug k0 (callCont k) := by
  intro k
  induction k <;> simp_all [plug, callCont, callCont_eq_self hk0]

/-- The second component of a label lookup, plugged. -/
def plugSnd (k0 : Cont) (r : Statement × Cont) : Statement × Cont := (r.1, plug k0 r.2)

mutual

theorem findLabel_plug (k0 : Cont) (lbl : Label) : ∀ (s : Statement) (k : Cont),
    findLabel lbl s (plug k0 k) = (findLabel lbl s k).map (plugSnd k0)
  | .Ssequence s1 s2, k => by
      have h1 := findLabel_plug k0 lbl s1 (.Kseq s2 k)
      have h2 := findLabel_plug k0 lbl s2 k
      simp only [plug] at h1
      rw [findLabel, findLabel, h1, h2]
      cases findLabel lbl s1 (.Kseq s2 k) <;> rfl
  | .Sifthenelse _ s1 s2, k => by
      have h1 := findLabel_plug k0 lbl s1 k
      have h2 := findLabel_plug k0 lbl s2 k
      rw [findLabel, findLabel, h1, h2]
      cases findLabel lbl s1 k <;> rfl
  | .Swhile a s1, k => by
      have h1 := findLabel_plug k0 lbl s1 (.Kwhile2 a s1 k)
      simp only [plug] at h1
      rw [findLabel, findLabel, h1]
  | .Sdowhile a s1, k => by
      have h1 := findLabel_plug k0 lbl s1 (.Kdowhile1 a s1 k)
      simp only [plug] at h1
      rw [findLabel, findLabel, h1]
  | .Sfor a1 a2 a3 s1, k => by
      have h1 := findLabel_plug k0 lbl a1 (.Kseq (.Sfor .Sskip a2 a3 s1) k)
      have h2 := findLabel_plug k0 lbl s1 (.Kfor3 a2 a3 s1 k)
      have h3 := findLabel_plug k0 lbl a3 (.Kfor4 a2 a3 s1 k)
      simp only [plug] at h1 h2 h3
      rw [findLabel, findLabel, h1, h2, h3]
      cases findLabel lbl a1 (.Kseq (.Sfor .Sskip a2 a3 s1) k) <;>
        cases findLabel lbl s1 (.Kfor3 a2 a3 s1 k) <;> rfl
  | .Sswitch _ sl, k => by
      have h1 := findLabelLs_plug k0 lbl sl (.Kswitch2 k)
      simp only [plug] at h1
      rw [findLabel, findLabel, h1]
  | .Slabel lbl' s', k => by
      have h1 := findLabel_plug k0 lbl s' k
      rw [findLabel, findLabel, h1]
      split <;> rfl
  | .Sskip, _ | .Sdo _, _ | .Sbreak, _ | .Scontinue, _ | .Sreturn _, _ | .Sgoto _, _ => by
      simp [findLabel]

theorem findLabelLs_plug (k0 : Cont) (lbl : Label) : ∀ (sl : LabeledStatements) (k : Cont),
    findLabelLs lbl sl (plug k0 k) = (findLabelLs lbl sl k).map (plugSnd k0)
  | .LSnil, _ => by simp [findLabelLs]
  | .LScons _ s sl', k => by
      have h1 := findLabel_plug k0 lbl s (.Kseq (seqOfLabeledStatement sl') k)
      have h2 := findLabelLs_plug k0 lbl sl' k
      simp only [plug] at h1
      rw [findLabelLs, findLabelLs, h1, h2]
      cases findLabel lbl s (.Kseq (seqOfLabeledStatement sl') k) <;> rfl

end

/-! ## No step from a return to `Kstop` -/

theorem retAtStop_no_step {S : ExtSpec} {ge : CGenv} {s : CState} (h : RetAtStop s)
    {t : Trace} {s' : CState} : ¬ Step S ge s t s' := by
  obtain ⟨v, m, rfl⟩ := h
  rintro (h | h) <;> cases h

theorem retAtStop_no_stepT {S : ExtSpec} {ge : CGenv} {s : CState} (h : RetAtStop s)
    {t : Trace} {s' : CState} : ¬ Cstrategy.Step S ge s t s' := by
  obtain ⟨v, m, rfl⟩ := h
  rintro (h | h) <;> cases h

/-! ## Steps under `plug` -/

section Steps

variable {S : ExtSpec} {ge : CGenv} {k0 : Cont}

/-- Csem expression steps do not look at the continuation. -/
theorem estep_plug {s₁ s₂ : CState} {t : Trace} (h : Estep S ge s₁ t s₂) :
    Estep S ge (plugState k0 s₁) t (plugState k0 s₂) := by
  cases h with
  | step_lred C f a k e m a' m' h1 h2 => exact .step_lred C f a _ e m a' m' h1 h2
  | step_rred C f a k e m t a' m' h1 h2 => exact .step_rred C f a _ e m t a' m' h1 h2
  | step_call C f a k e m fd vargs ty h1 h2 => exact .step_call C f a _ e m fd vargs ty h1 h2
  | step_stuck C f a k e m K h1 h2 => exact .step_stuck C f a _ e m K h1 h2

/-- Cstrategy expression steps do not look at the continuation. -/
theorem estepT_plug {s₁ s₂ : CState} {t : Trace} (h : Cstrategy.Estep S ge s₁ t s₂) :
    Cstrategy.Estep S ge (plugState k0 s₁) t (plugState k0 s₂) := by
  cases h with
  | step_expr f r k e m v ty h1 h2 h3 => exact .step_expr f r _ e m v ty h1 h2 h3
  | step_rvalof_volatile f C l ty k e m b ofs bf t v h1 h2 h3 h4 h5 =>
      exact .step_rvalof_volatile f C l ty _ e m b ofs bf t v h1 h2 h3 h4 h5
  | step_seqand_true f C r1 r2 ty k e m v h1 h2 h3 =>
      exact .step_seqand_true f C r1 r2 ty _ e m v h1 h2 h3
  | step_seqand_false f C r1 r2 ty k e m v h1 h2 h3 =>
      exact .step_seqand_false f C r1 r2 ty _ e m v h1 h2 h3
  | step_seqor_true f C r1 r2 ty k e m v h1 h2 h3 =>
      exact .step_seqor_true f C r1 r2 ty _ e m v h1 h2 h3
  | step_seqor_false f C r1 r2 ty k e m v h1 h2 h3 =>
      exact .step_seqor_false f C r1 r2 ty _ e m v h1 h2 h3
  | step_condition f C r1 r2 r3 ty k e m v b h1 h2 h3 =>
      exact .step_condition f C r1 r2 r3 ty _ e m v b h1 h2 h3
  | step_assign f C l r ty k e m b ofs bf v v1 t m' v' h1 h2 h3 h4 h5 h6 =>
      exact .step_assign f C l r ty _ e m b ofs bf v v1 t m' v' h1 h2 h3 h4 h5 h6
  | step_assignop f C op l r tyres ty k e m b ofs bf v1 v2 v3 v4 t1 t2 m' v' t
      h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      exact .step_assignop f C op l r tyres ty _ e m b ofs bf v1 v2 v3 v4 t1 t2 m' v' t
        h1 h2 h3 h4 h5 h6 h7 h8 h9
  | step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1 v2 t h1 h2 h3 h4 h5 h6 =>
      exact .step_assignop_stuck f C op l r tyres ty _ e m b ofs bf v1 v2 t h1 h2 h3 h4 h5 h6
  | step_postincr f C id l ty k e m b ofs bf v1 v2 v3 t1 t2 m' v' t h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact .step_postincr f C id l ty _ e m b ofs bf v1 v2 v3 t1 t2 m' v' t
        h1 h2 h3 h4 h5 h6 h7 h8
  | step_postincr_stuck f C id l ty k e m b ofs bf v1 t h1 h2 h3 h4 h5 =>
      exact .step_postincr_stuck f C id l ty _ e m b ofs bf v1 t h1 h2 h3 h4 h5
  | step_comma f C r1 r2 ty k e m v h1 h2 h3 => exact .step_comma f C r1 r2 ty _ e m v h1 h2 h3
  | step_paren f C r tycast ty k e m v1 v h1 h2 h3 =>
      exact .step_paren f C r tycast ty _ e m v1 v h1 h2 h3
  | step_call f C rf rargs ty k e m targs tres cconv vf vargs fd h1 h2 h3 h4 h5 h6 =>
      exact .step_call f C rf rargs ty _ e m targs tres cconv vf vargs fd h1 h2 h3 h4 h5 h6
  | step_builtin f C ef tyargs rargs ty k e m vargs t vres m' h1 h2 h3 =>
      exact .step_builtin f C ef tyargs rargs ty _ e m vargs t vres m' h1 h2 h3

/-- Statement, call and return steps, under a call continuation `k0`. -/
theorem sstep_plug (hk0 : isCallCont k0 = true) {s₁ s₂ : CState} {t : Trace}
    (h : Sstep S ge s₁ t s₂) : Sstep S ge (plugState k0 s₁) t (plugState k0 s₂) := by
  cases h with
  | step_return_0 f k e m m' h1 =>
      simp only [plugState]
      rw [← callCont_plug hk0]
      exact .step_return_0 f _ e m m' h1
  | step_return_2 f v1 ty k e m v2 m' h1 h2 =>
      simp only [plugState]
      rw [← callCont_plug hk0]
      exact .step_return_2 f v1 ty _ e m v2 m' h1 h2
  | step_skip_call f k e m m' h1 h2 =>
      exact .step_skip_call f _ e m m' (by rw [isCallCont_plug hk0]; exact h1) h2
  | step_goto f lbl k e m s' k' h1 =>
      refine .step_goto f lbl _ e m s' (plug k0 k') ?_
      rw [callCont_plug hk0, findLabel_plug, h1]
      rfl
  | _ => constructor <;> assumption

theorem step_plug' (hk0 : isCallCont k0 = true) {s₁ s₂ : CState} {t : Trace}
    (h : Step S ge s₁ t s₂) : Step S ge (plugState k0 s₁) t (plugState k0 s₂) :=
  h.imp estep_plug (sstep_plug hk0)

theorem stepT_plug' (hk0 : isCallCont k0 = true) {s₁ s₂ : CState} {t : Trace}
    (h : Cstrategy.Step S ge s₁ t s₂) :
    Cstrategy.Step S ge (plugState k0 s₁) t (plugState k0 s₂) :=
  h.imp estepT_plug (sstep_plug hk0)

/-- **Extension.** A Csem step of `s₁` is a step of its image under `plug k0`. -/
theorem step_plug (hk0 : isCallCont k0 = true) {s₁ s₁' s₂ : CState} {t : Trace}
    (he : Plugged k0 s₁ s₁') (h : Step S ge s₁ t s₂) :
    ∃ s₂', Step S ge s₁' t s₂' ∧ Plugged k0 s₂ s₂' :=
  ⟨_, he ▸ step_plug' hk0 h, rfl⟩

/-- **Extension**, Cstrategy. -/
theorem stepT_plug (hk0 : isCallCont k0 = true) {s₁ s₁' s₂ : CState} {t : Trace}
    (he : Plugged k0 s₁ s₁') (h : Cstrategy.Step S ge s₁ t s₂) :
    ∃ s₂', Cstrategy.Step S ge s₁' t s₂' ∧ Plugged k0 s₂ s₂' :=
  ⟨_, he ▸ stepT_plug' hk0 h, rfl⟩

/-! ### Reflection -/

/-- Csem expression steps of a plugged expression state. -/
theorem estep_unplug {f : Function} {a : Expr} {k : Cont} {e : CEnv} {m : Mem} {t : Trace}
    {s₂' : CState} (h : Estep S ge (.ExprState f a (plug k0 k) e m) t s₂') :
    ∃ s₂, Estep S ge (.ExprState f a k e m) t s₂ ∧ Plugged k0 s₂ s₂' := by
  cases h with
  | step_lred C f a _ e m a' m' h1 h2 => exact ⟨_, .step_lred C f a k e m a' m' h1 h2, rfl⟩
  | step_rred C f a _ e m t a' m' h1 h2 => exact ⟨_, .step_rred C f a k e m t a' m' h1 h2, rfl⟩
  | step_call C f a _ e m fd vargs ty h1 h2 =>
      exact ⟨_, .step_call C f a k e m fd vargs ty h1 h2, rfl⟩
  | step_stuck C f a _ e m K h1 h2 => exact ⟨_, .step_stuck C f a k e m K h1 h2, rfl⟩

/-- Cstrategy expression steps of a plugged expression state. -/
theorem estepT_unplug {f : Function} {a : Expr} {k : Cont} {e : CEnv} {m : Mem} {t : Trace}
    {s₂' : CState} (h : Cstrategy.Estep S ge (.ExprState f a (plug k0 k) e m) t s₂') :
    ∃ s₂, Cstrategy.Estep S ge (.ExprState f a k e m) t s₂ ∧ Plugged k0 s₂ s₂' := by
  cases h with
  | step_expr f _ _ e m v ty h1 h2 h3 => exact ⟨_, .step_expr f a k e m v ty h1 h2 h3, rfl⟩
  | step_rvalof_volatile f C l ty _ e m b ofs bf t v h1 h2 h3 h4 h5 =>
      exact ⟨_, .step_rvalof_volatile f C l ty k e m b ofs bf t v h1 h2 h3 h4 h5, rfl⟩
  | step_seqand_true f C r1 r2 ty _ e m v h1 h2 h3 =>
      exact ⟨_, .step_seqand_true f C r1 r2 ty k e m v h1 h2 h3, rfl⟩
  | step_seqand_false f C r1 r2 ty _ e m v h1 h2 h3 =>
      exact ⟨_, .step_seqand_false f C r1 r2 ty k e m v h1 h2 h3, rfl⟩
  | step_seqor_true f C r1 r2 ty _ e m v h1 h2 h3 =>
      exact ⟨_, .step_seqor_true f C r1 r2 ty k e m v h1 h2 h3, rfl⟩
  | step_seqor_false f C r1 r2 ty _ e m v h1 h2 h3 =>
      exact ⟨_, .step_seqor_false f C r1 r2 ty k e m v h1 h2 h3, rfl⟩
  | step_condition f C r1 r2 r3 ty _ e m v b h1 h2 h3 =>
      exact ⟨_, .step_condition f C r1 r2 r3 ty k e m v b h1 h2 h3, rfl⟩
  | step_assign f C l r ty _ e m b ofs bf v v1 t m' v' h1 h2 h3 h4 h5 h6 =>
      exact ⟨_, .step_assign f C l r ty k e m b ofs bf v v1 t m' v' h1 h2 h3 h4 h5 h6, rfl⟩
  | step_assignop f C op l r tyres ty _ e m b ofs bf v1 v2 v3 v4 t1 t2 m' v' t
      h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      exact ⟨_, .step_assignop f C op l r tyres ty k e m b ofs bf v1 v2 v3 v4 t1 t2 m' v' t
        h1 h2 h3 h4 h5 h6 h7 h8 h9, rfl⟩
  | step_assignop_stuck f C op l r tyres ty _ e m b ofs bf v1 v2 t h1 h2 h3 h4 h5 h6 =>
      exact ⟨_, .step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1 v2 t
        h1 h2 h3 h4 h5 h6, rfl⟩
  | step_postincr f C id l ty _ e m b ofs bf v1 v2 v3 t1 t2 m' v' t h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact ⟨_, .step_postincr f C id l ty k e m b ofs bf v1 v2 v3 t1 t2 m' v' t
        h1 h2 h3 h4 h5 h6 h7 h8, rfl⟩
  | step_postincr_stuck f C id l ty _ e m b ofs bf v1 t h1 h2 h3 h4 h5 =>
      exact ⟨_, .step_postincr_stuck f C id l ty k e m b ofs bf v1 t h1 h2 h3 h4 h5, rfl⟩
  | step_comma f C r1 r2 ty _ e m v h1 h2 h3 =>
      exact ⟨_, .step_comma f C r1 r2 ty k e m v h1 h2 h3, rfl⟩
  | step_paren f C r tycast ty _ e m v1 v h1 h2 h3 =>
      exact ⟨_, .step_paren f C r tycast ty k e m v1 v h1 h2 h3, rfl⟩
  | step_call f C rf rargs ty _ e m targs tres cconv vf vargs fd h1 h2 h3 h4 h5 h6 =>
      exact ⟨_, .step_call f C rf rargs ty k e m targs tres cconv vf vargs fd
        h1 h2 h3 h4 h5 h6, rfl⟩
  | step_builtin f C ef tyargs rargs ty _ e m vargs t vres m' h1 h2 h3 =>
      exact ⟨_, .step_builtin f C ef tyargs rargs ty k e m vargs t vres m' h1 h2 h3, rfl⟩

/-! ### Shapes of plugged states -/

theorem plugState_inv_State {s : CState} {f : Function} {st : Statement} {K : Cont} {e : CEnv}
    {m : Mem} (h : plugState k0 s = .State f st K e m) :
    ∃ k, s = .State f st k e m ∧ plug k0 k = K := by
  cases s <;> simp only [plugState, reduceCtorEq] at h
  cases h
  exact ⟨_, rfl, rfl⟩

theorem plugState_inv_ExprState {s : CState} {f : Function} {a : Expr} {K : Cont} {e : CEnv}
    {m : Mem} (h : plugState k0 s = .ExprState f a K e m) :
    ∃ k, s = .ExprState f a k e m ∧ plug k0 k = K := by
  cases s <;> simp only [plugState, reduceCtorEq] at h
  cases h
  exact ⟨_, rfl, rfl⟩

theorem plugState_inv_Callstate {s : CState} {fd : CFundefC} {args : List Val} {K : Cont}
    {m : Mem} (h : plugState k0 s = .Callstate fd args K m) :
    ∃ k, s = .Callstate fd args k m ∧ plug k0 k = K := by
  cases s <;> simp only [plugState, reduceCtorEq] at h
  cases h
  exact ⟨_, rfl, rfl⟩

theorem plugState_inv_Returnstate {s : CState} {v : Val} {K : Cont} {m : Mem}
    (h : plugState k0 s = .Returnstate v K m) :
    ∃ k, s = .Returnstate v k m ∧ plug k0 k = K := by
  cases s <;> simp only [plugState, reduceCtorEq] at h
  cases h
  exact ⟨_, rfl, rfl⟩

set_option hygiene false in
/-- Invert `plug k0 k = K` for a continuation `K` with a non-call head (`k0` being a call
continuation, `k` is not `Kstop`), then close the goal with `tac`. -/
local macro "unplug_head " k:ident h:ident " => " tac:tacticSeq : tactic =>
  `(tactic| (cases $k:ident <;> simp only [plug] at $h:ident <;> cases $h:ident <;>
      first | (simp [isCallCont] at hk0; done) | ($tac)))

/-- Statement, call and return steps of a plugged state (not a return to `Kstop`). -/
theorem sstep_unplug (hk0 : isCallCont k0 = true) {s₁ s₂' : CState} {t : Trace}
    (hnr : ¬ RetAtStop s₁) (h : Sstep S ge (plugState k0 s₁) t s₂') :
    ∃ s₂, Sstep S ge s₁ t s₂ ∧ Plugged k0 s₂ s₂' := by
  generalize hs : plugState k0 s₁ = s₁' at h
  cases h with
  | step_do_1 =>
      obtain ⟨k, rfl, rfl⟩ := plugState_inv_State hs
      exact ⟨_, .step_do_1 _ _ _ _ _, rfl⟩
  | step_do_2 =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_ExprState hs
      unplug_head kk hK => exact ⟨_, .step_do_2 _ _ _ _ _ _, rfl⟩
  | step_seq =>
      obtain ⟨k, rfl, rfl⟩ := plugState_inv_State hs
      exact ⟨_, .step_seq _ _ _ _ _ _, rfl⟩
  | step_skip_seq =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_State hs
      unplug_head kk hK => exact ⟨_, .step_skip_seq _ _ _ _ _, rfl⟩
  | step_continue_seq =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_State hs
      unplug_head kk hK => exact ⟨_, .step_continue_seq _ _ _ _ _, rfl⟩
  | step_break_seq =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_State hs
      unplug_head kk hK => exact ⟨_, .step_break_seq _ _ _ _ _, rfl⟩
  | step_ifthenelse_1 =>
      obtain ⟨k, rfl, rfl⟩ := plugState_inv_State hs
      exact ⟨_, .step_ifthenelse_1 _ _ _ _ _ _ _, rfl⟩
  | step_ifthenelse_2 =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_ExprState hs
      unplug_head kk hK => exact ⟨_, .step_ifthenelse_2 _ _ _ _ _ _ _ _ _ ‹_›, rfl⟩
  | step_while =>
      obtain ⟨k, rfl, rfl⟩ := plugState_inv_State hs
      exact ⟨_, .step_while _ _ _ _ _ _, rfl⟩
  | step_while_false =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_ExprState hs
      unplug_head kk hK => exact ⟨_, .step_while_false _ _ _ _ _ _ _ _ ‹_›, rfl⟩
  | step_while_true =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_ExprState hs
      unplug_head kk hK => exact ⟨_, .step_while_true _ _ _ _ _ _ _ _ ‹_›, rfl⟩
  | step_skip_or_continue_while =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_State hs
      unplug_head kk hK => exact ⟨_, .step_skip_or_continue_while _ _ _ _ _ _ _ ‹_›, rfl⟩
  | step_break_while =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_State hs
      unplug_head kk hK => exact ⟨_, .step_break_while _ _ _ _ _ _, rfl⟩
  | step_dowhile =>
      obtain ⟨k, rfl, rfl⟩ := plugState_inv_State hs
      exact ⟨_, .step_dowhile _ _ _ _ _ _, rfl⟩
  | step_skip_or_continue_dowhile =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_State hs
      unplug_head kk hK => exact ⟨_, .step_skip_or_continue_dowhile _ _ _ _ _ _ _ ‹_›, rfl⟩
  | step_dowhile_false =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_ExprState hs
      unplug_head kk hK => exact ⟨_, .step_dowhile_false _ _ _ _ _ _ _ _ ‹_›, rfl⟩
  | step_dowhile_true =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_ExprState hs
      unplug_head kk hK => exact ⟨_, .step_dowhile_true _ _ _ _ _ _ _ _ ‹_›, rfl⟩
  | step_break_dowhile =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_State hs
      unplug_head kk hK => exact ⟨_, .step_break_dowhile _ _ _ _ _ _, rfl⟩
  | step_for_start =>
      obtain ⟨k, rfl, rfl⟩ := plugState_inv_State hs
      exact ⟨_, .step_for_start _ _ _ _ _ _ _ _ ‹_›, rfl⟩
  | step_for =>
      obtain ⟨k, rfl, rfl⟩ := plugState_inv_State hs
      exact ⟨_, .step_for _ _ _ _ _ _ _, rfl⟩
  | step_for_false =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_ExprState hs
      unplug_head kk hK => exact ⟨_, .step_for_false _ _ _ _ _ _ _ _ _ ‹_›, rfl⟩
  | step_for_true =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_ExprState hs
      unplug_head kk hK => exact ⟨_, .step_for_true _ _ _ _ _ _ _ _ _ ‹_›, rfl⟩
  | step_skip_or_continue_for3 =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_State hs
      unplug_head kk hK => exact ⟨_, .step_skip_or_continue_for3 _ _ _ _ _ _ _ _ ‹_›, rfl⟩
  | step_break_for3 =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_State hs
      unplug_head kk hK => exact ⟨_, .step_break_for3 _ _ _ _ _ _ _, rfl⟩
  | step_skip_for4 =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_State hs
      unplug_head kk hK => exact ⟨_, .step_skip_for4 _ _ _ _ _ _ _, rfl⟩
  | step_return_0 f _ e m m' hfree =>
      obtain ⟨k, rfl, rfl⟩ := plugState_inv_State hs
      refine ⟨_, .step_return_0 f k e m m' hfree, ?_⟩
      simp only [Plugged, plugState, callCont_plug hk0]
  | step_return_1 =>
      obtain ⟨k, rfl, rfl⟩ := plugState_inv_State hs
      exact ⟨_, .step_return_1 _ _ _ _ _, rfl⟩
  | step_return_2 f v1 ty _ e m v2 m' hcast hfree =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_ExprState hs
      unplug_head kk hK =>
        (refine ⟨_, .step_return_2 f v1 ty _ e m v2 m' hcast hfree, ?_⟩
         simp only [Plugged, plugState, callCont_plug hk0])
  | step_skip_call f _ e m m' hcall hfree =>
      obtain ⟨k, rfl, rfl⟩ := plugState_inv_State hs
      rw [isCallCont_plug hk0] at hcall
      exact ⟨_, .step_skip_call f k e m m' hcall hfree, rfl⟩
  | step_switch =>
      obtain ⟨k, rfl, rfl⟩ := plugState_inv_State hs
      exact ⟨_, .step_switch _ _ _ _ _ _, rfl⟩
  | step_expr_switch =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_ExprState hs
      unplug_head kk hK => exact ⟨_, .step_expr_switch _ _ _ _ _ _ _ _ ‹_›, rfl⟩
  | step_skip_break_switch =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_State hs
      unplug_head kk hK => exact ⟨_, .step_skip_break_switch _ _ _ _ _ ‹_›, rfl⟩
  | step_continue_switch =>
      obtain ⟨kk, rfl, hK⟩ := plugState_inv_State hs
      unplug_head kk hK => exact ⟨_, .step_continue_switch _ _ _ _, rfl⟩
  | step_label =>
      obtain ⟨k, rfl, rfl⟩ := plugState_inv_State hs
      exact ⟨_, .step_label _ _ _ _ _ _, rfl⟩
  | step_goto f lbl _ e m s' K' hfind =>
      obtain ⟨k, rfl, rfl⟩ := plugState_inv_State hs
      rw [callCont_plug hk0, findLabel_plug] at hfind
      obtain ⟨⟨s'', k''⟩, hfind', heq⟩ := Option.map_eq_some_iff.1 hfind
      cases heq
      exact ⟨_, .step_goto f lbl k e m s'' k'' hfind', rfl⟩
  | step_internal_function =>
      obtain ⟨k, rfl, rfl⟩ := plugState_inv_Callstate hs
      exact ⟨_, .step_internal_function _ _ _ _ _ _ _ ‹_› ‹_› ‹_›, rfl⟩
  | step_external_function =>
      obtain ⟨k, rfl, rfl⟩ := plugState_inv_Callstate hs
      exact ⟨_, .step_external_function _ _ _ _ _ _ _ _ _ _ ‹_›, rfl⟩
  | step_returnstate v f e C ty K m =>
      obtain ⟨k, rfl, hK⟩ := plugState_inv_Returnstate hs
      cases k <;> simp only [plug] at hK <;> cases hK
      · exact absurd ⟨v, m, rfl⟩ hnr
      · exact ⟨_, .step_returnstate _ _ _ _ _ _ _, rfl⟩

/-- **Reflection.** A Csem step of the image of `s₁` under `plug k0` comes from a step of `s₁`,
when `s₁` is not a return to `Kstop`. -/
theorem step_unplug (hk0 : isCallCont k0 = true) {s₁ s₁' s₂' : CState} {t : Trace}
    (he : Plugged k0 s₁ s₁') (hnr : ¬ RetAtStop s₁) (h : Step S ge s₁' t s₂') :
    ∃ s₂, Step S ge s₁ t s₂ ∧ Plugged k0 s₂ s₂' := by
  subst he
  rcases h with h | h
  · cases s₁ with
    | ExprState f a k e m =>
        obtain ⟨s₂, h₂, he₂⟩ := estep_unplug h
        exact ⟨s₂, .inl h₂, he₂⟩
    | _ => cases h
  · obtain ⟨s₂, h₂, he₂⟩ := sstep_unplug hk0 hnr h
    exact ⟨s₂, .inr h₂, he₂⟩

/-- **Reflection**, Cstrategy. -/
theorem stepT_unplug (hk0 : isCallCont k0 = true) {s₁ s₁' s₂' : CState} {t : Trace}
    (he : Plugged k0 s₁ s₁') (hnr : ¬ RetAtStop s₁) (h : Cstrategy.Step S ge s₁' t s₂') :
    ∃ s₂, Cstrategy.Step S ge s₁ t s₂ ∧ Plugged k0 s₂ s₂' := by
  subst he
  rcases h with h | h
  · cases s₁ with
    | ExprState f a k e m =>
        obtain ⟨s₂, h₂, he₂⟩ := estepT_unplug h
        exact ⟨s₂, .inl h₂, he₂⟩
    | _ => cases h
  · obtain ⟨s₂, h₂, he₂⟩ := sstep_unplug hk0 hnr h
    exact ⟨s₂, .inr h₂, he₂⟩

end Steps

/-! ## Runs of a call, from `Kstop` and from any call continuation -/

section Runs

variable {step : CState → Trace → CState → Prop} {k0 : Cont}

/-- A first-stop run to the returns to `Kstop`, mapped by `plug k0`, is a first-stop run to
the returns to `k0` (any step relation preserved by `plug k0`). -/
theorem runUntil_plug
    (hext : ∀ s₁ t s₂, step s₁ t s₂ → step (plugState k0 s₁) t (plugState k0 s₂))
    {a b : CState} {t : Trace} (h : RunUntil step RetAtStop a t b) :
    RunUntil step (RetAt k0) (plugState k0 a) t (plugState k0 b) := by
  induction h with
  | done s hs =>
      obtain ⟨v, m, rfl⟩ := hs
      exact .done _ ⟨v, m, rfl⟩
  | step hns hs _ ih => exact .step (not_retAt_plug hns) (hext _ _ _ hs) ih

/-- A first-stop run to the returns to `k0` from the image of a state is the image of a
first-stop run to the returns to `Kstop` (any step relation reflected by `plug k0` away from
the returns to `Kstop`). -/
theorem runUntil_unplug
    (hrefl : ∀ s₁ t s₂', ¬ RetAtStop s₁ → step (plugState k0 s₁) t s₂' →
      ∃ s₂, step s₁ t s₂ ∧ plugState k0 s₂ = s₂')
    {a b : CState} {t : Trace} (h : RunUntil step (RetAt k0) a t b) :
    ∀ {s : CState}, plugState k0 s = a →
      ∃ s', plugState k0 s' = b ∧ RunUntil step RetAtStop s t s' := by
  induction h with
  | done x hx =>
      intro s hsx
      subst hsx
      obtain ⟨v, m, hv⟩ := hx
      exact ⟨s, rfl, .done _ ⟨v, m, plugState_ret_inv hv⟩⟩
  | step hns hs _ ih =>
      intro s hsx
      subst hsx
      have hnr : ¬ RetAtStop s := fun ⟨v, m, hv⟩ => hns ⟨v, m, by rw [hv]; rfl⟩
      obtain ⟨s₂, hs₂, rfl⟩ := hrefl _ _ _ hnr hs
      obtain ⟨s', hs', hrun⟩ := ih rfl
      exact ⟨s', hs', .step hnr hs₂ hrun⟩

end Runs

section Calls

variable {S : ExtSpec} {ge : CGenv} {k : Cont}

/-- The run of a call from `Kstop` up to its return is a run of the same call from any call
continuation `k` up to its return to `k`. -/
theorem runUntil_plug_call (hk : isCallCont k = true) {fd : CFundefC} {args : List Val}
    {m m' : Mem} {t : Trace} {v : Val}
    (h : RunUntil (Step S ge) (fun s => ∃ v m', s = .Returnstate v .Kstop m')
      (.Callstate fd args .Kstop m) t (.Returnstate v .Kstop m')) :
    RunUntil (Step S ge) (fun s => ∃ v m', s = .Returnstate v k m')
      (.Callstate fd args k m) t (.Returnstate v k m') :=
  runUntil_plug (step := Step S ge) (k0 := k) (fun _ _ _ hs => step_plug' hk hs) h

/-- `runUntil_plug_call`, Cstrategy. -/
theorem runUntilT_plug_call (hk : isCallCont k = true) {fd : CFundefC} {args : List Val}
    {m m' : Mem} {t : Trace} {v : Val}
    (h : RunUntil (Cstrategy.Step S ge) (fun s => ∃ v m', s = .Returnstate v .Kstop m')
      (.Callstate fd args .Kstop m) t (.Returnstate v .Kstop m')) :
    RunUntil (Cstrategy.Step S ge) (fun s => ∃ v m', s = .Returnstate v k m')
      (.Callstate fd args k m) t (.Returnstate v k m') :=
  runUntil_plug (step := Cstrategy.Step S ge) (k0 := k) (fun _ _ _ hs => stepT_plug' hk hs) h

/-- Conversely, the run of a call from a call continuation `k` up to its return to `k` is a run
of the same call from `Kstop` up to its return. -/
theorem runUntil_unplug_call (hk : isCallCont k = true) {fd : CFundefC} {args : List Val}
    {m m' : Mem} {t : Trace} {v : Val}
    (h : RunUntil (Step S ge) (fun s => ∃ v m', s = .Returnstate v k m')
      (.Callstate fd args k m) t (.Returnstate v k m')) :
    RunUntil (Step S ge) (fun s => ∃ v m', s = .Returnstate v .Kstop m')
      (.Callstate fd args .Kstop m) t (.Returnstate v .Kstop m') := by
  obtain ⟨s', hs', hrun⟩ := runUntil_unplug (step := Step S ge) (k0 := k)
    (fun _ _ _ hnr hs => step_unplug hk rfl hnr hs) h (s := .Callstate fd args .Kstop m) rfl
  rw [plugState_ret_inv hs'] at hrun
  exact hrun

end Calls

end Bigstep
end CsemDirect
end SafeCompCert
