/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.InertDebtExpr
import SafeCompCert.ConfluentReflection

/-!
# Inert debt, continuation level (R2 spike, U6b)

`Ahead j b a`: state `a` is `b` with `j` inert reductions already performed,
in the current expression or inside the evaluation contexts of `Kcall`
frames.  The relation is built from a generic congruence on continuations
(`ContRel R`) and on states (`StateRel Rx R`), so that one frame-transfer
lemma for the 38 `Sstep` rules (`sstep_transfer`) serves both directions:
`Ahead` itself (b steps, a follows) and its flip (a steps, b follows).

Main results:

* `ahead_transport : Ahead j b a → BadN n b → ∃ m ≤ n, BadN m a`;
* `behind_transport : Ahead j b a → BadN n a → ∃ m ≤ n + j, BadN m b`

for the whole-program Csem semantics.  Neither needs an invariant: inert
reductions are memory independent and never stuck.
-/

namespace SafeCompCert
namespace InertDebt

open CompCert
open CompCert.Smallstep
open CsemPositions

/-! ## Generic congruences -/

/-- Congruence on continuations; `Kcall` frames carry a debt `R e j₁` on
their evaluation context, uniformly in the returned value. -/
inductive ContRel (R : CEnv → Nat → Expr → Expr → Prop) : Nat → Cont → Cont → Prop where
  | kstop : ContRel R 0 .Kstop .Kstop
  | kdo {j k₁ k₂} : ContRel R j k₁ k₂ → ContRel R j (.Kdo k₁) (.Kdo k₂)
  | kseq {j s k₁ k₂} : ContRel R j k₁ k₂ → ContRel R j (.Kseq s k₁) (.Kseq s k₂)
  | kifthenelse {j s1 s2 k₁ k₂} : ContRel R j k₁ k₂ →
      ContRel R j (.Kifthenelse s1 s2 k₁) (.Kifthenelse s1 s2 k₂)
  | kwhile1 {j r s k₁ k₂} : ContRel R j k₁ k₂ → ContRel R j (.Kwhile1 r s k₁) (.Kwhile1 r s k₂)
  | kwhile2 {j r s k₁ k₂} : ContRel R j k₁ k₂ → ContRel R j (.Kwhile2 r s k₁) (.Kwhile2 r s k₂)
  | kdowhile1 {j r s k₁ k₂} : ContRel R j k₁ k₂ →
      ContRel R j (.Kdowhile1 r s k₁) (.Kdowhile1 r s k₂)
  | kdowhile2 {j r s k₁ k₂} : ContRel R j k₁ k₂ →
      ContRel R j (.Kdowhile2 r s k₁) (.Kdowhile2 r s k₂)
  | kfor2 {j e2 s3 s k₁ k₂} : ContRel R j k₁ k₂ →
      ContRel R j (.Kfor2 e2 s3 s k₁) (.Kfor2 e2 s3 s k₂)
  | kfor3 {j e2 s3 s k₁ k₂} : ContRel R j k₁ k₂ →
      ContRel R j (.Kfor3 e2 s3 s k₁) (.Kfor3 e2 s3 s k₂)
  | kfor4 {j e2 s3 s k₁ k₂} : ContRel R j k₁ k₂ →
      ContRel R j (.Kfor4 e2 s3 s k₁) (.Kfor4 e2 s3 s k₂)
  | kswitch1 {j ls k₁ k₂} : ContRel R j k₁ k₂ → ContRel R j (.Kswitch1 ls k₁) (.Kswitch1 ls k₂)
  | kswitch2 {j k₁ k₂} : ContRel R j k₁ k₂ → ContRel R j (.Kswitch2 k₁) (.Kswitch2 k₂)
  | kreturn {j k₁ k₂} : ContRel R j k₁ k₂ → ContRel R j (.Kreturn k₁) (.Kreturn k₂)
  | kcall {j₁ j₂ f e C₁ C₂ ty k₁ k₂} :
      (∀ v, R e j₁ (C₁ (.Eval v ty)) (C₂ (.Eval v ty))) → ContRel R j₂ k₁ k₂ →
      ContRel R (j₁ + j₂) (.Kcall f e C₁ ty k₁) (.Kcall f e C₂ ty k₂)

/-- Congruence on states; the current expression is related by `Rx`. -/
inductive StateRel (Rx R : CEnv → Nat → Expr → Expr → Prop) : Nat → CState → CState → Prop where
  | state {j f s k₁ k₂ e m} : ContRel R j k₁ k₂ →
      StateRel Rx R j (.State f s k₁ e m) (.State f s k₂ e m)
  | expr {j₁ j₂ f a₁ a₂ k₁ k₂ e m} : Rx e j₁ a₁ a₂ → ContRel R j₂ k₁ k₂ →
      StateRel Rx R (j₁ + j₂) (.ExprState f a₁ k₁ e m) (.ExprState f a₂ k₂ e m)
  | call {j fd vs k₁ k₂ m} : ContRel R j k₁ k₂ →
      StateRel Rx R j (.Callstate fd vs k₁ m) (.Callstate fd vs k₂ m)
  | ret {j v k₁ k₂ m} : ContRel R j k₁ k₂ →
      StateRel Rx R j (.Returnstate v k₁ m) (.Returnstate v k₂ m)
  | stuck : StateRel Rx R 0 .Stuckstate .Stuckstate

/-- Reversed relation. -/
def Flip (R : CEnv → Nat → Expr → Expr → Prop) : CEnv → Nat → Expr → Expr → Prop :=
  fun e j a b => R e j b a

/-- Debt-free expression component. -/
def Eq0 : CEnv → Nat → Expr → Expr → Prop := fun _ j a b => j = 0 ∧ a = b

section Generic

variable {R Rx : CEnv → Nat → Expr → Expr → Prop}

theorem ContRel.flip {j : Nat} {k₁ k₂ : Cont} (h : ContRel R j k₁ k₂) :
    ContRel (Flip R) j k₂ k₁ := by
  induction h with
  | kstop => exact .kstop
  | kcall hC _ ih => exact .kcall (fun v => hC v) ih
  | kdo _ ih => exact .kdo ih
  | kseq _ ih => exact .kseq ih
  | kifthenelse _ ih => exact .kifthenelse ih
  | kwhile1 _ ih => exact .kwhile1 ih
  | kwhile2 _ ih => exact .kwhile2 ih
  | kdowhile1 _ ih => exact .kdowhile1 ih
  | kdowhile2 _ ih => exact .kdowhile2 ih
  | kfor2 _ ih => exact .kfor2 ih
  | kfor3 _ ih => exact .kfor3 ih
  | kfor4 _ ih => exact .kfor4 ih
  | kswitch1 _ ih => exact .kswitch1 ih
  | kswitch2 _ ih => exact .kswitch2 ih
  | kreturn _ ih => exact .kreturn ih

theorem ContRel.unflip {j : Nat} {k₁ k₂ : Cont} (h : ContRel (Flip R) j k₁ k₂) :
    ContRel R j k₂ k₁ :=
  h.flip

theorem StateRel.flip {j : Nat} {x y : CState} (h : StateRel Rx R j x y) :
    StateRel (Flip Rx) (Flip R) j y x := by
  cases h with
  | state hk => exact .state hk.flip
  | expr hx hk => exact .expr hx hk.flip
  | call hk => exact .call hk.flip
  | ret hk => exact .ret hk.flip
  | stuck => exact .stuck

theorem StateRel.unflip {j : Nat} {x y : CState} (h : StateRel (Flip Rx) (Flip R) j x y) :
    StateRel Rx R j y x :=
  h.flip

/-- `callCont` pops only debt-free frames. -/
theorem ContRel.callCont {j : Nat} {k₁ k₂ : Cont} (h : ContRel R j k₁ k₂) :
    ContRel R j (CompCert.callCont k₁) (CompCert.callCont k₂) := by
  induction h <;> simp only [CompCert.callCont] <;> first | assumption | constructor <;> assumption

theorem ContRel.isCallCont {j : Nat} {k₁ k₂ : Cont} (h : ContRel R j k₁ k₂) :
    CompCert.isCallCont k₁ = CompCert.isCallCont k₂ := by
  cases h <;> rfl

/-- Related results of `findLabel`. -/
def OptRel (R : CEnv → Nat → Expr → Expr → Prop) (j : Nat)
    (o₁ o₂ : Option (Statement × Cont)) : Prop :=
  (o₁ = none ∧ o₂ = none) ∨
    ∃ s k₁ k₂, o₁ = some (s, k₁) ∧ o₂ = some (s, k₂) ∧ ContRel R j k₁ k₂

/-- Combine two related `findLabel` searches sequenced by `match … | none`. -/
macro "optrel_orelse" h:term : tactic => `(tactic|
  (obtain ⟨h1, h2⟩ | ⟨s, k₁', k₂', h1, h2, hk'⟩ := $h <;> rw [h1, h2] <;>
   try exact Or.inr ⟨s, k₁', k₂', rfl, rfl, hk'⟩))

mutual

theorem findLabel_rel (lbl : Label) :
    ∀ (s : Statement) (j : Nat) (k₁ k₂ : Cont), ContRel R j k₁ k₂ →
      OptRel R j (findLabel lbl s k₁) (findLabel lbl s k₂)
  | .Ssequence s1 s2, j, k₁, k₂, hk => by
      simp only [findLabel]
      optrel_orelse findLabel_rel lbl s1 j _ _ (.kseq (s := s2) hk)
      exact findLabel_rel lbl s2 j _ _ hk
  | .Sifthenelse _ s1 s2, j, k₁, k₂, hk => by
      simp only [findLabel]
      optrel_orelse findLabel_rel lbl s1 j _ _ hk
      exact findLabel_rel lbl s2 j _ _ hk
  | .Swhile a s1, j, k₁, k₂, hk => by
      simp only [findLabel]; exact findLabel_rel lbl s1 j _ _ (.kwhile2 hk)
  | .Sdowhile a s1, j, k₁, k₂, hk => by
      simp only [findLabel]; exact findLabel_rel lbl s1 j _ _ (.kdowhile1 hk)
  | .Sfor a1 a2 a3 s1, j, k₁, k₂, hk => by
      simp only [findLabel]
      optrel_orelse findLabel_rel lbl a1 j _ _ (.kseq (s := .Sfor .Sskip a2 a3 s1) hk)
      optrel_orelse findLabel_rel lbl s1 j _ _ (.kfor3 (e2 := a2) (s3 := a3) (s := s1) hk)
      exact findLabel_rel lbl a3 j _ _ (.kfor4 hk)
  | .Sswitch _ sl, j, k₁, k₂, hk => by
      simp only [findLabel]; exact findLabelLs_rel lbl sl j _ _ (.kswitch2 hk)
  | .Slabel lbl' s', j, k₁, k₂, hk => by
      simp only [findLabel]
      split
      · exact Or.inr ⟨s', k₁, k₂, rfl, rfl, hk⟩
      · exact findLabel_rel lbl s' j _ _ hk
  | .Sskip, _, _, _, _ => Or.inl ⟨rfl, rfl⟩
  | .Sdo _, _, _, _, _ => Or.inl ⟨rfl, rfl⟩
  | .Sbreak, _, _, _, _ => Or.inl ⟨rfl, rfl⟩
  | .Scontinue, _, _, _, _ => Or.inl ⟨rfl, rfl⟩
  | .Sreturn _, _, _, _, _ => Or.inl ⟨rfl, rfl⟩
  | .Sgoto _, _, _, _, _ => Or.inl ⟨rfl, rfl⟩

theorem findLabelLs_rel (lbl : Label) :
    ∀ (sl : LabeledStatements) (j : Nat) (k₁ k₂ : Cont), ContRel R j k₁ k₂ →
      OptRel R j (findLabelLs lbl sl k₁) (findLabelLs lbl sl k₂)
  | .LSnil, _, _, _, _ => Or.inl ⟨rfl, rfl⟩
  | .LScons _ s sl, j, k₁, k₂, hk => by
      simp only [findLabelLs]
      optrel_orelse findLabel_rel lbl s j _ _ (.kseq (s := seqOfLabeledStatement sl) hk)
      exact findLabelLs_rel lbl sl j _ _ hk

end

/-- Final states are invariant under the congruence. -/
theorem StateRel.final {j : Nat} {x y : CState} {r : I32} (h : StateRel Rx R j x y) :
    FinalState x r ↔ FinalState y r := by
  constructor
  · intro hf; cases hf; cases h with
    | ret hk => cases hk; exact .final_state_intro _ _
  · intro hf; cases hf; cases h with
    | ret hk => cases hk; exact .final_state_intro _ _

end Generic

/-! ## Frame transfer for the `Sstep` rules -/

/-- Uniform closing tactic: replay the same `Sstep` rule on the related
state, rebuild the congruence from the hypotheses. -/
macro "sstep_replay" : tactic => `(tactic| first
  | (apply Sstep.step_do_1 <;> assumption)
  | (apply Sstep.step_do_2 <;> assumption)
  | (apply Sstep.step_seq <;> assumption)
  | (apply Sstep.step_skip_seq <;> assumption)
  | (apply Sstep.step_continue_seq <;> assumption)
  | (apply Sstep.step_break_seq <;> assumption)
  | (apply Sstep.step_ifthenelse_1 <;> assumption)
  | (apply Sstep.step_ifthenelse_2 <;> assumption)
  | (apply Sstep.step_while <;> assumption)
  | (apply Sstep.step_while_false <;> assumption)
  | (apply Sstep.step_while_true <;> assumption)
  | (apply Sstep.step_skip_or_continue_while <;> assumption)
  | (apply Sstep.step_break_while <;> assumption)
  | (apply Sstep.step_dowhile <;> assumption)
  | (apply Sstep.step_skip_or_continue_dowhile <;> assumption)
  | (apply Sstep.step_dowhile_false <;> assumption)
  | (apply Sstep.step_dowhile_true <;> assumption)
  | (apply Sstep.step_break_dowhile <;> assumption)
  | (apply Sstep.step_for_start <;> assumption)
  | (apply Sstep.step_for <;> assumption)
  | (apply Sstep.step_for_false <;> assumption)
  | (apply Sstep.step_for_true <;> assumption)
  | (apply Sstep.step_skip_or_continue_for3 <;> assumption)
  | (apply Sstep.step_break_for3 <;> assumption)
  | (apply Sstep.step_skip_for4 <;> assumption)
  | (apply Sstep.step_return_0 <;> assumption)
  | (apply Sstep.step_return_1 <;> assumption)
  | (apply Sstep.step_return_2 <;> assumption)
  | (apply Sstep.step_skip_call <;> assumption)
  | (apply Sstep.step_switch <;> assumption)
  | (apply Sstep.step_expr_switch <;> assumption)
  | (apply Sstep.step_skip_break_switch <;> assumption)
  | (apply Sstep.step_continue_switch <;> assumption)
  | (apply Sstep.step_label <;> assumption)
  | (apply Sstep.step_goto <;> assumption)
  | (apply Sstep.step_internal_function <;> assumption)
  | (apply Sstep.step_external_function <;> assumption)
  | (apply Sstep.step_returnstate <;> assumption))

macro "frame_close" hrefl:term : tactic => `(tactic|
  exact ⟨_, _, by sstep_replay,
    by repeat (first | assumption | exact $hrefl _ _ | constructor), by omega⟩)

section Transfer

variable {S : ExtSpec} {ge : CGenv} {R Rx : CEnv → Nat → Expr → Expr → Prop}

theorem sstep_transfer (hrefl : ∀ e a, R e 0 a a)
    (hval : ∀ e j v ty a, Rx e j (.Eval v ty) a → a = .Eval v ty ∧ j = 0)
    {j : Nat} {x y x' : CState} {t : Trace} (hr : StateRel Rx R j x y)
    (hs : Sstep S ge x t x') :
    ∃ y' j', Sstep S ge y t y' ∧ StateRel R R j' x' y' ∧ j' ≤ j := by
  cases hs
  -- the five rules that touch `callCont`, `isCallCont`, `findLabel` or pop a frame
  case step_return_0 hfree =>
    cases hr with
    | state hk =>
        exact ⟨_, _, .step_return_0 _ _ _ _ _ hfree, .ret hk.callCont, Nat.le_refl _⟩
  case step_return_2 hcast hfree =>
    cases hr with
    | expr hx hk =>
        obtain ⟨rfl, rfl⟩ := hval _ _ _ _ _ hx
        cases hk with
        | kreturn hk =>
            exact ⟨_, _, .step_return_2 _ _ _ _ _ _ _ _ hcast hfree, .ret hk.callCont, by omega⟩
  case step_skip_call hcc hfree =>
    cases hr with
    | state hk =>
        exact ⟨_, _, .step_skip_call _ _ _ _ _ (hk.isCallCont ▸ hcc) hfree, .ret hk,
          Nat.le_refl _⟩
  case step_goto hfind =>
    cases hr with
    | state hk =>
        rcases findLabel_rel _ _ _ _ _ hk.callCont with ⟨h1, -⟩ | ⟨s, k₁', k₂', h1, h2, hk'⟩
        · rw [h1] at hfind; cases hfind
        · rw [h1] at hfind; cases hfind
          exact ⟨_, _, .step_goto _ _ _ _ _ _ _ h2, .state hk', Nat.le_refl _⟩
  case step_returnstate =>
    cases hr with
    | ret hk =>
        cases hk with
        | kcall hC hk => exact ⟨_, _, .step_returnstate _ _ _ _ _ _ _, .expr (hC _) hk,
            Nat.le_refl _⟩
  -- the remaining 33 rules: one uniform tactic
  all_goals cases hr
  all_goals (try (obtain ⟨rfl, rfl⟩ := hval _ _ _ _ _ ‹_›))
  all_goals (first
    | frame_close hrefl
    | (cases ‹ContRel _ _ _ _›; frame_close hrefl))

/-- `Estep` transfer when the current expressions coincide. -/
theorem estep_transfer_eq (hrefl : ∀ e a, R e 0 a a)
    (hEq : ∀ e j a b, Rx e j a b → j = 0 ∧ a = b)
    {j : Nat} {x y x' : CState} {t : Trace} (hr : StateRel Rx R j x y)
    (hs : Estep S ge x t x') :
    ∃ y' j', Estep S ge y t y' ∧ StateRel R R j' x' y' ∧ j' ≤ j := by
  cases hs with
  | step_lred C f a k e m a' m' hl hC =>
      cases hr with
      | expr hx hk =>
          obtain ⟨rfl, rfl⟩ := hEq _ _ _ _ hx
          exact ⟨_, _, .step_lred C f a _ e m a' m' hl hC, .expr (hrefl _ _) hk, by omega⟩
  | step_rred C f a k e m t a' m' hrr hC =>
      cases hr with
      | expr hx hk =>
          obtain ⟨rfl, rfl⟩ := hEq _ _ _ _ hx
          exact ⟨_, _, .step_rred C f a _ e m t a' m' hrr hC, .expr (hrefl _ _) hk, by omega⟩
  | step_call C f a k e m fd vs ty hc hC =>
      cases hr with
      | expr hx hk =>
          obtain ⟨rfl, rfl⟩ := hEq _ _ _ _ hx
          exact ⟨_, _, .step_call C f a _ e m fd vs ty hc hC,
            .call (.kcall (fun _ => hrefl _ _) hk), by omega⟩
  | step_stuck C f a k e m K hC hns =>
      cases hr with
      | expr hx hk =>
          obtain ⟨rfl, rfl⟩ := hEq _ _ _ _ hx
          exact ⟨_, _, .step_stuck C f a _ e m K hC hns, .stuck, by omega⟩

/-- Full `Step` transfer when the current expressions coincide. -/
theorem step_transfer_eq (hrefl : ∀ e a, R e 0 a a)
    (hEq : ∀ e j a b, Rx e j a b → j = 0 ∧ a = b)
    {j : Nat} {x y x' : CState} {t : Trace} (hr : StateRel Rx R j x y)
    (hs : Step S ge x t x') :
    ∃ y' j', Step S ge y t y' ∧ StateRel R R j' x' y' ∧ j' ≤ j := by
  rcases hs with hs | hs
  · obtain ⟨y', j', h1, h2, h3⟩ := estep_transfer_eq hrefl hEq hr hs
    exact ⟨y', j', Or.inl h1, h2, h3⟩
  · obtain ⟨y', j', h1, h2, h3⟩ := sstep_transfer hrefl
      (fun e j v ty a h => by obtain ⟨rfl, rfl⟩ := hEq _ _ _ _ h; exact ⟨rfl, rfl⟩) hr hs
    exact ⟨y', j', Or.inr h1, h2, h3⟩

end Transfer

/-! ## The debt relation -/

/-- `Ahead ge j b a`: `a` is `b` with `j` inert reductions already done, in
the current expression or in `Kcall` evaluation contexts. -/
def Ahead (ge : CGenv) : Nat → CState → CState → Prop :=
  StateRel (fun e n x y => IStepN ge e n x y) (fun e n x y => IStepN ge e n x y)

/-- `Ahead` with no debt in the current expression. -/
def Sync (ge : CGenv) : Nat → CState → CState → Prop :=
  StateRel Eq0 (fun e n x y => IStepN ge e n x y)

section Debt

variable {S : ExtSpec} {ge : CGenv}

/-- Replace the continuation of the outcome of an expression step. -/
def recont (k' : Cont) : CState → CState
  | .ExprState f a _ e m => .ExprState f a k' e m
  | .Callstate fd vs (.Kcall f e C ty _) m => .Callstate fd vs (.Kcall f e C ty k') m
  | s => s

/-- Expression steps do not inspect the continuation. -/
theorem estep_recont {f : Function} {a : Expr} {k : Cont} {e : CEnv} {m : Mem} {t : Trace}
    {s : CState} (h : Estep S ge (.ExprState f a k e m) t s) (k' : Cont) :
    Estep S ge (.ExprState f a k' e m) t (InertDebt.recont k' s) := by
  generalize hs : CState.ExprState f a k e m = s₀ at h
  cases h with
  | step_lred C _ r _ _ _ r' m' hl hC =>
      simp only [CState.ExprState.injEq] at hs; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
      exact .step_lred C f r k' e m r' m' hl hC
  | step_rred C _ r _ _ _ t r' m' hr hC =>
      simp only [CState.ExprState.injEq] at hs; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
      exact .step_rred C f r k' e m t r' m' hr hC
  | step_call C _ r _ _ _ fd vs ty hc hC =>
      simp only [CState.ExprState.injEq] at hs; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
      exact .step_call C f r k' e m fd vs ty hc hC
  | step_stuck C _ r _ _ _ K hC hns =>
      simp only [CState.ExprState.injEq] at hs; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
      exact .step_stuck C f r k' e m K hC hns

theorem istepN_val {e : CEnv} {j : Nat} {v : Val} {ty : CType} {a : Expr}
    (h : IStepN ge e j (.Eval v ty) a) : a = .Eval v ty ∧ j = 0 := by
  cases h with
  | zero => exact ⟨rfl, rfl⟩
  | succ h _ => exact (h.not_val trivial).elim

theorem Sync.ahead {j : Nat} {b a : CState} (h : Sync ge j b a) : Ahead ge j b a := by
  cases h with
  | state hk => exact .state hk
  | expr hx hk => obtain ⟨rfl, rfl⟩ := hx; exact .expr (.zero _) hk
  | call hk => exact .call hk
  | ret hk => exact .ret hk
  | stuck => exact .stuck

/-- **Ahead step.**  A step of the lagging state is absorbed by the debt or
replayed by the leading state. -/
theorem ahead_step {j : Nat} {b a b' : CState} {t : Trace} (hr : Ahead ge j b a)
    (hs : Step S ge b t b') :
    (t = E0 ∧ ∃ j', Ahead ge j' b' a) ∨ ∃ a' j', Step S ge a t a' ∧ Ahead ge j' b' a' := by
  rcases hs with hs | hs
  · cases hr with
    | state _ => cases hs
    | call _ => cases hs
    | ret _ => cases hs
    | stuck => cases hs
    | expr hx hk =>
        rcases istepN_strip hx hs with ⟨n', a', rfl, rfl, rfl, h'⟩ | ⟨s₂, hs₂, hc⟩
        · exact Or.inl ⟨rfl, _, .expr h' hk⟩
        · cases hc with
          | expr h => exact Or.inr ⟨_, _, Or.inl (estep_recont hs₂ _), .expr h hk⟩
          | call h =>
              exact Or.inr ⟨_, _, Or.inl (estep_recont hs₂ _), .call (.kcall (fun _ => h _) hk)⟩
          | stuck => exact Or.inr ⟨_, _, Or.inl (estep_recont hs₂ _), .stuck⟩
  · obtain ⟨a', j', h1, h2, -⟩ := sstep_transfer (fun _ a => IStepN.zero a)
      (fun _ _ _ _ _ h => istepN_val h) hr hs
    exact Or.inr ⟨a', j', Or.inr h1, h2⟩

/-- **Pay or sync.**  Either the lagging state pays one unit of expression
debt by an inert step, or its current expression is already in sync. -/
theorem pay_or_sync {j : Nat} {b a : CState} (hr : Ahead ge j b a) :
    (∃ b' j', Step S ge b E0 b' ∧ Ahead ge j' b' a ∧ j' < j) ∨ Sync ge j b a := by
  cases hr with
  | state hk => exact Or.inr (.state hk)
  | call hk => exact Or.inr (.call hk)
  | ret hk => exact Or.inr (.ret hk)
  | stuck => exact Or.inr .stuck
  | expr hx hk =>
      cases hx with
      | zero => exact Or.inr (.expr ⟨rfl, rfl⟩ hk)
      | succ h h' => exact Or.inl ⟨_, _, Or.inl h.estep, .expr h' hk, by omega⟩

theorem sync_ahead_step {j : Nat} {b a b' : CState} {t : Trace} (hr : Sync ge j b a)
    (hs : Step S ge b t b') : ∃ a' j', Step S ge a t a' ∧ Ahead ge j' b' a' := by
  obtain ⟨a', j', h1, h2, -⟩ := step_transfer_eq (fun _ a => IStepN.zero a)
    (fun _ _ _ _ h => h) hr hs
  exact ⟨a', j', h1, h2⟩

/-- **Behind step.**  In sync, every step of the leading state is replayed by
the lagging one, without increasing the debt. -/
theorem sync_behind_step {j : Nat} {b a a' : CState} {t : Trace} (hr : Sync ge j b a)
    (hs : Step S ge a t a') : ∃ b' j', Step S ge b t b' ∧ Ahead ge j' b' a' ∧ j' ≤ j := by
  obtain ⟨b', j', h1, h2, h3⟩ := step_transfer_eq (R := Flip fun e n x y => IStepN ge e n x y)
    (Rx := Flip Eq0) (fun _ a => IStepN.zero a)
    (fun _ _ _ _ h => ⟨h.1, h.2.symm⟩) hr.flip hs
  exact ⟨b', j', h1, h2.unflip, h3⟩

theorem ContRel.refl {R : CEnv → Nat → Expr → Expr → Prop} (hrefl : ∀ e a, R e 0 a a) :
    ∀ k, ContRel R 0 k k
  | .Kstop => .kstop
  | .Kdo k => .kdo (ContRel.refl hrefl k)
  | .Kseq _ k => .kseq (ContRel.refl hrefl k)
  | .Kifthenelse _ _ k => .kifthenelse (ContRel.refl hrefl k)
  | .Kwhile1 _ _ k => .kwhile1 (ContRel.refl hrefl k)
  | .Kwhile2 _ _ k => .kwhile2 (ContRel.refl hrefl k)
  | .Kdowhile1 _ _ k => .kdowhile1 (ContRel.refl hrefl k)
  | .Kdowhile2 _ _ k => .kdowhile2 (ContRel.refl hrefl k)
  | .Kfor2 _ _ _ k => .kfor2 (ContRel.refl hrefl k)
  | .Kfor3 _ _ _ k => .kfor3 (ContRel.refl hrefl k)
  | .Kfor4 _ _ _ k => .kfor4 (ContRel.refl hrefl k)
  | .Kswitch1 _ k => .kswitch1 (ContRel.refl hrefl k)
  | .Kswitch2 k => .kswitch2 (ContRel.refl hrefl k)
  | .Kreturn k => .kreturn (ContRel.refl hrefl k)
  | .Kcall _ _ _ _ k => .kcall (j₁ := 0) (fun _ => hrefl _ _) (ContRel.refl hrefl k)

/-! ### Postpone core: the effectful step after `j` inert steps

`v = C h` with `h` a ready call (or any non-inert `Rred` redex, e.g. a
builtin) and `v →ⁱʲ x`.  Then `h` is still ready in `x`, its step from `x`
is available with the same outcome, and the outcomes are `Ahead j`.  This is
the second disjunct of `DebtHyps.pend_step`. -/

theorem postpone_call {f : Function} {C : Expr → Expr} {h x : Expr} {k : Cont} {e : CEnv}
    {m : Mem} {fd : CFundefC} {vs : List Val} {ty : CType} {j : Nat}
    (hC : Context .RV .RV C) (hc : Callred ge h m fd vs ty) (hi : IStepN ge e j (C h) x) :
    ∃ C', x = C' h ∧
      Estep S ge (.ExprState f x k e m) E0 (.Callstate fd vs (.Kcall f e C' ty k) m) ∧
      Ahead ge j (.Callstate fd vs (.Kcall f e C ty k) m)
        (.Callstate fd vs (.Kcall f e C' ty k) m) := by
  obtain ⟨C', hC', rfl, hsteps⟩ := istepN_split hC (frozen_of_callred hc) hi
  refine ⟨C', rfl, .step_call C' f h k e m fd vs ty hc hC', ?_⟩
  have := StateRel.call (Rx := fun e n x y => IStepN ge e n x y) (fd := fd) (vs := vs) (m := m)
    (ContRel.kcall (f := f) (ty := ty) (fun v => hsteps (.Eval v ty))
      (ContRel.refl (R := fun e n x y => IStepN ge e n x y) (fun _ a => IStepN.zero a) k))
  rw [Nat.add_zero] at this; exact this

theorem postpone_rred {f : Function} {C : Expr → Expr} {h h' x : Expr} {k : Cont} {e : CEnv}
    {m m' : Mem} {t : Trace} {j : Nat}
    (hC : Context .RV .RV C) (hr : Rred S ge h m t h' m')
    (hni : ∀ h'', ¬ InertRed ge e .RV h h'') (hi : IStepN ge e j (C h) x) :
    ∃ C' : Expr → Expr, x = C' h ∧
      Estep S ge (.ExprState f x k e m) t (.ExprState f (C' h') k e m') ∧
      Ahead ge j (.ExprState f (C h') k e m') (.ExprState f (C' h') k e m') := by
  obtain ⟨C', hC', rfl, hsteps⟩ :=
    istepN_split hC (frozen_of_hasRed (S := S) (m := m) (Or.inl ⟨_, _, _, hr⟩) hni) hi
  refine ⟨C', rfl, .step_rred C' f h k e m t h' m' hr hC', ?_⟩
  have := StateRel.expr (Rx := fun e n x y => IStepN ge e n x y) (f := f) (m := m')
    (hsteps h') (ContRel.refl (R := fun e n x y => IStepN ge e n x y) (fun _ a => IStepN.zero a) k)
  rw [Nat.add_zero] at this; exact this

end Debt

/-! ## Transport of bad executions

The transports hold for Csem steps with **any** initial and final states, as
long as being final is invariant under the congruence (`StateRel.final` for
the whole-program final states; the returns to `Kstop` for the per-call
semantics of `CsemCallSafeStrategy`).  `csemWith S ge I F` is that
semantics; `Csem.semantics S p` is `csemWith S (globalenvC p) (InitialState p)
FinalState` by definition. -/

section Transport

/-- Csem steps in `ge`, with initial states `I` and final states `F`. -/
def csemWith (S : ExtSpec) (ge : CGenv) (I : CState → Prop) (F : CState → I32 → Prop) :
    Semantics where
  State := CState
  step := Step S ge
  initialState := I
  finalState := F

theorem badN_zero_inv_gen {L : Semantics} {s : L.State} (h : ConfluentReflection.BadN L 0 s) :
    Safety.Stuck L s := by
  obtain ⟨t, u, hsteps, hstuck⟩ := h
  cases hsteps; exact hstuck

theorem badN_succ_inv_gen {L : Semantics} {n : Nat} {s : L.State}
    (h : ConfluentReflection.BadN L (n + 1) s) :
    ∃ t s', L.step s t s' ∧ ConfluentReflection.BadN L n s' := by
  obtain ⟨t, u, hsteps, hstuck⟩ := h
  cases hsteps with
  | succ hstep hrest => exact ⟨_, _, hstep, _, _, hrest, hstuck⟩

variable {S : ExtSpec} {ge : CGenv} {I : CState → Prop} {F : CState → I32 → Prop}

/-- **Ahead transport**, for any final states invariant under the
congruence. -/
theorem ahead_transport_gen
    (hF : ∀ {Rx R : CEnv → Nat → Expr → Expr → Prop} {j x y r}, StateRel Rx R j x y →
      (F x r ↔ F y r)) :
    ∀ (n j : Nat) (b a : CState), Ahead ge j b a →
      ConfluentReflection.BadN (csemWith S ge I F) n b →
      ∃ m, m ≤ n ∧ ConfluentReflection.BadN (csemWith S ge I F) m a := by
  intro n
  induction n with
  | zero =>
      intro j b a hr hbad
      have hstuck := badN_zero_inv_gen hbad
      refine ⟨0, Nat.le_refl _, ConfluentReflection.badN_zero_of_stuck ⟨?_, ?_⟩⟩
      · intro t a' ha
        rcases pay_or_sync (S := S) hr with ⟨b', _, hb, _, _⟩ | hsync
        · exact hstuck.1 _ _ hb
        · obtain ⟨b', _, hb, _⟩ := sync_behind_step hsync ha
          exact hstuck.1 _ _ hb
      · intro r hf
        exact hstuck.2 r ((hF hr).mpr hf)
  | succ n ih =>
      intro j b a hr hbad
      obtain ⟨t, b', hstep, hbad'⟩ := badN_succ_inv_gen hbad
      rcases ahead_step hr hstep with ⟨_, j', hr'⟩ | ⟨a', j', ha, hr'⟩
      · obtain ⟨m, hm, hbadm⟩ := ih j' b' a hr' hbad'
        exact ⟨m, by omega, hbadm⟩
      · obtain ⟨m, hm, hbadm⟩ := ih j' b' a' hr' hbad'
        exact ⟨m + 1, by omega, ConfluentReflection.badN_succ (S := csemWith S ge I F) ha hbadm⟩

/-- **Behind transport**, for any final states invariant under the
congruence. -/
theorem behind_transport_gen
    (hF : ∀ {Rx R : CEnv → Nat → Expr → Expr → Prop} {j x y r}, StateRel Rx R j x y →
      (F x r ↔ F y r)) :
    ∀ (n j : Nat) (b a : CState), Ahead ge j b a →
      ConfluentReflection.BadN (csemWith S ge I F) n a →
      ∃ m, m ≤ n + j ∧ ConfluentReflection.BadN (csemWith S ge I F) m b := by
  suffices H : ∀ N n j b a, n + j = N → Ahead ge j b a →
      ConfluentReflection.BadN (csemWith S ge I F) n a →
      ∃ m, m ≤ n + j ∧ ConfluentReflection.BadN (csemWith S ge I F) m b from
    fun n j b a => H _ n j b a rfl
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
      intro n j b a hN hr hbad
      rcases pay_or_sync (S := S) hr with ⟨b', j', hb, hr', hj'⟩ | hsync
      · obtain ⟨m, hm, hbadm⟩ := ih (n + j') (by omega) n j' b' a rfl hr' hbad
        exact ⟨m + 1, by omega, ConfluentReflection.badN_succ (S := csemWith S ge I F) hb hbadm⟩
      · cases n with
        | zero =>
            have hstuck := badN_zero_inv_gen hbad
            refine ⟨0, Nat.zero_le _, ConfluentReflection.badN_zero_of_stuck ⟨?_, ?_⟩⟩
            · intro t b' hb
              obtain ⟨a', _, ha, _⟩ := sync_ahead_step hsync hb
              exact hstuck.1 _ _ ha
            · intro r hf
              exact hstuck.2 r ((hF hsync).mp hf)
        | succ n =>
            obtain ⟨t, a', hstep, hbad'⟩ := badN_succ_inv_gen hbad
            obtain ⟨b', j', hb, hr', hj'⟩ := sync_behind_step hsync hstep
            obtain ⟨m, hm, hbadm⟩ := ih (n + j') (by omega) n j' b' a' rfl hr' hbad'
            exact ⟨m + 1, by omega,
              ConfluentReflection.badN_succ (S := csemWith S ge I F) hb hbadm⟩

/-! ### The whole-program instances -/

variable {p : CsyntaxProgram}

theorem badN_zero_inv {s : CState} (h : ConfluentReflection.BadN (Csem.semantics S p) 0 s) :
    Safety.Stuck (Csem.semantics S p) s :=
  badN_zero_inv_gen h

theorem badN_succ_inv {n : Nat} {s : CState}
    (h : ConfluentReflection.BadN (Csem.semantics S p) (n + 1) s) :
    ∃ t s', Step S (globalenvC p) s t s' ∧ ConfluentReflection.BadN (Csem.semantics S p) n s' :=
  badN_succ_inv_gen h

/-- **Ahead transport.**  A bad execution of the lagging state yields a bad
execution of the leading state, no longer. -/
theorem ahead_transport :
    ∀ (n j : Nat) (b a : CState), Ahead (globalenvC p) j b a →
      ConfluentReflection.BadN (Csem.semantics S p) n b →
      ∃ m, m ≤ n ∧ ConfluentReflection.BadN (Csem.semantics S p) m a :=
  ahead_transport_gen (I := InitialState p) StateRel.final

/-- **Behind transport.**  A bad execution of the leading state yields a bad
execution of the lagging state, longer by at most the debt. -/
theorem behind_transport :
    ∀ (n j : Nat) (b a : CState), Ahead (globalenvC p) j b a →
      ConfluentReflection.BadN (Csem.semantics S p) n a →
      ∃ m, m ≤ n + j ∧ ConfluentReflection.BadN (Csem.semantics S p) m b :=
  behind_transport_gen (I := InitialState p) StateRel.final

end Transport

end InertDebt
end SafeCompCert
