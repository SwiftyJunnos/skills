/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemPositionsR2
import SafeCompCert.InertDebtCont
import SafeCompCert.CsemConfluence
import SafeCompCert.ConfluentReflectionR2Spike
import SafeCompCert.RuntimeInvariantR2

/-!
# Confluence side of the R2 reflection hypotheses (U7a)

Under the R2 discipline (`UnorderedR2.NoUnseqR2 (BoundE ge e)` at every
expression state) an unordered node may contain one effectful operand next
to *inert* siblings.  The pre-R2 mixed diamond (a state with a pure successor
has only pure successors) is false; this file proves the three weaker
obligations of `ConfluentReflectionR2Spike.Hyps2` that replace the pre-R2
`local_conf`:

* `p_conf`: two pure successors are equal or `Join`.  New w.r.t. the
  pre-R2 join is the `DisjointInert` case of `classify2`: an inert
  redex commutes with any pure redex at a disjoint position, since inert
  reductions are memory independent, silent and never stuck (`join_inert`);
* `mixed_strip` and `postpone`: obtained from the debt interface
  `ConfluentReflectionR2Spike.DebtHyps`, instantiated here (`debtHyps`) with
  `InertDebt.Ahead` and its two transports, and with the pending relation
  `Pend j v x` ("`x` is `v` after `j` inert steps, `v`'s call or builtin still
  pending").  `postpone` keeps the exact rank bound `m ≤ n`.

The state invariant is abstract (`FocusInv`): an invariant `Inv` that is
preserved by Csem steps and gives, at every expression state, the R2
discipline under the runtime binding and non-volatility.  `focusInv_wf`
instantiates it with `RuntimeInvariantR2.StateInvariant2` for
verifier-accepted programs.

Auxiliary facts: `impure_effect` (an impure step from a state that also has
a pure step fires an enabled call or builtin), `pstep_effect_inert` (next to
an enabled call or builtin, every pure step is an inert step), and
`builtinCount`, used to show that a builtin step is not a pure step even
when an inert sibling is still pending.
-/

namespace SafeCompCert
namespace CsemConfluenceR2

open CompCert
open CompCert.Smallstep
open VerifierWF
open VerifierWFProofs
open UnorderedR2
open CsemPureStep
open CsemPositions
open CsemPositionsR2
open CsemConfluence
open InertDebt (InertRed IStep IStepN Ahead Disjoint0)
open ConfluentReflection (BadN Join)
open ConfluentReflectionR2Spike (DebtHyps Hyps2)

/-! ## Enabled effects -/

/-- An enabled effectful head redex: a call ready to fire, or a builtin with
some outcome. -/
def EffectAt (S : ExtSpec) (ge : CGenv) (h : Expr) (m : Mem) : Prop :=
  (∃ fd vs ty, Callred ge h m fd vs ty) ∨ (IsBuiltin h ∧ ∃ t h' m', Rred S ge h m t h' m')

section Effect

variable {S : ExtSpec} {ge : CGenv}

theorem EffectAt.hasRed {e : CEnv} {h : Expr} {m : Mem} (he : EffectAt S ge h m) :
    HasRed S ge e m .RV h := by
  rcases he with ⟨_, _, _, hc⟩ | ⟨_, _, _, _, hr⟩
  · exact Or.inr ⟨_, _, _, hc⟩
  · exact Or.inl ⟨_, _, _, hr⟩

theorem EffectAt.not_effectFree {h : Expr} {m : Mem} (he : EffectAt S ge h m) :
    ¬ EffectFree h := by
  rcases he with ⟨_, _, _, hc⟩ | ⟨hb, -⟩
  · exact fun hf => PureCsem.effectFree_not_callred hf hc
  · exact builtin_not_effectFree hb

theorem EffectAt.no_red {e : CEnv} {h a' : Expr} {m m' : Mem} (he : EffectAt S ge h m) :
    ¬ Red S ge e m .RV h a' m' := by
  rcases he with ⟨_, _, _, hc⟩ | ⟨hb, -⟩
  · exact callred_no_red hc
  · exact builtin_no_red hb

theorem EffectAt.frozen {e : CEnv} {h : Expr} {m : Mem} (he : EffectAt S ge h m) :
    InertDebt.Frozen ge e .RV h := by
  rcases he with ⟨_, _, _, hc⟩ | ⟨hb, _, _, _, hr⟩
  · exact InertDebt.frozen_of_callred hc
  · exact InertDebt.frozen_of_builtin hb hr

/-- An impure transition from an expression state that also has a pure
transition fires an enabled call or builtin. -/
theorem impure_effect {f : Function} {E : Expr} {k : Cont} {e : CEnv} {m : Mem}
    {s₁ s₂ : CState} {t : Trace} (hnv : NonvolatileExpr E)
    (hp : PStep S ge (.ExprState f E k e m) s₁)
    (h : Step S ge (.ExprState f E k e m) t s₂)
    (hnp : ¬ PStep S ge (.ExprState f E k e m) s₂) :
    ∃ C h, Context .RV .RV C ∧ E = C h ∧ EffectAt S ge h m ∧
      Estep S ge (.ExprState f E k e m) t s₂ ∧ s₂ ≠ .Stuckstate := by
  rcases h with h | h
  · cases h with
    | step_lred C _ a _ _ _ a' m' hl hC =>
        exact absurd (.red C f a k e m a' m' .LV hC (.lred hl)) hnp
    | step_rred C _ a _ _ _ t a' m' hr hC =>
        by_cases hb : IsBuiltin a
        · exact ⟨C, a, hC, rfl, Or.inr ⟨hb, _, _, _, hr⟩,
            .step_rred C f a k e m t a' m' hr hC, by simp⟩
        · have hnva := NonvolatileCsem.nonvolatile_of_context hC a hnv
          obtain rfl := rred_silent hnva hb hr
          exact absurd (.red C f a k e m a' m' .RV hC (.rred hr hb)) hnp
    | step_call C _ a _ _ _ fd vs ty hc hC =>
        exact ⟨C, a, hC, rfl, Or.inl ⟨_, _, _, hc⟩,
          .step_call C f a k e m fd vs ty hc hC, by simp⟩
    | step_stuck C _ a _ _ _ K hC hns =>
        exact absurd (.stuck C f a k e m K hC hns) hnp
  · have hv := sstep_exprState_val h
    obtain ⟨C, a, K, hC, rfl, o⟩ := pstep_inv hp
    exact (o.not_ready (ready_of_ctx_val hC hv)).elim

/-- **Pure steps next to an enabled effect are inert.**  If a call or builtin
is enabled at `C`, every pure transition fires an inert redex (at a disjoint
position, inside an inert sibling) and leaves the memory unchanged. -/
theorem pstep_effect_inert {f : Function} {C : Expr → Expr} {h : Expr} {k : Cont}
    {e : CEnv} {m : Mem} {s₁ : CState}
    (hgood : NoUnseqR2 (BoundE ge e) (C h)) (hC : Context .RV .RV C)
    (heff : EffectAt S ge h m) (hp : PStep S ge (.ExprState f (C h) k e m) s₁) :
    ∃ a', IStep ge e (C h) a' ∧ s₁ = .ExprState f a' k e m := by
  obtain ⟨C₁, a₁, K₁, hC₁, heq, o⟩ := pstep_inv hp
  rcases effect_unique2 hC hC₁ hgood heff.hasRed heff.not_effectFree heq.symm with
    ⟨rfl, rfl, -⟩ | ⟨hsafe, hnot⟩ | ⟨hin, -⟩
  · rcases o with ⟨_, _, hr, _⟩ | ⟨hns, _⟩
    · exact absurd hr heff.no_red
    · exact absurd (context_immSafe (.ctx_top _) heff.hasRed) hns
  · rcases o with ⟨_, _, hr, _⟩ | ⟨hns, _⟩
    · exact absurd (red_hasRed hr) hnot
    · exact absurd hsafe hns
  · rcases o with ⟨a₁', m₁', hr, rfl⟩ | ⟨hns, _⟩
    · obtain ⟨hi, rfl⟩ := InertSem.inertK_red hin (.ctx_top _) rfl hr
      exact ⟨C₁ a₁', ⟨C₁, K₁, a₁, a₁', hC₁, hi, heq, rfl⟩, rfl⟩
    · exact absurd (InertSem.inertK_immSafe hin m) hns

end Effect

/-! ## Counting builtins

A builtin step removes a builtin; an inert step does not.  This separates
the outcome of a builtin from every pure successor. -/

mutual

def builtinCount : Expr → Nat
  | .Eval _ _ | .Eloc _ _ _ _ | .Evar _ _ | .Esizeof _ _ | .Ealignof _ _ => 0
  | .Efield e _ _ | .Evalof e _ | .Ederef e _ | .Eaddrof e _
  | .Eunop _ e _ | .Ecast e _ | .Eparen e _ _ | .Epostincr _ e _ => builtinCount e
  | .Ebinop _ e₁ e₂ _ | .Eassign e₁ e₂ _ | .Ecomma e₁ e₂ _
  | .Eseqand e₁ e₂ _ | .Eseqor e₁ e₂ _ | .Eassignop _ e₁ e₂ _ _ =>
      builtinCount e₁ + builtinCount e₂
  | .Econdition e₁ e₂ e₃ _ => builtinCount e₁ + builtinCount e₂ + builtinCount e₃
  | .Ecall callee args _ => builtinCount callee + builtinCountList args
  | .Ebuiltin _ _ args _ => builtinCountList args + 1

def builtinCountList : Exprlist → Nat
  | .Enil => 0
  | .Econs e es => builtinCount e + builtinCountList es

end

theorem context_builtinCount {k₁ k₂ : Kind} {C : Expr → Expr} (hC : Context k₁ k₂ C)
    {x y : Expr} : builtinCount (C x) + builtinCount y = builtinCount (C y) + builtinCount x := by
  induction hC using Context.rec
    (motive_2 := fun (C : Expr → Exprlist) (_ : Contextlist k₁ C) =>
      builtinCountList (C x) + builtinCount y = builtinCountList (C y) + builtinCount x) <;>
    simp only [builtinCount, builtinCountList] at * <;> omega

section Count

variable {S : ExtSpec} {ge : CGenv}

theorem inertRed_builtinCount {e : CEnv} {K : Kind} {r r' : Expr} (h : InertRed ge e K r r') :
    builtinCount r' = builtinCount r := by
  cases h <;> simp [builtinCount]

theorem istep_builtinCount {e : CEnv} {a a' : Expr} (h : IStep ge e a a') :
    builtinCount a' = builtinCount a := by
  obtain ⟨C, K, r, r', hC, hi, rfl, rfl⟩ := h
  have := context_builtinCount hC (x := r') (y := r)
  have := inertRed_builtinCount hi
  omega

theorem builtin_rred_builtinCount {h h' : Expr} {m m' : Mem} {t : Trace}
    (hb : IsBuiltin h) (hr : Rred S ge h m t h' m') : builtinCount h' < builtinCount h := by
  cases hr <;> simp_all [IsBuiltin, builtinCount]

/-- The outcome of an enabled builtin is not a pure successor, even when inert
siblings are still pending. -/
theorem builtin_not_pstep {f : Function} {C : Expr → Expr} {h h' : Expr} {k : Cont}
    {e : CEnv} {m m' : Mem} {t : Trace}
    (hgood : NoUnseqR2 (BoundE ge e) (C h)) (hC : Context .RV .RV C)
    (hb : IsBuiltin h) (hr : Rred S ge h m t h' m') :
    ¬ PStep S ge (.ExprState f (C h) k e m) (.ExprState f (C h') k e m') := by
  intro hp
  obtain ⟨a', hi, heq⟩ := pstep_effect_inert hgood hC (Or.inr ⟨hb, _, _, _, hr⟩) hp
  simp only [CState.ExprState.injEq] at heq
  obtain ⟨-, rfl, -, -, -⟩ := heq
  have h1 := istep_builtinCount hi
  have h2 := context_builtinCount hC (x := h') (y := h)
  have h3 := builtin_rred_builtinCount hb hr
  omega

theorem pstep_not_callstate {s : CState} {fd : CFundefC} {vs : List Val} {k : Cont}
    {m : Mem} : ¬ PStep S ge s (.Callstate fd vs k m) := by
  intro hp
  generalize hy : CState.Callstate fd vs k m = s' at hp
  cases hp <;> cases hy

end Count

/-! ## Joining two pure transitions -/

section Join

variable {S : ExtSpec} {ge : CGenv}

/-- **The `DisjointInert` case.**  An inert redex and any pure redex at a
disjoint position commute: the inert reduction is memory independent and
never stuck. -/
theorem join_inert {f : Function} {k : Cont} {e : CEnv} {m : Mem}
    {C1 C2 : Expr → Expr} {a1 a2 : Expr} {K1 K2 : Kind} {s₁ s₂ : CState}
    (hin : InertK (BoundE ge e) K1 a1) (hd : Disjoint0 .RV K1 K2 C1 a1 C2 a2)
    (o1 : Out S ge f k e m C1 a1 K1 s₁) (o2 : Out S ge f k e m C2 a2 K2 s₂) :
    s₁ = s₂ ∨ PJoin S ge s₁ s₂ := by
  obtain ⟨D, e1, e2, c1, c2⟩ := hd
  rcases o1 with ⟨a1', m1', hr1, rfl⟩ | ⟨hns1, _⟩
  · obtain ⟨hi, rfl⟩ := InertSem.inertK_red hin (.ctx_top _) rfl hr1
    rcases o2 with ⟨a2', m2', hr2, rfl⟩ | ⟨hns2, rfl⟩
    · refine Or.inr (Or.inl ⟨.ExprState f (D a1' a2') k e m2', ?_, ?_⟩)
      · rw [e1]; exact .red (D a1') f a2 k e _ a2' m2' K2 (c2 a1') hr2
      · rw [e2]
        exact .red (fun x => D x a2') f a1 k e m2' a1' m2' K1 (c1 a2') (hi.red m2')
    · refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
      rw [e1]; exact .stuck (D a1') f a2 k e _ K2 (c2 a1') hns2
  · exact absurd (InertSem.inertK_immSafe hin m) hns1

/-- Two pure transitions from an R2, non-volatile expression state are equal
or join. -/
theorem join2 {f : Function} {E : Expr} {k : Cont} {e : CEnv} {m : Mem} {s₁ s₂ : CState}
    (hgood : NoUnseqR2 (BoundE ge e) E) (hnv : NonvolatileExpr E)
    (h1 : PStep S ge (.ExprState f E k e m) s₁) (h2 : PStep S ge (.ExprState f E k e m) s₂) :
    s₁ = s₂ ∨ PJoin S ge s₁ s₂ := by
  obtain ⟨C1, a1, K1, hC1, rfl, o1⟩ := pstep_inv h1
  obtain ⟨C2, a2, K2, hC2, heq, o2⟩ := pstep_inv h2
  rcases classify2 hC1 hC2 heq hgood with hn | hn | hd | ⟨hin | hin, hd⟩
  · exact join_core hnv hC1 hC2 (Or.inl hn) o1 o2
  · rw [heq] at hnv
    rcases join_core hnv hC2 hC1 (Or.inl hn) o2 o1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · exact join_core hnv hC1 hC2 (Or.inr hd) o1 o2
  · exact join_inert hin hd o1 o2
  · rcases join_inert hin hd.symm o2 o1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm

end Join

/-! ## The abstract state invariant -/

/-- What the confluence side needs from the runtime invariant: preservation
by Csem steps, and at every expression state the R2 discipline under the
runtime binding together with non-volatility. -/
structure FocusInv (S : ExtSpec) (p : CsyntaxProgram) (Inv : CState → Prop) : Prop where
  focus : ∀ {f : Function} {a : Expr} {k : Cont} {e : CEnv} {m : Mem},
    Inv (.ExprState f a k e m) → NoUnseqR2 (BoundE (globalenvC p) e) a ∧ NonvolatileExpr a
  step : ∀ {s : CState} {t : Trace} {s' : CState},
    Inv s → Step S (globalenvC p) s t s' → Inv s'

section Hyps

variable {S : ExtSpec} {p : CsyntaxProgram} {Inv : CState → Prop}

/-- **`Hyps2.p_conf`** for Csem. -/
theorem p_conf (hI : FocusInv S p Inv) :
    ∀ s s₁ s₂, Inv s → PStep S (globalenvC p) s s₁ → PStep S (globalenvC p) s s₂ →
      s₁ = s₂ ∨ Join (Csem.semantics S p) (PStep S (globalenvC p)) s₁ s₂ := by
  intro s s₁ s₂ hs h1 h2
  obtain ⟨f, E, k, e, m, rfl⟩ := pstep_source h1
  obtain ⟨hgood, hnv⟩ := hI.focus hs
  rcases join2 hgood hnv h1 h2 with h | h
  · exact Or.inl h
  · exact Or.inr (pjoin_join h)

/-! ### Debt interface -/

/-- The outcome of an expression step that is not `Stuckstate`, taken before
and after `n` inert reductions, is `Ahead n`. -/
theorem commute_ahead {ge : CGenv} {e : CEnv} {f : Function} {k : Cont} {n : Nat}
    {s₂ s₃ : CState} (hc : InertDebt.Commute ge e f k n s₂ s₃) (hns : s₂ ≠ .Stuckstate) :
    Ahead ge n s₂ s₃ := by
  have hk := InertDebt.ContRel.refl (R := fun e n x y => IStepN ge e n x y)
    (fun _ a => IStepN.zero a) k
  cases hc with
  | @expr a₁ a₂ m' h =>
      have := InertDebt.StateRel.expr (Rx := fun e n x y => IStepN ge e n x y) (f := f)
        (m := m') h hk
      rwa [Nat.add_zero] at this
  | @call fd vs C₁ C₂ ty m' h =>
      have := InertDebt.StateRel.call (Rx := fun e n x y => IStepN ge e n x y)
        (fd := fd) (vs := vs) (m := m')
        (InertDebt.ContRel.kcall (f := f) (ty := ty) (fun _ => h _) hk)
      rwa [Nat.add_zero] at this
  | stuck => exact absurd rfl hns

/-- `x` is `v` after `j` inert reductions, and the call or builtin enabled in
`v` is still pending (the memory is unchanged). -/
def Pend (S : ExtSpec) (p : CsyntaxProgram) (Inv : CState → Prop) (j : Nat)
    (v x : CState) : Prop :=
  Inv v ∧ Inv x ∧ ∃ (f : Function) (C : Expr → Expr) (h : Expr) (k : Cont) (e : CEnv)
    (m : Mem) (a : Expr),
    v = .ExprState f (C h) k e m ∧ Context .RV .RV C ∧ EffectAt S (globalenvC p) h m ∧
      IStepN (globalenvC p) e j (C h) a ∧ x = .ExprState f a k e m

theorem pend_start (hI : FocusInv S p Inv) :
    ∀ v t w u₁, Inv v → Step S (globalenvC p) v t w → ¬ PStep S (globalenvC p) v w →
      PStep S (globalenvC p) v u₁ → Pend S p Inv 1 v u₁ := by
  intro v t w u₁ hv hw hnp hpu
  obtain ⟨f, E, k, e, m, rfl⟩ := pstep_source hpu
  obtain ⟨hgood, hnv⟩ := hI.focus hv
  obtain ⟨C, h, hC, rfl, heff, -, -⟩ := impure_effect hnv hpu hw hnp
  obtain ⟨a', hi, rfl⟩ := pstep_effect_inert hgood hC heff hpu
  exact ⟨hv, hI.step hv (pstep_step hpu), f, C, h, k, e, m, a', rfl, hC, heff, .one hi, rfl⟩

/-- A pending state can step, whatever the initial and final states. -/
theorem pend_nostuck_gen {I : CState → Prop} {F : CState → I32 → Prop} :
    ∀ j v x, Pend S p Inv j v x →
      ¬ Safety.Stuck (InertDebt.csemWith S (globalenvC p) I F) x := by
  rintro j v x ⟨-, -, f, C, h, k, e, m, a, rfl, hC, heff, hi, rfl⟩ hstuck
  obtain ⟨C', hC', rfl, -⟩ := InertDebt.istepN_split hC heff.frozen hi
  rcases heff with ⟨fd, vs, ty, hc⟩ | ⟨-, t, h', m', hr⟩
  · exact hstuck.1 _ _ (Or.inl (.step_call C' f h k e m fd vs ty hc hC'))
  · exact hstuck.1 _ _ (Or.inl (.step_rred C' f h k e m t h' m' hr hC'))

theorem pend_nostuck :
    ∀ j v x, Pend S p Inv j v x → ¬ Safety.Stuck (Csem.semantics S p) x :=
  pend_nostuck_gen (I := InitialState p) (F := FinalState)

theorem pend_step (hI : FocusInv S p Inv) :
    ∀ j v x t y, Pend S p Inv j v x → Step S (globalenvC p) x t y →
      Pend S p Inv (j + 1) v y ∨
        ∃ t' w', Step S (globalenvC p) v t' w' ∧ ¬ PStep S (globalenvC p) v w' ∧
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
  -- one more inert step: `Pend (j + 1)`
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
          exact Or.inl (more hC₂ hxe.symm hir hy)
    | step_rred C₂ _ r₂ _ _ _ t r₂' m' hr hC₂ =>
        rcases effect_unique2 hC' hC₂ hgx hred hnef hxe.symm with
          ⟨-, rfl, hCC⟩ | ⟨-, hnot⟩ | ⟨hin, -⟩
        · rcases heff with ⟨_, _, _, hc⟩ | ⟨hb, -⟩
          · cases hc; cases hr
          · refine Or.inr ⟨t, .ExprState f (C r₂') k e m',
              Or.inl (.step_rred C f _ k e m t r₂' m' hr hC),
              builtin_not_pstep hgv hC hb hr, ?_⟩
            have := InertDebt.StateRel.expr (Rx := fun e n x y => IStepN (globalenvC p) e n x y)
              (f := f) (m := m') (hsteps r₂') hk
            rw [Nat.add_zero, ← funext hCC] at this
            exact this
        · exact absurd (Or.inl ⟨_, _, _, hr⟩) hnot
        · obtain ⟨hir, rfl, rfl⟩ := InertSem.inertK_rred hin (.ctx_top _) rfl hr
          exact Or.inl (more hC₂ hxe.symm hir hy)
    | step_call C₂ _ r₂ _ _ _ fd vs ty hc hC₂ =>
        rcases effect_unique2 hC' hC₂ hgx hred hnef hxe.symm with
          ⟨-, rfl, hCC⟩ | ⟨-, hnot⟩ | ⟨hin, -⟩
        · refine Or.inr ⟨E0, .Callstate fd vs (.Kcall f e C ty k) m,
            Or.inl (.step_call C f _ k e m fd vs ty hc hC), pstep_not_callstate, ?_⟩
          have := InertDebt.StateRel.call (Rx := fun e n x y => IStepN (globalenvC p) e n x y)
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

theorem mixed (hI : FocusInv S p Inv) :
    ∀ s s₁ t s₂, Inv s → PStep S (globalenvC p) s s₁ → Step S (globalenvC p) s t s₂ →
      ¬ PStep S (globalenvC p) s s₂ →
      ∃ t' s₃, Step S (globalenvC p) s₁ t' s₃ ∧ Ahead (globalenvC p) 1 s₂ s₃ := by
  intro s s₁ t s₂ hs hp hstep hnp
  obtain ⟨f, E, k, e, m, rfl⟩ := pstep_source hp
  obtain ⟨hgood, hnv⟩ := hI.focus hs
  obtain ⟨C, h, hC, rfl, heff, hes, hns⟩ := impure_effect hnv hp hstep hnp
  obtain ⟨a', hi, rfl⟩ := pstep_effect_inert hgood hC heff hp
  rcases InertDebt.istep_strip hi hes with ⟨-, rfl⟩ | ⟨s₃, hs₃, hc⟩
  · exact absurd hp hnp
  · exact ⟨t, s₃, Or.inl hs₃, commute_ahead hc hns⟩

/-- **The debt interface for Csem** under an abstract R2 invariant. -/
def debtHyps (hI : FocusInv S p Inv) :
    DebtHyps (Csem.semantics S p) Inv (PStep S (globalenvC p)) where
  Ahead := Ahead (globalenvC p)
  ahead_transport j b a n h hb := InertDebt.ahead_transport n j b a h hb
  behind_transport j b a n h hb := InertDebt.behind_transport n j b a h hb
  Pend := Pend S p Inv
  pend_start := pend_start hI
  pend_step := pend_step hI
  pend_nostuck := pend_nostuck
  mixed := mixed hI

/-- **`Hyps2.mixed_strip`** for Csem. -/
theorem mixed_strip (hI : FocusInv S p Inv) :
    ∀ s s₁ t s₂ n, Inv s → PStep S (globalenvC p) s s₁ → Step S (globalenvC p) s t s₂ →
      ¬ PStep S (globalenvC p) s s₂ →
      BadN (Csem.semantics S p) n s₂ → ∃ m, m ≤ n + 1 ∧ BadN (Csem.semantics S p) m s₁ :=
  (debtHyps hI).mixed_strip

/-- **`Hyps2.postpone`** for Csem, with the exact rank bound `m ≤ n`. -/
theorem postpone (hI : FocusInv S p Inv) :
    ∀ v t w u₁ n, Inv v → Step S (globalenvC p) v t w → ¬ PStep S (globalenvC p) v w →
      PStep S (globalenvC p) v u₁ → BadN (Csem.semantics S p) n u₁ →
      ∃ t' w' m, Step S (globalenvC p) v t' w' ∧ ¬ PStep S (globalenvC p) v w' ∧ m ≤ n ∧
        BadN (Csem.semantics S p) m w' :=
  (debtHyps hI).postpone

end Hyps

/-! ## Instantiation with `StateInvariant2` -/

/-- The reflection invariant of the R2 chain: stuck, or `StateInvariant2`. -/
def Inv2 (p : CsyntaxProgram) (s : CState) : Prop :=
  s = .Stuckstate ∨ RuntimeInvariantR2.StateInvariant2 (globalenvC p) s

theorem inv2_step {firstUnused : Ident} {S : ExtSpec} {p : CsyntaxProgram}
    (hwf : VerifierWF.Wf firstUnused p) {s s' : CState} {t : Trace}
    (hs : Inv2 p s) (hstep : Step S (globalenvC p) s t s') : Inv2 p s' := by
  rcases hs with rfl | hs
  · exact (stuckstate_nostep hstep).elim
  · by_cases h : s' = .Stuckstate
    · exact Or.inl h
    · exact Or.inr (RuntimeInvariantR2.stateInvariant2_step hwf hstep hs h)

/-- `Inv2` meets the abstract interface, for verifier-accepted programs. -/
theorem focusInv_wf {firstUnused : Ident} {S : ExtSpec} {p : CsyntaxProgram}
    (hwf : VerifierWF.Wf firstUnused p) : FocusInv S p (Inv2 p) where
  focus := by
    intro f a k e m hs
    rcases hs with h | hs
    · cases h
    · exact ⟨hs.ordering.2.1, hs.nonvolatile.2.1⟩
  step := fun hs hstep => inv2_step hwf hs hstep

end CsemConfluenceR2
end SafeCompCert
