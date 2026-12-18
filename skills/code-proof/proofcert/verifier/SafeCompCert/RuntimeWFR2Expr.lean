/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.RuntimeWFR2

/-!
# Expression-step preservation of the R2 runtime invariant (U4)

R2 analogue of `RuntimeWFExpr`.  The key new obligation is closure of
`NoUnseqR2 B` under every Csem reduction in context.  Since `NoUnseqR2` is a
*pairwise* compatibility of the operands of each unordered node, it suffices
that the reduced subterm *refines* its source (`ExprRefines2`):

* effect-freedom is preserved;
* an inert l-value stays an inert l-value of the same type
  (`Evar x ty` ⟶ `Eloc b 0 .Full ty`);
* an inert r-value stays inert (it can only reduce to a value);
* the R2 discipline itself is preserved.

Refinement lifts through every Csem `Context` (`context_refines2`), so a
sibling operand is never affected: if it was inert, or effect-free, it stays
so, and the reduced operand stays compatible with it.  Nothing here depends on
memory: the binding predicate `B` is arbitrary (in the invariant it is
`BoundE ge e`, which no expression step changes).
-/

namespace SafeCompCert
namespace RuntimeWFR2

open CompCert
open UnorderedR2
open VerifierWF (EffectFree effectFreeExpr)

section Refine

variable {B : BoundPred}

/-! ## Operand refinement -/

/-- Refinement of a single unordered operand (kind preserved). -/
def OpRefines (B : BoundPred) (p q : Kind × Expr) : Prop :=
  p.1 = q.1 ∧ (EffectFree p.2 → EffectFree q.2) ∧ (InertK B p.1 p.2 → InertK B q.1 q.2)

/-- Pointwise refinement of an operand list. -/
inductive OpsRefine (B : BoundPred) : List (Kind × Expr) → List (Kind × Expr) → Prop where
  | nil : OpsRefine B [] []
  | cons {p q : Kind × Expr} {l l' : List (Kind × Expr)} :
      OpRefines B p q → OpsRefine B l l' → OpsRefine B (p :: l) (q :: l')

theorem opRefines_refl (p : Kind × Expr) : OpRefines B p p := ⟨rfl, id, id⟩

theorem opsRefine_refl : ∀ l : List (Kind × Expr), OpsRefine B l l
  | [] => .nil
  | p :: l => .cons (opRefines_refl p) (opsRefine_refl l)

theorem unord2_refine {k₁ k₁' k₂ k₂' : Kind} {e₁ e₁' e₂ e₂' : Expr}
    (hp : OpRefines B (k₁, e₁) (k₁', e₁')) (hq : OpRefines B (k₂, e₂) (k₂', e₂'))
    (h : Unord2 B k₁ e₁ k₂ e₂) : Unord2 B k₁' e₁' k₂' e₂' := by
  rcases h with ⟨h₁, h₂⟩ | h | h
  · exact .inl ⟨hp.2.1 h₁, hq.2.1 h₂⟩
  · exact .inr (.inl (hp.2.2 h))
  · exact .inr (.inr (hq.2.2 h))

theorem opsRefine_mem {l l' : List (Kind × Expr)} (h : OpsRefine B l l')
    {q' : Kind × Expr} (hq : q' ∈ l') : ∃ q ∈ l, OpRefines B q q' := by
  induction h with
  | nil => simp at hq
  | cons hp _ ih =>
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨_, List.mem_cons_self .., hp⟩
      · obtain ⟨q, hm, hr⟩ := ih hq
        exact ⟨q, List.mem_cons_of_mem _ hm, hr⟩

theorem unordArgs_refine {l l' : List (Kind × Expr)} (h : OpsRefine B l l')
    (hu : UnordArgs B l) : UnordArgs B l' := by
  induction h with
  | nil => trivial
  | @cons p q l l' hp _ ih =>
      obtain ⟨kp, ep⟩ := p
      obtain ⟨kq, eq⟩ := q
      refine ⟨fun r' hr' => ?_, ih hu.2⟩
      obtain ⟨r, hr, hrr⟩ := opsRefine_mem (by assumption) hr'
      obtain ⟨kr, er⟩ := r
      obtain ⟨kr', er'⟩ := r'
      exact unord2_refine hp hrr (hu.1 _ hr)

/-! ## Expression refinement -/

/-- A reduct refines its source. -/
def ExprRefines2 (B : BoundPred) (a a' : Expr) : Prop :=
  (EffectFree a → EffectFree a') ∧
  (InertL B a → InertL B a' ∧ a'.typeof = a.typeof) ∧
  (Inert B a → Inert B a') ∧
  (NoUnseqR2 B a → NoUnseqR2 B a')

/-- List counterpart, on the r-value operands of the list. -/
def ExprlistRefines2 (B : BoundPred) (es es' : Exprlist) : Prop :=
  OpsRefine B (rvOperands es) (rvOperands es') ∧
  (NoUnseqR2List B es → NoUnseqR2List B es')

theorem ExprRefines2.rv {a a' : Expr} (h : ExprRefines2 B a a') :
    OpRefines B (.RV, a) (.RV, a') := ⟨rfl, h.1, h.2.2.1⟩

theorem ExprRefines2.lv {a a' : Expr} (h : ExprRefines2 B a a') :
    OpRefines B (.LV, a) (.LV, a') := ⟨rfl, h.1, fun hi => (h.2.1 hi).1⟩

/-- Refinement lifts through every Csem reduction context. -/
theorem context_refines2 {a a' : Expr} (h : ExprRefines2 B a a')
    {k₁ k₂ : Kind} {C : Expr → Expr} (hC : Context k₁ k₂ C) :
    ExprRefines2 B (C a) (C a') := by
  induction hC using Context.rec
    (motive_2 := fun C _ => ExprlistRefines2 B (C a) (C a')) with
  | ctx_top => exact h
  | ctx_deref _ _ _ ih | ctx_field _ _ _ _ ih | ctx_unop _ _ _ _ ih
  | ctx_cast _ _ _ ih | ctx_paren _ _ _ _ ih =>
      refine ⟨ih.1, ?_, ?_, ih.2.2.2⟩ <;> intro hi <;> cases hi
  | ctx_rvalof _ _ _ ih =>
      refine ⟨ih.1, ?_, ?_, ih.2.2.2⟩
      · intro hi; cases hi
      · intro hi
        cases hi with
        | valof hl hd hty =>
            obtain ⟨hl', hty'⟩ := ih.2.1 hl
            exact .valof hl' hd (hty'.trans hty)
  | ctx_addrof _ _ _ ih =>
      refine ⟨ih.1, ?_, ?_, ih.2.2.2⟩
      · intro hi; cases hi
      · intro hi
        cases hi with
        | addrof hl => exact .addrof (ih.2.1 hl).1
  | ctx_binop_left _ _ _ _ _ ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hf
        simp only [EffectFree, effectFreeExpr, Bool.and_eq_true] at hf ⊢
        exact ⟨ih.1 hf.1, hf.2⟩
      · intro hi; cases hi
      · intro hi; cases hi
      · intro hn
        exact ⟨unord2_refine ih.rv (opRefines_refl _) hn.1, ih.2.2.2 hn.2.1, hn.2.2⟩
  | ctx_binop_right _ _ _ _ _ ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hf
        simp only [EffectFree, effectFreeExpr, Bool.and_eq_true] at hf ⊢
        exact ⟨hf.1, ih.1 hf.2⟩
      · intro hi; cases hi
      · intro hi; cases hi
      · intro hn
        exact ⟨unord2_refine (opRefines_refl _) ih.rv hn.1, hn.2.1, ih.2.2.2 hn.2.2⟩
  | ctx_seqand _ _ _ _ ih | ctx_seqor _ _ _ _ ih | ctx_comma _ _ _ _ ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hf
        simp only [EffectFree, effectFreeExpr, Bool.and_eq_true] at hf ⊢
        exact ⟨ih.1 hf.1, hf.2⟩
      · intro hi; cases hi
      · intro hi; cases hi
      · intro hn
        exact ⟨ih.2.2.2 hn.1, hn.2⟩
  | ctx_condition _ _ _ _ _ ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hf
        simp only [EffectFree, effectFreeExpr, Bool.and_eq_true] at hf ⊢
        exact ⟨⟨ih.1 hf.1.1, hf.1.2⟩, hf.2⟩
      · intro hi; cases hi
      · intro hi; cases hi
      · intro hn
        exact ⟨ih.2.2.2 hn.1, hn.2⟩
  | ctx_assign_left _ _ _ _ ih | ctx_assignop_left _ _ _ _ _ _ ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hf; simp [EffectFree, effectFreeExpr] at hf
      · intro hi; cases hi
      · intro hi; cases hi
      · intro hn
        exact ⟨unord2_refine ih.lv (opRefines_refl _) hn.1, ih.2.2.2 hn.2.1, hn.2.2⟩
  | ctx_assign_right _ _ _ _ ih | ctx_assignop_right _ _ _ _ _ _ ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hf; simp [EffectFree, effectFreeExpr] at hf
      · intro hi; cases hi
      · intro hi; cases hi
      · intro hn
        exact ⟨unord2_refine (opRefines_refl _) ih.rv hn.1, hn.2.1, ih.2.2.2 hn.2.2⟩
  | ctx_postincr _ _ _ _ ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hf; simp [EffectFree, effectFreeExpr] at hf
      · intro hi; cases hi
      · intro hi; cases hi
      · intro hn
        exact ⟨ih.1 hn.1, ih.2.2.2 hn.2⟩
  | ctx_call_left _ _ _ _ ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hf; simp [EffectFree, effectFreeExpr] at hf
      · intro hi; cases hi
      · intro hi; cases hi
      · intro hn
        exact ⟨unordArgs_refine (.cons ih.rv (opsRefine_refl _)) hn.1, ih.2.2.2 hn.2.1,
          hn.2.2⟩
  | ctx_call_right _ _ _ _ ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hf; simp [EffectFree, effectFreeExpr] at hf
      · intro hi; cases hi
      · intro hi; cases hi
      · intro hn
        exact ⟨unordArgs_refine (.cons (opRefines_refl _) ih.1) hn.1, hn.2.1, ih.2 hn.2.2⟩
  | ctx_builtin _ _ _ _ _ ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hf; simp [EffectFree, effectFreeExpr] at hf
      · intro hi; cases hi
      · intro hi; cases hi
      · intro hn
        exact ⟨unordArgs_refine ih.1 hn.1, ih.2 hn.2⟩
  | ctx_list_head _ _ _ ih =>
      exact ⟨.cons ih.rv (opsRefine_refl _), fun hn => ⟨ih.2.2.2 hn.1, hn.2⟩⟩
  | ctx_list_tail _ _ _ ih =>
      exact ⟨.cons (opRefines_refl _) ih.1, fun hn => ⟨hn.1, ih.2 hn.2⟩⟩

/-! ## Moving the discipline between an expression and its redex -/

mutual

/-- A redex selected by a context inherits the R2 discipline. -/
theorem noUnseqR2_of_context {k₁ k₂ : Kind} {C : Expr → Expr} {a : Expr}
    (hC : Context k₁ k₂ C) (h : NoUnseqR2 B (C a)) : NoUnseqR2 B a := by
  induction hC using Context.rec
    (motive_2 := fun C _ => NoUnseqR2List B (C a) → NoUnseqR2 B a)
    <;> simp_all [NoUnseqR2, NoUnseqR2List]

/-- List-context counterpart of `noUnseqR2_of_context`. -/
theorem noUnseqR2_of_contextlist {k : Kind} {C : Expr → Exprlist} {a : Expr}
    (hC : Contextlist k C) (h : NoUnseqR2List B (C a)) : NoUnseqR2 B a := by
  induction hC using Contextlist.rec
    (motive_1 := fun _ C _ => NoUnseqR2 B (C a) → NoUnseqR2 B a)
    <;> simp_all [NoUnseqR2, NoUnseqR2List]

end

/-- Replacing a redex by a refining reduct preserves the R2 discipline of the
whole expression. -/
theorem noUnseqR2_context_replace {k₁ k₂ : Kind} {C : Expr → Expr} {a a' : Expr}
    (hC : Context k₁ k₂ C) (hwhole : NoUnseqR2 B (C a))
    (hafter : NoUnseqR2 B a')
    (hef : EffectFree a → EffectFree a')
    (hinL : InertL B a → InertL B a' ∧ a'.typeof = a.typeof)
    (hin : Inert B a → Inert B a') :
    NoUnseqR2 B (C a') :=
  (context_refines2 ⟨hef, hinL, hin, fun _ => hafter⟩ hC).2.2.2 hwhole

/-! ## Head reductions refine -/

/-- Every l-value head reduction refines its source (for any binding
predicate). -/
theorem lred_refines2 {ge : CGenv} {e : CEnv} {a a' : Expr} {m m' : Mem}
    (hred : Lred ge e a m a' m') : ExprRefines2 B a a' := by
  cases hred with
  | red_var_local | red_var_global =>
      refine ⟨fun _ => rfl, fun _ => ⟨.loc, rfl⟩, ?_, fun _ => trivial⟩
      intro hi; cases hi
  | red_deref | red_field_struct | red_field_union =>
      refine ⟨fun _ => rfl, ?_, ?_, fun _ => trivial⟩ <;> intro hi <;> cases hi

/-- Every r-value head reduction refines its source (for any binding
predicate). -/
theorem rred_refines2 {S : ExtSpec} {ge : CGenv} {a a' : Expr} {m m' : Mem}
    {t : Trace} (hred : Rred S ge a m t a' m') : ExprRefines2 B a a' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hf
    cases hred <;> simp_all [EffectFree, effectFreeExpr]
    all_goals split <;> simp_all
  · intro hi
    cases hred <;> cases hi
  · intro hi
    cases hred <;> first | exact .val | cases hi
  · intro hn
    cases hred with
    | red_seqand_true | red_seqor_false => exact hn.2
    | red_condition _ _ _ _ _ b =>
        cases b
        · exact hn.2.2
        · exact hn.2.1
    | red_comma => exact hn.2
    | red_assignop =>
        exact ⟨.inl ⟨rfl, rfl⟩, trivial, .inl ⟨rfl, rfl⟩, trivial, trivial⟩
    | red_postincr =>
        exact ⟨⟨.inl ⟨rfl, rfl⟩, trivial, .inl ⟨rfl, rfl⟩, trivial, trivial⟩, trivial⟩
    | _ => trivial

end Refine

/-! ## Csem expression steps -/

/-- Every non-stuck Csem expression step preserves `StateGood2`, provided
internal functions reachable by function values are entry-good. -/
theorem stateGood2_estep {S : ExtSpec} {ge : CGenv}
    (hfun : InternalFunctionsGood2 ge)
    {source target : CState} {trace : Trace}
    (hstep : Estep S ge source trace target)
    (hsource : StateGood2 ge source)
    (hnonstuck : target ≠ .Stuckstate) :
    StateGood2 ge target := by
  cases hstep with
  | step_lred context function before k environment memory after afterMemory
      hred hcontext =>
      have hr := lred_refines2 (B := BoundE ge environment) hred
      exact ⟨hsource.1,
        noUnseqR2_context_replace hcontext hsource.2.1
          (hr.2.2.2 (noUnseqR2_of_context hcontext hsource.2.1)) hr.1 hr.2.1 hr.2.2.1,
        hsource.2.2⟩
  | step_rred context function before k environment memory stepTrace after afterMemory
      hred hcontext =>
      have hr := rred_refines2 (B := BoundE ge environment) hred
      exact ⟨hsource.1,
        noUnseqR2_context_replace hcontext hsource.2.1
          (hr.2.2.2 (noUnseqR2_of_context hcontext hsource.2.1)) hr.1 hr.2.1 hr.2.2.1,
        hsource.2.2⟩
  | step_call context caller call k environment memory fd args ty hcall hcontext =>
      cases hcall with
      | red_call value functionType callMemory argumentTypes resultType callingConvention
          arguments callType callee callArgs hfind hcast htype hclassify =>
          have hcallGood : ∀ e₀, ContGood2 ge e₀ (.Kcall caller environment context ty k) :=
            fun _ => ⟨hsource.1,
              fun result => noUnseqR2_context_replace hcontext hsource.2.1 trivial
                (fun _ => rfl) (fun hi => by cases hi) (fun hi => by cases hi),
              hsource.2.2⟩
          cases fd with
          | External ef args result callingConvention => exact hcallGood
          | Internal function => exact ⟨hfun hfind, hcallGood⟩
  | step_stuck => exact False.elim (hnonstuck rfl)

end RuntimeWFR2
end SafeCompCert
