/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.Cstrategy

/-!
# Determinism of simple Cstrategy evaluation

The big-step relations used by `Cstrategy` for simple expressions are
functional.  These lemmas isolate the uniqueness facts needed by the
reordering proof.
-/

namespace CompCert
namespace CstrategyDeterminism

open Cstrategy

private theorem loadBitfield_deterministic {ty sz sg pos width m addr v₁ v₂}
    (h₁ : LoadBitfield ty sz sg pos width m addr v₁)
    (h₂ : LoadBitfield ty sz sg pos width m addr v₂) : v₁ = v₂ := by
  cases h₁
  cases h₂
  grind

/-- A nonvolatile location read has a unique result. -/
theorem derefLoc_nonvolatile_deterministic
    {ge : CGenv} {ty : CType} {m : Mem} {b : Block} {ofs : Ptrofs}
    {bf : Bitfield} {v₁ v₂ : Val}
    (hnv : typeIsVolatile ty = false)
    (h₁ : DerefLoc ge ty m b ofs bf E0 v₁)
    (h₂ : DerefLoc ge ty m b ofs bf E0 v₂) : v₁ = v₂ := by
  cases h₁ <;> cases h₂ <;> grind [loadBitfield_deterministic]

private theorem evalSimpleRvalue_deterministic_aux
    {ge : CGenv} {e : CEnv} {m : Mem} {a : Expr} {v₁ : Val}
    (h₁ : EvalSimpleRvalue ge e m a v₁) :
    ∀ v₂, EvalSimpleRvalue ge e m a v₂ → v₁ = v₂ := by
  induction h₁ using EvalSimpleRvalue.rec
    (motive_1 := fun a b₁ ofs₁ bf₁ _ =>
      ∀ b₂ ofs₂ bf₂, EvalSimpleLvalue ge e m a b₂ ofs₂ bf₂ →
        b₁ = b₂ ∧ ofs₁ = ofs₂ ∧ bf₁ = bf₂) with
  | esl_loc =>
      rename_i b₂ ofs₂ bf₂ h₂
      cases h₂
      exact ⟨rfl, rfl, rfl⟩
  | esl_var_local x ty b hget =>
      rename_i b₂ ofs₂ bf₂ h₂
      cases h₂ with
      | esl_var_local _ _ b' hget' => grind
      | esl_var_global _ _ b' hnone hfind => grind
  | esl_var_global x ty b hnone hfind =>
      rename_i b₂ ofs₂ bf₂ h₂
      cases h₂ with
      | esl_var_local _ _ b' hget => grind
      | esl_var_global _ _ b' hnone' hfind' => grind
  | esl_deref r ty b ofs hr ih =>
      rename_i b₂ ofs₂ bf₂ h₂
      cases h₂ with
      | esl_deref _ _ b' ofs' hr' =>
          have hv := ih _ hr'
          grind
  | esl_field_struct r field ty b ofs id co attr delta bf hr hty hco hoff ih =>
      rename_i b₂ ofs₂ bf₂ h₂
      cases h₂ with
      | esl_field_struct _ _ _ b' ofs' id' co' attr' delta' bf' hr' hty' hco' hoff' =>
          have hv := ih _ hr'
          grind
      | esl_field_union _ _ _ b' ofs' id' co' attr' delta' bf' hr' hty' hco' hoff' =>
          have hv := ih _ hr'
          grind
  | esl_field_union r field ty b ofs id co attr delta bf hr hty hoff hco ih =>
      rename_i b₂ ofs₂ bf₂ h₂
      cases h₂ with
      | esl_field_struct _ _ _ b' ofs' id' co' attr' delta' bf' hr' hty' hco' hoff' =>
          have hv := ih _ hr'
          grind
      | esl_field_union _ _ _ b' ofs' id' co' attr' delta' bf' hr' hty' hco' hoff' =>
          have hv := ih _ hr'
          grind
  | esr_val =>
      intro v₂ h₂
      cases h₂
      rfl
  | esr_rvalof b ofs bf l ty v hl hty hnv hderef ih =>
      intro v₂ h₂
      cases h₂ with
      | esr_rvalof b' ofs' bf' _ _ v' hl' hty' hnv' hderef' =>
          obtain ⟨rfl, rfl, rfl⟩ := ih _ _ _ hl'
          exact derefLoc_nonvolatile_deterministic hnv hderef hderef'
  | esr_addrof b ofs l ty hl ih =>
      intro v₂ h₂
      cases h₂ with
      | esr_addrof b' ofs' _ _ hl' =>
          obtain ⟨rfl, rfl, _⟩ := ih _ _ _ hl'
          rfl
  | esr_unop op r ty x v hr hop ih =>
      intro v₂ h₂
      cases h₂ with
      | esr_unop _ _ _ x' v' hr' hop' =>
          have hx := ih _ hr'
          subst x'
          grind
  | esr_binop op r₁ r₂ ty x₁ x₂ v hr₁ hr₂ hop ih₁ ih₂ =>
      intro v₂ h₂
      cases h₂ with
      | esr_binop _ _ _ _ y₁ y₂ v' hs₁ hs₂ hop' =>
          have hx₁ := ih₁ _ hs₁
          have hx₂ := ih₂ _ hs₂
          subst y₁
          subst y₂
          grind
  | esr_cast ty r x v hr hcast ih =>
      intro v₂ h₂
      cases h₂ with
      | esr_cast _ _ x' v' hr' hcast' =>
          have hx := ih _ hr'
          subst x'
          grind
  | esr_sizeof =>
      intro v₂ h₂
      cases h₂
      rfl
  | esr_alignof =>
      intro v₂ h₂
      cases h₂
      rfl

/-- Simple l-value evaluation determines its block, offset, and bit-field. -/
theorem evalSimpleLvalue_deterministic
    {ge : CGenv} {e : CEnv} {m : Mem} {a : Expr}
    {b₁ b₂ : Block} {ofs₁ ofs₂ : Ptrofs} {bf₁ bf₂ : Bitfield}
    (h₁ : EvalSimpleLvalue ge e m a b₁ ofs₁ bf₁)
    (h₂ : EvalSimpleLvalue ge e m a b₂ ofs₂ bf₂) :
    b₁ = b₂ ∧ ofs₁ = ofs₂ ∧ bf₁ = bf₂ := by
  cases h₁ <;> cases h₂ <;>
    grind [evalSimpleRvalue_deterministic_aux]

/-- Simple r-value evaluation determines its value. -/
theorem evalSimpleRvalue_deterministic
    {ge : CGenv} {e : CEnv} {m : Mem} {a : Expr} {v₁ v₂ : Val}
    (h₁ : EvalSimpleRvalue ge e m a v₁)
    (h₂ : EvalSimpleRvalue ge e m a v₂) : v₁ = v₂ :=
  evalSimpleRvalue_deterministic_aux h₁ v₂ h₂

/-- Simple argument-list evaluation determines the resulting values. -/
theorem evalSimpleList_deterministic
    {ge : CGenv} {e : CEnv} {m : Mem} {args : Exprlist}
    {types : List CType} {values₁ values₂ : List Val}
    (h₁ : EvalSimpleList ge e m args types values₁)
    (h₂ : EvalSimpleList ge e m args types values₂) : values₁ = values₂ := by
  induction h₁ generalizing values₂ with
  | esrl_nil =>
      cases h₂
      rfl
  | esrl_cons r rs ty tys value head values hr hcast hrs ih =>
      cases h₂ with
      | esrl_cons _ _ _ _ value' head' values' hr' hcast' hrs' =>
          have hhead : head = head' := evalSimpleRvalue_deterministic hr hr'
          subst head'
          have hvalue : value = value' := by grind
          subst value'
          rw [ih hrs']

end CstrategyDeterminism
end CompCert
