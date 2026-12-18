/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.VerifierWF

/-!
# Logical consequences of `VerifierWF`

This module exposes the non-volatility guarantees enforced by the executable
checker as structural propositions suitable for semantic proofs.
-/

namespace SafeCompCert
namespace VerifierWFProofs

open CompCert

/-- External operations rejected by `VerifierWF` because their semantics is
explicitly volatile or opaque. -/
def NonvolatileExternal : ExternalFunction → Prop
  | .EF_vload _ | .EF_vstore _ | .EF_inline_asm _ _ _ => False
  | _ => True

mutual

/-- Every type occurring in an expression is non-volatile, every subexpression
has the same property, and explicit volatile builtins are absent. -/
def NonvolatileExpr : Expr → Prop
  | .Eval _ ty | .Evar _ ty | .Eloc _ _ _ ty => VerifierWF.TypeNonvolatile ty
  | .Efield e _ ty | .Evalof e ty | .Ederef e ty | .Eaddrof e ty
  | .Eunop _ e ty | .Ecast e ty | .Epostincr _ e ty =>
      NonvolatileExpr e ∧ VerifierWF.TypeNonvolatile ty
  | .Ebinop _ e₁ e₂ ty | .Eseqand e₁ e₂ ty | .Eseqor e₁ e₂ ty
  | .Eassign e₁ e₂ ty | .Ecomma e₁ e₂ ty =>
      NonvolatileExpr e₁ ∧ NonvolatileExpr e₂ ∧
        VerifierWF.TypeNonvolatile ty
  | .Econdition e₁ e₂ e₃ ty =>
      NonvolatileExpr e₁ ∧ NonvolatileExpr e₂ ∧ NonvolatileExpr e₃ ∧
        VerifierWF.TypeNonvolatile ty
  | .Esizeof operandTy ty | .Ealignof operandTy ty =>
      VerifierWF.TypeNonvolatile operandTy ∧ VerifierWF.TypeNonvolatile ty
  | .Eassignop _ lhs rhs resultTy ty =>
      NonvolatileExpr lhs ∧ NonvolatileExpr rhs ∧
        VerifierWF.TypeNonvolatile resultTy ∧ VerifierWF.TypeNonvolatile ty
  | .Ecall callee args ty =>
      NonvolatileExpr callee ∧ NonvolatileExprList args ∧
        VerifierWF.TypeNonvolatile ty
  | .Ebuiltin ef tys args ty =>
      NonvolatileExternal ef ∧
        (∀ argTy ∈ tys, VerifierWF.TypeNonvolatile argTy) ∧
        NonvolatileExprList args ∧ VerifierWF.TypeNonvolatile ty
  | .Eparen e castTy ty =>
      NonvolatileExpr e ∧ VerifierWF.TypeNonvolatile castTy ∧
        VerifierWF.TypeNonvolatile ty

/-- List counterpart of `NonvolatileExpr`. -/
def NonvolatileExprList : Exprlist → Prop
  | .Enil => True
  | .Econs e es => NonvolatileExpr e ∧ NonvolatileExprList es

end

mutual

/-- Every expression embedded in a statement is non-volatile. -/
def NonvolatileStatement : Statement → Prop
  | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => True
  | .Sdo e => NonvolatileExpr e
  | .Ssequence first second =>
      NonvolatileStatement first ∧ NonvolatileStatement second
  | .Sifthenelse condition yes no =>
      NonvolatileExpr condition ∧ NonvolatileStatement yes ∧
        NonvolatileStatement no
  | .Swhile condition body | .Sdowhile condition body =>
      NonvolatileExpr condition ∧ NonvolatileStatement body
  | .Sfor init condition increment body =>
      NonvolatileStatement init ∧ NonvolatileExpr condition ∧
        NonvolatileStatement increment ∧ NonvolatileStatement body
  | .Sreturn none => True
  | .Sreturn (some result) => NonvolatileExpr result
  | .Sswitch selector cases =>
      NonvolatileExpr selector ∧ NonvolatileLabeledStatements cases
  | .Slabel _ body => NonvolatileStatement body

/-- Labeled-statement counterpart of `NonvolatileStatement`. -/
def NonvolatileLabeledStatements : LabeledStatements → Prop
  | .LSnil => True
  | .LScons _ statement rest =>
      NonvolatileStatement statement ∧ NonvolatileLabeledStatements rest

end


/-- Program-level non-volatility fact needed by execution invariants: every
internal function body has the structural property above. -/
def ProgramNonvolatile (program : CsyntaxProgram) : Prop :=
  ∀ id function,
    (id, Globdef.Gfun (CFundef.Internal function)) ∈ program.progDefs →
      NonvolatileStatement function.fnBody

private def checkedType (path : String) (ty : CType) :
    List VerifierWF.Diagnostic :=
  if VerifierWF.typeContainsVolatile ty then
    [{ code := .volatileType, path,
       message := "volatile-qualified types are outside VerifierWF" }]
  else []

private theorem checkedType_nonvolatile {path : String} {ty : CType}
    (h : checkedType path ty = []) : VerifierWF.TypeNonvolatile ty := by
  unfold checkedType VerifierWF.TypeNonvolatile at *
  split at h <;> simp_all

private def checkedExternal (path : String) : ExternalFunction →
    List VerifierWF.Diagnostic
  | .EF_inline_asm _ _ _ =>
      [{ code := .inlineAssembly, path,
         message := "inline assembly is outside VerifierWF" }]
  | .EF_vload _ | .EF_vstore _ =>
      [{ code := .volatileBuiltin, path,
         message := "volatile load/store builtins are outside VerifierWF" }]
  | _ => []

private theorem checkedExternal_nonvolatile {path : String}
    {ef : ExternalFunction} (h : checkedExternal path ef = []) :
    NonvolatileExternal ef := by
  cases ef <;> simp_all [checkedExternal, NonvolatileExternal]

mutual

/-- Successful expression checking exposes non-volatility of all contained
types and external operations. -/
theorem checkExpr_nonvolatile (path : String) (e : Expr)
    (h : VerifierWF.checkExpr path e = []) : NonvolatileExpr e := by
  induction e using Expr.rec
    (motive_2 := fun es => ∀ path,
      VerifierWF.checkExprlist path es = [] → NonvolatileExprList es)
    generalizing path with
  | Eval v ty =>
      simp only [VerifierWF.checkExpr] at h
      change checkedType _ ty = [] at h
      exact checkedType_nonvolatile h
  | Evar id ty =>
      simp only [VerifierWF.checkExpr] at h
      change checkedType _ ty = [] at h
      exact checkedType_nonvolatile h
  | Efield base field ty ih | Evalof base ty ih | Ederef base ty ih
  | Eaddrof base ty ih | Eunop op base ty ih | Ecast base ty ih =>
      simp only [VerifierWF.checkExpr, List.append_eq_nil_iff] at h
      have ht := h.2
      change checkedType _ ty = [] at ht
      exact ⟨ih _ h.1, checkedType_nonvolatile ht⟩
  | Epostincr op base ty ih =>
      simp only [VerifierWF.checkExpr, List.append_eq_nil_iff] at h
      have ht := h.2
      change checkedType _ ty = [] at ht
      exact ⟨ih _ h.1, checkedType_nonvolatile ht⟩
  | Eseqand left right ty leftIH rightIH
  | Eseqor left right ty leftIH rightIH
  | Ecomma left right ty leftIH rightIH =>
      simp only [VerifierWF.checkExpr, List.append_eq_nil_iff] at h
      have ht := h.2
      change checkedType _ ty = [] at ht
      exact ⟨leftIH _ h.1.1, rightIH _ h.1.2,
        checkedType_nonvolatile ht⟩
  | Ebinop op left right ty leftIH rightIH
  | Eassign left right ty leftIH rightIH =>
      simp only [VerifierWF.checkExpr, List.append_eq_nil_iff] at h
      have ht := h.2
      change checkedType _ ty = [] at ht
      exact ⟨leftIH _ h.1.1, rightIH _ h.1.2,
        checkedType_nonvolatile ht⟩
  | Econdition condition yes no ty conditionIH yesIH noIH =>
      simp only [VerifierWF.checkExpr, List.append_eq_nil_iff] at h
      have ht := h.2
      change checkedType _ ty = [] at ht
      exact ⟨conditionIH _ h.1.1.1, yesIH _ h.1.1.2,
        noIH _ h.1.2, checkedType_nonvolatile ht⟩
  | Esizeof operandTy ty | Ealignof operandTy ty =>
      simp only [VerifierWF.checkExpr, List.append_eq_nil_iff] at h
      have hopen := h.1
      have ht := h.2
      change checkedType _ operandTy = [] at hopen
      change checkedType _ ty = [] at ht
      exact ⟨checkedType_nonvolatile hopen, checkedType_nonvolatile ht⟩
  | Eassignop op lhs rhs resultTy ty lhsIH rhsIH =>
      simp only [VerifierWF.checkExpr, List.append_eq_nil_iff] at h
      have hresult := h.1.2
      have ht := h.2
      change checkedType _ resultTy = [] at hresult
      change checkedType _ ty = [] at ht
      exact ⟨lhsIH _ h.1.1.1, rhsIH _ h.1.1.2,
        checkedType_nonvolatile hresult, checkedType_nonvolatile ht⟩
  | Ecall callee args ty calleeIH argsIH =>
      simp only [VerifierWF.checkExpr, List.append_eq_nil_iff] at h
      have ht := h.2
      change checkedType _ ty = [] at ht
      exact ⟨calleeIH _ h.1.1, argsIH _ h.1.2,
        checkedType_nonvolatile ht⟩
  | Ebuiltin ef tys args ty argsIH =>
      simp only [VerifierWF.checkExpr, List.append_eq_nil_iff,
        List.flatMap_eq_nil_iff] at h
      have hext := h.1.1.1
      have htypes := h.1.1.2
      have hargs := h.1.2
      have ht := h.2
      change checkedExternal _ ef = [] at hext
      change checkedType _ ty = [] at ht
      refine ⟨checkedExternal_nonvolatile hext, ?_, argsIH _ hargs,
        checkedType_nonvolatile ht⟩
      intro argTy hmem
      have harg := htypes argTy hmem
      change checkedType _ argTy = [] at harg
      exact checkedType_nonvolatile harg
  | Eloc block ofs bitfield ty =>
      simp only [VerifierWF.checkExpr] at h
      change checkedType _ ty = [] at h
      exact checkedType_nonvolatile h
  | Eparen expression castTy ty ih =>
      simp only [VerifierWF.checkExpr, List.append_eq_nil_iff] at h
      have hcast := h.1.2
      have ht := h.2
      change checkedType _ castTy = [] at hcast
      change checkedType _ ty = [] at ht
      exact ⟨ih _ h.1.1, checkedType_nonvolatile hcast, checkedType_nonvolatile ht⟩
  | Enil path h => trivial
  | Econs expression rest expressionIH restIH path h =>
      simp only [VerifierWF.checkExprlist, List.append_eq_nil_iff] at h
      exact ⟨expressionIH _ h.1, restIH _ h.2⟩

/-- List counterpart of `checkExpr_nonvolatile`. -/
theorem checkExprlist_nonvolatile (path : String) (es : Exprlist)
    (h : VerifierWF.checkExprlist path es = []) : NonvolatileExprList es := by
  cases es with
  | Enil => trivial
  | Econs expression rest =>
      simp only [VerifierWF.checkExprlist, List.append_eq_nil_iff] at h
      exact ⟨checkExpr_nonvolatile _ _ h.1,
        checkExprlist_nonvolatile _ _ h.2⟩
termination_by es

end


mutual

/-- Successful statement checking exposes non-volatility structurally. -/
theorem checkStatement_nonvolatile (path : String) (statement : Statement)
    (h : VerifierWF.checkStatement path statement = []) :
    NonvolatileStatement statement := by
  induction statement using Statement.rec
    (motive_2 := fun cases => ∀ path,
      VerifierWF.checkLabeled path cases = [] →
        NonvolatileLabeledStatements cases)
    generalizing path with
  | Sskip | Sbreak | Scontinue | Sgoto => trivial
  | Sdo expression =>
      exact checkExpr_nonvolatile _ _ h
  | Ssequence first second firstIH secondIH =>
      simp only [VerifierWF.checkStatement, List.append_eq_nil_iff] at h
      exact ⟨firstIH _ h.1, secondIH _ h.2⟩
  | Sifthenelse condition yes no yesIH noIH =>
      simp only [VerifierWF.checkStatement, List.append_eq_nil_iff] at h
      exact ⟨checkExpr_nonvolatile _ _ h.1.1, yesIH _ h.1.2, noIH _ h.2⟩
  | Swhile condition body bodyIH
  | Sdowhile condition body bodyIH =>
      simp only [VerifierWF.checkStatement, List.append_eq_nil_iff] at h
      exact ⟨checkExpr_nonvolatile _ _ h.1, bodyIH _ h.2⟩
  | Sfor init condition increment body initIH incrementIH bodyIH =>
      simp only [VerifierWF.checkStatement, List.append_eq_nil_iff] at h
      exact ⟨initIH _ h.1.1.1, checkExpr_nonvolatile _ _ h.1.1.2,
        incrementIH _ h.1.2, bodyIH _ h.2⟩
  | Sreturn result =>
      cases result with
      | none => trivial
      | some expression => exact checkExpr_nonvolatile _ _ h
  | Sswitch selector cases casesIH =>
      simp only [VerifierWF.checkStatement, List.append_eq_nil_iff] at h
      exact ⟨checkExpr_nonvolatile _ _ h.1, casesIH _ h.2⟩
  | Slabel label body bodyIH => exact bodyIH _ h
  | LSnil path h => trivial
  | LScons label statement rest statementIH restIH path h =>
      simp only [VerifierWF.checkLabeled, List.append_eq_nil_iff] at h
      exact ⟨statementIH _ h.1, restIH _ h.2⟩

/-- Labeled-statement counterpart of `checkStatement_nonvolatile`. -/
theorem checkLabeled_nonvolatile (path : String) (cases : LabeledStatements)
    (h : VerifierWF.checkLabeled path cases = []) :
    NonvolatileLabeledStatements cases := by
  cases cases with
  | LSnil => trivial
  | LScons label statement rest =>
      simp only [VerifierWF.checkLabeled, List.append_eq_nil_iff] at h
      exact ⟨checkStatement_nonvolatile _ _ h.1,
        checkLabeled_nonvolatile _ _ h.2⟩
termination_by cases

end


/-- `VerifierWF.Wf` checks every internal function body, so it supplies the
program-level structural non-volatility invariant. -/
theorem wf_nonvolatile
    {firstUnused : Ident} {program : CsyntaxProgram}
    (hwf : VerifierWF.Wf firstUnused program) :
    ProgramNonvolatile program := by
  intro id function hmember
  exact checkStatement_nonvolatile _ _ (hwf.bodyChecked hmember)

end VerifierWFProofs
end SafeCompCert
