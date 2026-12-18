/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.VerifierWFProofs
import SafeCompCert.PureCsem

/-!
# Non-volatility through Csem reductions and contexts

Structural facts connecting the source checker invariant to the head-redex
lemmas in `PureCsem`.
-/

namespace SafeCompCert
namespace NonvolatileCsem

open CompCert
open VerifierWFProofs

/-- The recursive type check is stronger than the access-level volatile test
used by `DerefLoc`. -/
theorem typeIsVolatile_false_of_typeNonvolatile {ty : CType}
    (h : VerifierWF.TypeNonvolatile ty) : typeIsVolatile ty = false := by
  cases ty with
  | Tvoid => rfl
  | Tint size signed attr =>
      cases size <;> cases signed <;>
        simpa [VerifierWF.TypeNonvolatile, VerifierWF.typeContainsVolatile,
          typeIsVolatile, accessMode, CType.attrOf] using h
  | Tlong signed attr =>
      simpa [VerifierWF.TypeNonvolatile, VerifierWF.typeContainsVolatile,
        typeIsVolatile, accessMode, CType.attrOf] using h
  | Tfloat size attr =>
      cases size <;>
        simpa [VerifierWF.TypeNonvolatile, VerifierWF.typeContainsVolatile,
          typeIsVolatile, accessMode, CType.attrOf] using h
  | Tpointer element attr =>
      unfold VerifierWF.TypeNonvolatile at h
      change (attr.attrVolatile ||
        VerifierWF.typeContainsVolatile element) = false at h
      simpa [typeIsVolatile, accessMode, CType.attrOf] using
        (Bool.or_eq_false_iff.mp h).1
  | Tarray | Tfunction | Tstruct | Tunion =>
      simp [typeIsVolatile, accessMode]

private theorem typeBool_nonvolatile :
    VerifierWF.TypeNonvolatile typeBool := by
  rfl

private theorem typeInt32s_nonvolatile :
    VerifierWF.TypeNonvolatile typeInt32s := by
  rfl

private theorem incrdecrType_nonvolatile {ty : CType}
    (h : VerifierWF.TypeNonvolatile ty) :
    VerifierWF.TypeNonvolatile (incrdecrType ty) := by
  cases ty with
  | Tvoid => rfl
  | Tint size signed attr =>
      cases size <;>
        simp [VerifierWF.TypeNonvolatile, VerifierWF.typeContainsVolatile,
          incrdecrType, typeconv, CType.removeAttributes,
          CType.changeAttributes, noattr]
  | Tlong | Tfloat =>
      simp [VerifierWF.TypeNonvolatile, VerifierWF.typeContainsVolatile,
        incrdecrType, typeconv, CType.removeAttributes,
        CType.changeAttributes, noattr]
  | Tpointer element attr | Tarray element size attr =>
      unfold VerifierWF.TypeNonvolatile at h ⊢
      change (attr.attrVolatile ||
        VerifierWF.typeContainsVolatile element) = false at h
      simpa [incrdecrType, typeconv, CType.removeAttributes,
        CType.changeAttributes, VerifierWF.typeContainsVolatile, noattr] using
        (Bool.or_eq_false_iff.mp h).2
  | Tfunction args result convention =>
      simpa [VerifierWF.TypeNonvolatile, VerifierWF.typeContainsVolatile,
        incrdecrType, typeconv, noattr] using h
  | Tstruct | Tunion =>
      simp [VerifierWF.TypeNonvolatile, VerifierWF.typeContainsVolatile,
        incrdecrType, typeconv, CType.removeAttributes,
        CType.changeAttributes, noattr]

/-- The result type of a structurally nonvolatile expression is nonvolatile. -/
theorem typeof_nonvolatile {expression : Expr}
    (h : NonvolatileExpr expression) :
    VerifierWF.TypeNonvolatile expression.typeof := by
  cases expression <;> simp_all [NonvolatileExpr, Expr.typeof]

/-- In particular, reading the result type of a structurally nonvolatile
expression cannot be a volatile access. -/
theorem typeof_typeIsVolatile_false {expression : Expr}
    (h : NonvolatileExpr expression) :
    typeIsVolatile expression.typeof = false :=
  typeIsVolatile_false_of_typeNonvolatile (typeof_nonvolatile h)

mutual

/-- A nonvolatile expression obtained by filling a Csem context has a
nonvolatile expression at the hole. -/
theorem nonvolatile_of_context {sourceKind targetKind : Kind} {context : Expr → Expr}
    (hcontext : Context sourceKind targetKind context) : ∀ expression,
    NonvolatileExpr (context expression) → NonvolatileExpr expression := by
  induction hcontext using Context.rec
    (motive_2 := fun (context : Expr → Exprlist) (_ : Contextlist sourceKind context) =>
      ∀ expression,
        NonvolatileExprList (context expression) → NonvolatileExpr expression) <;>
    simp_all [NonvolatileExpr, NonvolatileExprList] <;> grind

/-- List-context counterpart of `nonvolatile_of_context`. -/
theorem nonvolatile_of_contextlist {sourceKind : Kind} {context : Expr → Exprlist}
    (hcontext : Contextlist sourceKind context) : ∀ expression,
    NonvolatileExprList (context expression) → NonvolatileExpr expression := by
  induction hcontext using Contextlist.rec
    (motive_1 := fun (_ : Kind) (context : Expr → Expr)
      (_ : Context sourceKind _ context) => ∀ expression,
        NonvolatileExpr (context expression) → NonvolatileExpr expression) <;>
    simp_all [NonvolatileExpr, NonvolatileExprList] <;> grind

end

/-- Direct access-level formulation for a redex selected by an expression
context. -/
theorem context_hole_typeIsVolatile_false
    {sourceKind targetKind : Kind} {context : Expr → Expr} {expression : Expr}
    (hcontext : Context sourceKind targetKind context)
    (h : NonvolatileExpr (context expression)) :
    typeIsVolatile expression.typeof = false :=
  typeof_typeIsVolatile_false (nonvolatile_of_context hcontext expression h)

/-- Direct access-level formulation for a redex selected inside an expression
list. -/
theorem contextlist_hole_typeIsVolatile_false
    {sourceKind : Kind} {context : Expr → Exprlist} {expression : Expr}
    (hcontext : Contextlist sourceKind context)
    (h : NonvolatileExprList (context expression)) :
    typeIsVolatile expression.typeof = false :=
  typeof_typeIsVolatile_false (nonvolatile_of_contextlist hcontext expression h)


mutual

/-- Replacing the hole of a nonvolatile Csem context by another nonvolatile
expression preserves non-volatility of the filled expression. -/
theorem nonvolatile_context_replace {sourceKind targetKind : Kind}
    {context : Expr → Expr}
    (hcontext : Context sourceKind targetKind context) : ∀ {before after : Expr},
    NonvolatileExpr (context before) → NonvolatileExpr after →
      NonvolatileExpr (context after) := by
  induction hcontext using Context.rec
    (motive_2 := fun (context : Expr → Exprlist) (_ : Contextlist sourceKind context) =>
      ∀ {before after : Expr},
        NonvolatileExprList (context before) → NonvolatileExpr after →
          NonvolatileExprList (context after)) <;>
    simp_all [NonvolatileExpr, NonvolatileExprList] <;> grind

/-- List-context counterpart of `nonvolatile_context_replace`. -/
theorem nonvolatile_contextlist_replace {sourceKind : Kind}
    {context : Expr → Exprlist} (hcontext : Contextlist sourceKind context) :
    ∀ {before after : Expr},
      NonvolatileExprList (context before) → NonvolatileExpr after →
        NonvolatileExprList (context after) := by
  induction hcontext using Contextlist.rec
    (motive_1 := fun (_ : Kind) (context : Expr → Expr)
      (_ : Context sourceKind _ context) => ∀ {before after : Expr},
        NonvolatileExpr (context before) → NonvolatileExpr after →
          NonvolatileExpr (context after)) <;>
    simp_all [NonvolatileExpr, NonvolatileExprList] <;> grind

end


/-- Lvalue head reduction preserves structural non-volatility. -/
theorem lred_preserves_nonvolatile
    {ge : CGenv} {environment : CEnv} {source target : Expr}
    {memory memory' : Mem}
    (hsource : NonvolatileExpr source)
    (hred : Lred ge environment source memory target memory') :
    NonvolatileExpr target := by
  cases hred <;> simp_all [NonvolatileExpr]

/-- Rvalue head reduction preserves structural non-volatility. -/
theorem rred_preserves_nonvolatile
    {S : ExtSpec} {ge : CGenv} {source target : Expr}
    {memory memory' : Mem} {trace : Trace}
    (hsource : NonvolatileExpr source)
    (hred : Rred S ge source memory trace target memory') :
    NonvolatileExpr target := by
  cases hred <;> simp_all [NonvolatileExpr]
  case red_seqand_true => exact typeBool_nonvolatile
  case red_seqor_false => exact typeBool_nonvolatile
  case red_condition =>
    split
    · exact hsource.2.1
    · exact hsource.2.2.1
  case red_postincr =>
    exact ⟨typeInt32s_nonvolatile, incrdecrType_nonvolatile hsource⟩

/-- An lvalue reduction under an arbitrary Csem expression context preserves
the structural non-volatility of the whole expression. -/
theorem lred_context_preserves_nonvolatile
    {ge : CGenv} {environment : CEnv} {source target : Expr}
    {memory memory' : Mem} {sourceKind targetKind : Kind} {context : Expr → Expr}
    (hcontext : Context sourceKind targetKind context)
    (hsource : NonvolatileExpr (context source))
    (hred : Lred ge environment source memory target memory') :
    NonvolatileExpr (context target) :=
  nonvolatile_context_replace hcontext hsource
    (lred_preserves_nonvolatile (nonvolatile_of_context hcontext source hsource) hred)

/-- An rvalue reduction under an arbitrary Csem expression context preserves
the structural non-volatility of the whole expression. -/
theorem rred_context_preserves_nonvolatile
    {S : ExtSpec} {ge : CGenv} {source target : Expr}
    {memory memory' : Mem} {trace : Trace} {sourceKind targetKind : Kind}
    {context : Expr → Expr}
    (hcontext : Context sourceKind targetKind context)
    (hsource : NonvolatileExpr (context source))
    (hred : Rred S ge source memory trace target memory') :
    NonvolatileExpr (context target) :=
  nonvolatile_context_replace hcontext hsource
    (rred_preserves_nonvolatile (nonvolatile_of_context hcontext source hsource) hred)

/-- List-context variant of `lred_context_preserves_nonvolatile`. -/
theorem lred_contextlist_preserves_nonvolatile
    {ge : CGenv} {environment : CEnv} {source target : Expr}
    {memory memory' : Mem} {sourceKind : Kind} {context : Expr → Exprlist}
    (hcontext : Contextlist sourceKind context)
    (hsource : NonvolatileExprList (context source))
    (hred : Lred ge environment source memory target memory') :
    NonvolatileExprList (context target) :=
  nonvolatile_contextlist_replace hcontext hsource
    (lred_preserves_nonvolatile
      (nonvolatile_of_contextlist hcontext source hsource) hred)

/-- List-context variant of `rred_context_preserves_nonvolatile`. -/
theorem rred_contextlist_preserves_nonvolatile
    {S : ExtSpec} {ge : CGenv} {source target : Expr}
    {memory memory' : Mem} {trace : Trace} {sourceKind : Kind}
    {context : Expr → Exprlist}
    (hcontext : Contextlist sourceKind context)
    (hsource : NonvolatileExprList (context source))
    (hred : Rred S ge source memory trace target memory') :
    NonvolatileExprList (context target) :=
  nonvolatile_contextlist_replace hcontext hsource
    (rred_preserves_nonvolatile
      (nonvolatile_of_contextlist hcontext source hsource) hred)

/-- The exact bridge needed by pure-step commutation: an effect-free redex
inside a structurally nonvolatile context emits no event and leaves memory
unchanged. -/
theorem effectFree_context_rred_silent_memory
    {S : ExtSpec} {ge : CGenv} {source target : Expr}
    {memory memory' : Mem} {trace : Trace} {sourceKind targetKind : Kind}
    {context : Expr → Expr}
    (hcontext : Context sourceKind targetKind context)
    (hnonvolatile : NonvolatileExpr (context source))
    (heffectFree : VerifierWF.EffectFree (context source))
    (hred : Rred S ge source memory trace target memory') :
    trace = E0 ∧ memory' = memory :=
  PureCsem.effectFree_rred_silent_memory
    (PureCsem.effectFree_of_context hcontext source heffectFree)
    (typeof_typeIsVolatile_false
    (nonvolatile_of_context hcontext source hnonvolatile))
    hred

/-- List-context variant of `effectFree_context_rred_silent_memory`. -/
theorem effectFree_contextlist_rred_silent_memory
    {S : ExtSpec} {ge : CGenv} {source target : Expr}
    {memory memory' : Mem} {trace : Trace} {sourceKind : Kind}
    {context : Expr → Exprlist}
    (hcontext : Contextlist sourceKind context)
    (hnonvolatile : NonvolatileExprList (context source))
    (heffectFree : VerifierWF.EffectFreeList (context source))
    (hred : Rred S ge source memory trace target memory') :
    trace = E0 ∧ memory' = memory :=
  PureCsem.effectFree_rred_silent_memory
    (PureCsem.effectFree_of_contextlist hcontext source heffectFree)
    (contextlist_hole_typeIsVolatile_false hcontext hnonvolatile)
    hred

end NonvolatileCsem
end SafeCompCert
