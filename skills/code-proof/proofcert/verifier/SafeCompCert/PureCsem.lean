/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.CsemRel
import SafeCompCert.VerifierWFCore

/-!
# Pure Csem head reductions

Elementary facts about Csem reductions whose redex is syntactically
effect-free.  `EffectFree` deliberately permits memory reads, so silence of an
`Rred` additionally requires the accessed type to be nonvolatile.
-/

namespace SafeCompCert
namespace PureCsem

open CompCert

/-- Forming an lvalue never changes memory. -/
theorem lred_memory_unchanged {ge : CGenv} {env : CEnv}
    {a a' : Expr} {m m' : Mem} (h : Lred ge env a m a' m') : m' = m := by
  cases h <;> rfl

/-- Every lvalue head redex is syntactically effect-free. -/
theorem lred_effectFree {ge : CGenv} {env : CEnv}
    {a a' : Expr} {m m' : Mem} (h : Lred ge env a m a' m') :
    VerifierWF.EffectFree a := by
  cases h <;> simp [VerifierWF.EffectFree, VerifierWF.effectFreeExpr]

/-- Lvalue head reduction preserves syntactic effect-freedom. -/
theorem lred_effectFree_preserved {ge : CGenv} {env : CEnv}
    {a a' : Expr} {m m' : Mem}
    (_hpure : VerifierWF.EffectFree a) (h : Lred ge env a m a' m') :
    VerifierWF.EffectFree a' := by
  cases h <;> simp [VerifierWF.EffectFree, VerifierWF.effectFreeExpr]

/-- Lvalue head reduction preserves the expression type. -/
theorem lred_typeof {ge : CGenv} {env : CEnv}
    {a a' : Expr} {m m' : Mem} (h : Lred ge env a m a' m') :
    a'.typeof = a.typeof := by
  cases h <;> rfl

/-- A dereference through a nonvolatile type emits no event. -/
theorem derefLoc_nonvolatile_silent {ge : CGenv} {ty : CType}
    {m : Mem} {b : Block} {ofs : Ptrofs} {bf : Bitfield} {t : Trace} {v : Val}
    (hnv : typeIsVolatile ty = false)
    (h : DerefLoc ge ty m b ofs bf t v) : t = E0 := by
  cases h <;> simp_all

/-- An effect-free rvalue head reduction cannot modify memory. -/
theorem effectFree_rred_memory_unchanged {S : ExtSpec} {ge : CGenv}
    {a a' : Expr} {m m' : Mem} {t : Trace}
    (hpure : VerifierWF.EffectFree a)
    (h : Rred S ge a m t a' m') : m' = m := by
  cases h <;> simp_all [VerifierWF.EffectFree, VerifierWF.effectFreeExpr]

/-- An effect-free rvalue head reduction through nonvolatile types is silent
and cannot modify memory. -/
theorem effectFree_rred_silent_memory {S : ExtSpec} {ge : CGenv}
    {a a' : Expr} {m m' : Mem} {t : Trace}
    (hpure : VerifierWF.EffectFree a)
    (hnv : typeIsVolatile a.typeof = false)
    (h : Rred S ge a m t a' m') : t = E0 ∧ m' = m := by
  cases h <;> simp_all [VerifierWF.EffectFree, VerifierWF.effectFreeExpr]
  case red_rvalof hderef =>
    exact derefLoc_nonvolatile_silent hnv hderef

private theorem effectFree_if {condition : Bool} {thenExpr elseExpr : Expr}
    (hthen : VerifierWF.EffectFree thenExpr)
    (helse : VerifierWF.EffectFree elseExpr) :
    VerifierWF.EffectFree (if condition then thenExpr else elseExpr) := by
  cases condition <;> assumption

/-- Rvalue head reduction preserves syntactic effect-freedom. -/
theorem effectFree_rred_preserved {S : ExtSpec} {ge : CGenv}
    {a a' : Expr} {m m' : Mem} {t : Trace}
    (hpure : VerifierWF.EffectFree a)
    (h : Rred S ge a m t a' m') : VerifierWF.EffectFree a' := by
  cases h <;> simp_all [VerifierWF.EffectFree, VerifierWF.effectFreeExpr]
  case red_condition => exact effectFree_if hpure.1 hpure.2

/-- Rvalue head reduction preserves the expression type. -/
theorem rred_typeof {S : ExtSpec} {ge : CGenv}
    {a a' : Expr} {m m' : Mem} {t : Trace}
    (h : Rred S ge a m t a' m') : a'.typeof = a.typeof := by
  cases h <;> simp only [Expr.typeof] <;> assumption

/-- A function-call head redex is never syntactically effect-free. -/
theorem effectFree_not_callred {ge : CGenv} {a : Expr} {m : Mem}
    {fd : CFundefC} {args : List Val} {ty : CType}
    (hpure : VerifierWF.EffectFree a)
    (h : Callred ge a m fd args ty) : False := by
  cases h
  simp [VerifierWF.EffectFree, VerifierWF.effectFreeExpr] at hpure

/-- The result type recorded by `Callred` is the type of its source redex. -/
theorem callred_typeof {ge : CGenv} {a : Expr} {m : Mem}
    {fd : CFundefC} {args : List Val} {ty : CType}
    (h : Callred ge a m fd args ty) : a.typeof = ty := by
  cases h
  rfl

/-- If an expression obtained by plugging a redex into a Csem context is
effect-free, the redex itself is effect-free. -/
theorem effectFree_of_context {frm to : Kind} {C : Expr → Expr}
    (hC : Context frm to C) : ∀ a,
    VerifierWF.EffectFree (C a) → VerifierWF.EffectFree a := by
  induction hC using Context.rec
    (motive_2 := fun (C : Expr → Exprlist) (_ : Contextlist frm C) =>
      ∀ a, VerifierWF.EffectFreeList (C a) → VerifierWF.EffectFree a) <;>
    simp_all [VerifierWF.EffectFree, VerifierWF.EffectFreeList,
      VerifierWF.effectFreeExpr, VerifierWF.effectFreeExprlist]

/-- List-context counterpart of `effectFree_of_context`. -/
theorem effectFree_of_contextlist {frm : Kind} {C : Expr → Exprlist}
    (hC : Contextlist frm C) : ∀ a,
    VerifierWF.EffectFreeList (C a) → VerifierWF.EffectFree a := by
  induction hC using Contextlist.rec
    (motive_1 := fun (_ : Kind) (C : Expr → Expr) (_ : Context frm _ C) =>
      ∀ a, VerifierWF.EffectFree (C a) → VerifierWF.EffectFree a) <;>
    simp_all [VerifierWF.EffectFree, VerifierWF.EffectFreeList,
      VerifierWF.effectFreeExpr, VerifierWF.effectFreeExprlist]

end PureCsem
end SafeCompCert
