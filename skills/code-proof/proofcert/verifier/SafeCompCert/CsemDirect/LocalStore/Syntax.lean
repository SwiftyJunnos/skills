/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.VerifierWF
import CompCert.Cfrontend.Cstrategy
import Std.Data.DTreeMap.Internal.Operations
import Std.Tactic.BVDecide.Normalize.Bool
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Local store, syntax side: promotable locals and the expression invariant

* `promotableType ty`: accessed by value (integer, long, float, pointer: not an array, struct,
  union or function) and not volatile.
* `isPromotable f x`: `x` is declared (parameter or local variable) in `f`, every
  declaration of `x` has a promotable type, and `x` never occurs as `&x` in the body.
  Decidable (`Bool`).
* `noRuntimeNode`: no `Eloc` and no pointer literal `Eval (Vptr _ _) _` (they never come out
  of the C parser; a pointer literal could name a block of a local variable).
  `BodyOk f`: every node of the body passes it (`VerifierWF.stmtAll`). `checkProgram p`: every
  internal function of `p` has `BodyOk`.
* `ExprOk P B n a`: the run-time expression invariant: the values of `a` are `ValOk B n`, its
  `Eloc` blocks too, and `a` contains no `&x` for `x` with `P x` (`AddrOk`).
  `exprOk_of_check`: a source expression satisfying the node check satisfies `ExprOk` for every
  `B`, `n`. `exprOk_ctx_inner`, `exprOk_ctx_replace`: behaviour under the reduction contexts
  of Csem (hence of Cstrategy's `Leftcontext`).

Compared with `VerifierWF.checkProgram` (reused here: `stmtAll`, `exprAll`): VerifierWF already
rejects volatile types in bodies; it does not reject `Eloc` or pointer literals and does not
compute address-taken sets. `BodyOk` is the only new program-wide condition.
-/

namespace SafeCompCert
namespace CsemDirect
namespace LocalStore

open CompCert
open VerifierWF (exprAll exprlistAll stmtAll labeledAll)

/-! ## Promotable locals -/

/-- Scalar type accessed by value and not volatile. -/
def promotableType (ty : CType) : Bool :=
  match accessMode ty with
  | .By_value _ => !typeIsVolatile ty
  | _ => false

theorem promotableType_byValue {ty : CType} (h : promotableType ty = true) :
    ∃ chunk, accessMode ty = .By_value chunk ∧ typeIsVolatile ty = false := by
  unfold promotableType at h
  split at h
  · rename_i chunk hm; exact ⟨chunk, hm, by simpa using h⟩
  · cases h

/-- The node is `&x`. -/
def addrOfNode (x : Ident) : Expr → Bool
  | .Eaddrof (.Evar y _) _ => y == x
  | _ => false

/-- `&x` occurs in the statement. -/
def addrTaken (x : Ident) (s : Statement) : Bool := !stmtAll (fun a => !addrOfNode x a) s

/-- The declarations of the function: parameters, then local variables. -/
def decls (f : Function) : List (Ident × CType) := f.fnParams ++ f.fnVars

/-- `x` is a promotable local of `f`: declared, of promotable type, address never taken. -/
def isPromotable (f : Function) (x : Ident) : Bool :=
  (decls f).any (fun d => d.1 == x) &&
  (decls f).all (fun d => d.1 != x || promotableType d.2) &&
  !addrTaken x f.fnBody

theorem isPromotable_type {f : Function} {x : Ident} (h : isPromotable f x = true)
    {ty : CType} (hd : (x, ty) ∈ decls f) : promotableType ty = true := by
  simp only [isPromotable, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.2 _ hd
  simpa using this

/-- The list of promotable locals (for display and for the generator). -/
def promotableLocals (f : Function) : List Ident :=
  ((decls f).map Prod.fst).eraseDups.filter (isPromotable f)

/-! ## Run-time forms -/

/-- No `Eloc`, no pointer literal. -/
def noRuntimeNode : Expr → Bool
  | .Eloc _ _ _ _ => false
  | .Eval (.Vptr _ _) _ => false
  | _ => true

/-- The body of `f` contains no run-time form. -/
def BodyOk (f : Function) : Prop := stmtAll noRuntimeNode f.fnBody = true

instance (f : Function) : Decidable (BodyOk f) := inferInstanceAs (Decidable (_ = true))

/-- `BodyOk` for internal functions, nothing for external ones. -/
def FunOK : CFundefC → Prop
  | .Internal f => BodyOk f
  | .External _ _ _ _ => True

/-- The program check: every internal function has `BodyOk`. -/
def checkProgram (p : CsyntaxProgram) : Bool :=
  p.progDefs.all fun d =>
    match d.2 with
    | .Gfun (.Internal f) => stmtAll noRuntimeNode f.fnBody
    | _ => true

/-! ## Syntactic invariant of statement fragments -/

/-- The node check of source fragments: no run-time form, and not `&x` for a promotable `x`. -/
def synNode (P : Ident → Bool) (a : Expr) : Bool :=
  noRuntimeNode a && match a with
    | .Eaddrof (.Evar x _) _ => !P x
    | _ => true

/-- A source expression: every node passes `synNode`. -/
def ExprSyn (P : Ident → Bool) (a : Expr) : Prop := exprAll (synNode P) a = true

/-- A source statement: every node of its expressions passes `synNode`. -/
def StmtSyn (P : Ident → Bool) (s : Statement) : Prop := stmtAll (synNode P) s = true

/-- `switch` cases: every node of their expressions passes `synNode`. -/
def LabeledSyn (P : Ident → Bool) (ls : LabeledStatements) : Prop :=
  labeledAll (synNode P) ls = true

theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> simp_all

section Bridge

variable {P : Ident → Bool}

private abbrev NA (x : Ident) : Expr → Bool := fun e => !addrOfNode x e

theorem synNode_of {a : Expr} (h1 : noRuntimeNode a = true)
    (h2 : ∀ x, P x = true → NA x a = true) : synNode P a = true := by
  unfold synNode
  rw [h1, Bool.true_and]
  split
  · rename_i x _ _
    cases hp : P x
    · rfl
    · have := h2 x hp
      simp [NA, addrOfNode] at this
  · rfl

mutual
theorem exprAll_syn :
    ∀ (a : Expr), exprAll noRuntimeNode a = true →
      (∀ x, P x = true → exprAll (NA x) a = true) → exprAll (synNode P) a = true
  | a, h1, h2 => by
      have hn : synNode P a = true := by
        apply synNode_of
        · unfold exprAll at h1; exact band_left h1
        · intro x hx; have := h2 x hx; unfold exprAll at this
          exact band_left this
      cases a <;> simp only [exprAll, Bool.and_eq_true] at h1 h2 hn ⊢ <;>
        simp only [hn, true_and] <;>
        first
        | trivial
        | exact exprAll_syn _ h1.2 fun x hx => (h2 x hx).2
        | exact ⟨exprAll_syn _ h1.2.1 fun x hx => (h2 x hx).2.1,
            exprAll_syn _ h1.2.2 fun x hx => (h2 x hx).2.2⟩
        | exact ⟨⟨exprAll_syn _ h1.2.1.1 fun x hx => (h2 x hx).2.1.1,
            exprAll_syn _ h1.2.1.2 fun x hx => (h2 x hx).2.1.2⟩,
            exprAll_syn _ h1.2.2 fun x hx => (h2 x hx).2.2⟩
        | exact ⟨exprAll_syn _ h1.2.1 fun x hx => (h2 x hx).2.1,
            exprlistAll_syn _ h1.2.2 fun x hx => (h2 x hx).2.2⟩
        | exact exprlistAll_syn _ h1.2 fun x hx => (h2 x hx).2
theorem exprlistAll_syn :
    ∀ (al : Exprlist), exprlistAll noRuntimeNode al = true →
      (∀ x, P x = true → exprlistAll (NA x) al = true) → exprlistAll (synNode P) al = true
  | .Enil, _, _ => rfl
  | .Econs a al, h1, h2 => by
      simp only [exprlistAll, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨exprAll_syn a h1.1 fun x hx => (h2 x hx).1,
        exprlistAll_syn al h1.2 fun x hx => (h2 x hx).2⟩
end

mutual
theorem stmtAll_syn :
    ∀ (s : Statement), stmtAll noRuntimeNode s = true →
      (∀ x, P x = true → stmtAll (NA x) s = true) → stmtAll (synNode P) s = true
  | .Sskip, _, _ | .Sbreak, _, _ | .Scontinue, _, _ | .Sgoto _, _, _
  | .Sreturn none, _, _ => rfl
  | .Sdo a, h1, h2 => by
      simp only [stmtAll] at h1 h2 ⊢; exact exprAll_syn a h1 h2
  | .Sreturn (some a), h1, h2 => by
      simp only [stmtAll] at h1 h2 ⊢; exact exprAll_syn a h1 h2
  | .Ssequence s₁ s₂, h1, h2 => by
      simp only [stmtAll, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨stmtAll_syn s₁ h1.1 fun x hx => (h2 x hx).1,
        stmtAll_syn s₂ h1.2 fun x hx => (h2 x hx).2⟩
  | .Sifthenelse a s₁ s₂, h1, h2 => by
      simp only [stmtAll, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨exprAll_syn a h1.1.1 fun x hx => (h2 x hx).1.1,
        stmtAll_syn s₁ h1.1.2 fun x hx => (h2 x hx).1.2⟩,
        stmtAll_syn s₂ h1.2 fun x hx => (h2 x hx).2⟩
  | .Swhile a s, h1, h2 => by
      simp only [stmtAll, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨exprAll_syn a h1.1 fun x hx => (h2 x hx).1,
        stmtAll_syn s h1.2 fun x hx => (h2 x hx).2⟩
  | .Sdowhile a s, h1, h2 => by
      simp only [stmtAll, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨exprAll_syn a h1.1 fun x hx => (h2 x hx).1,
        stmtAll_syn s h1.2 fun x hx => (h2 x hx).2⟩
  | .Sfor s₁ a s₂ s₃, h1, h2 => by
      simp only [stmtAll, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨⟨stmtAll_syn s₁ h1.1.1.1 fun x hx => (h2 x hx).1.1.1,
        exprAll_syn a h1.1.1.2 fun x hx => (h2 x hx).1.1.2⟩,
        stmtAll_syn s₂ h1.1.2 fun x hx => (h2 x hx).1.2⟩,
        stmtAll_syn s₃ h1.2 fun x hx => (h2 x hx).2⟩
  | .Sswitch a ls, h1, h2 => by
      simp only [stmtAll, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨exprAll_syn a h1.1 fun x hx => (h2 x hx).1,
        labeledAll_syn ls h1.2 fun x hx => (h2 x hx).2⟩
  | .Slabel _ s, h1, h2 => by
      simp only [stmtAll] at h1 h2 ⊢; exact stmtAll_syn s h1 h2
theorem labeledAll_syn :
    ∀ (ls : LabeledStatements), labeledAll noRuntimeNode ls = true →
      (∀ x, P x = true → labeledAll (NA x) ls = true) → labeledAll (synNode P) ls = true
  | .LSnil, _, _ => rfl
  | .LScons _ s ls, h1, h2 => by
      simp only [labeledAll, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨stmtAll_syn s h1.1 fun x hx => (h2 x hx).1,
        labeledAll_syn ls h1.2 fun x hx => (h2 x hx).2⟩
end

end Bridge

/-- The body of a function with `BodyOk` is a source fragment for its promotable locals. -/
theorem stmtSyn_body {f : Function} (h : BodyOk f) : StmtSyn (isPromotable f) f.fnBody := by
  apply stmtAll_syn _ h
  intro x hx
  simp only [isPromotable, addrTaken, Bool.and_eq_true, Bool.not_eq_true'] at hx
  simpa using hx.2

/-! ## Fragments of statements -/

section Frag

variable {P : Ident → Bool}

theorem noRuntime_of_syn {a : Expr} (h : synNode P a = true) : noRuntimeNode a = true := by
  unfold synNode at h; exact band_left h

end Frag

end LocalStore
end CsemDirect
end SafeCompCert
