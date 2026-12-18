/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`cfrontend/Cstrategy.v` of CompCert 3.17.

Original notice of CompCert 3.17 `cfrontend/Cstrategy.v`, verbatim:

(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the GNU Lesser General Public License as        *)
(*  published by the Free Software Foundation, either version 2.1 of   *)
(*  the License, or  (at your option) any later version.               *)
(*  This file is also distributed under the terms of the               *)
(*  INRIA Non-Commercial License Agreement.                            *)
(*                                                                     *)
(* *********************************************************************)

MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file was translated from Coq into Lean 4
and modified (adapted to Lean 4, with definitions and proofs added or changed for the port) for
the CompCert port of the development repository of this package; changes made
from 2026-09-26 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Cfrontend.CstrategyProgress
import CompCert.Cfrontend.CstrategySafeProof
import CompCert.Cfrontend.CstrategyStuckProof

/-!
# Completion of the Cstrategy progress and simulation argument
-/

namespace CompCert
namespace CstrategyProgressFinal

open Cstrategy

mutual

theorem decomposeExpr {S : ExtSpec} {ge : CGenv} {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} (a : Expr) :
    ∀ (frm : Kind) (C : Expr → Expr), Context frm .RV C →
      Cstrategy.Safe S ge (.ExprState f (C a) k e m) →
      ExprDecomposition a frm := by
  intro frm C hC hsafe
  have hk := Cstrategy.safe_expr_kind hC hsafe
  cases a with
  | Eval v ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact .simple rfl
  | Evar x ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact .simple rfl
  | Efield l fld ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposeField (decomposeExpr l .RV (fun x => C (.Efield x fld ty))
        (Cstrategy.Context.compose hC (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))) hsafe)
  | Evalof l ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hd := decomposeExpr l .LV (fun x => C (.Evalof x ty))
        (Cstrategy.Context.compose hC (.ctx_rvalof .LV (fun x => x) ty (.ctx_top .LV))) hsafe
      cases hv : typeIsVolatile l.typeof with
      | false => exact decomposeRvalofNonvolatile hv hd
      | true =>
          cases hd with
          | simple hs => exact decomposeRvalofVolatile hs hv
          | effect D redex heq hside hleft =>
              exact .effect (fun x => .Evalof (D x) ty) redex (by simp [heq]) hside
                (.lctx_rvalof .RV D ty hleft)
  | Ederef r ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposeDeref (decomposeExpr r .RV (fun x => C (.Ederef x ty))
        (Cstrategy.Context.compose hC (.ctx_deref .RV (fun x => x) ty (.ctx_top .RV))) hsafe)
  | Eaddrof l ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposeAddrof (decomposeExpr l .LV (fun x => C (.Eaddrof x ty))
        (Cstrategy.Context.compose hC (.ctx_addrof .LV (fun x => x) ty (.ctx_top .LV))) hsafe)
  | Eunop op r ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposeUnop (decomposeExpr r .RV (fun x => C (.Eunop op x ty))
        (Cstrategy.Context.compose hC (.ctx_unop .RV (fun x => x) op ty (.ctx_top .RV))) hsafe)
  | Ebinop op r1 r2 ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposeBinop
        (decomposeExpr r1 .RV (fun x => C (.Ebinop op x r2 ty))
          (Cstrategy.Context.compose hC
            (.ctx_binop_left .RV (fun x => x) op r2 ty (.ctx_top .RV))) hsafe)
        (decomposeExpr r2 .RV (fun x => C (.Ebinop op r1 x ty))
          (Cstrategy.Context.compose hC
            (.ctx_binop_right .RV (fun x => x) op r1 ty (.ctx_top .RV))) hsafe)
  | Ecast r ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposeCast (decomposeExpr r .RV (fun x => C (.Ecast x ty))
        (Cstrategy.Context.compose hC (.ctx_cast .RV (fun x => x) ty (.ctx_top .RV))) hsafe)
  | Eseqand r1 r2 ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposeSeqand (decomposeExpr r1 .RV (fun x => C (.Eseqand x r2 ty))
        (Cstrategy.Context.compose hC (.ctx_seqand .RV (fun x => x) r2 ty (.ctx_top .RV))) hsafe)
  | Eseqor r1 r2 ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposeSeqor (decomposeExpr r1 .RV (fun x => C (.Eseqor x r2 ty))
        (Cstrategy.Context.compose hC (.ctx_seqor .RV (fun x => x) r2 ty (.ctx_top .RV))) hsafe)
  | Econdition r1 r2 r3 ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposeCondition (decomposeExpr r1 .RV (fun x => C (.Econdition x r2 r3 ty))
        (Cstrategy.Context.compose hC
          (.ctx_condition .RV (fun x => x) r2 r3 ty (.ctx_top .RV))) hsafe)
  | Esizeof ty1 ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact .simple rfl
  | Ealignof ty1 ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact .simple rfl
  | Eassign l r ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposeAssign
        (decomposeExpr l .LV (fun x => C (.Eassign x r ty))
          (Cstrategy.Context.compose hC
            (.ctx_assign_left .LV (fun x => x) r ty (.ctx_top .LV))) hsafe)
        (decomposeExpr r .RV (fun x => C (.Eassign l x ty))
          (Cstrategy.Context.compose hC
            (.ctx_assign_right .RV (fun x => x) l ty (.ctx_top .RV))) hsafe)
  | Eassignop op l r tyres ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposeAssignop
        (decomposeExpr l .LV (fun x => C (.Eassignop op x r tyres ty))
          (Cstrategy.Context.compose hC
            (.ctx_assignop_left .LV (fun x => x) op r tyres ty (.ctx_top .LV))) hsafe)
        (decomposeExpr r .RV (fun x => C (.Eassignop op l x tyres ty))
          (Cstrategy.Context.compose hC
            (.ctx_assignop_right .RV (fun x => x) op l tyres ty (.ctx_top .RV))) hsafe)
  | Epostincr id l ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposePostincr (decomposeExpr l .LV (fun x => C (.Epostincr id x ty))
        (Cstrategy.Context.compose hC
          (.ctx_postincr .LV (fun x => x) id ty (.ctx_top .LV))) hsafe)
  | Ecomma r1 r2 ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposeComma (decomposeExpr r1 .RV (fun x => C (.Ecomma x r2 ty))
        (Cstrategy.Context.compose hC (.ctx_comma .RV (fun x => x) r2 ty (.ctx_top .RV))) hsafe)
  | Ecall rf args ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposeCall
        (decomposeExpr rf .RV (fun x => C (.Ecall x args ty))
          (Cstrategy.Context.compose hC
            (.ctx_call_left .RV (fun x => x) args ty (.ctx_top .RV))) hsafe)
        (decomposeExprlist args (fun xs => C (.Ecall rf xs ty))
          (.call rf .Enil ty C hC) hsafe)
  | Ebuiltin ef tys args ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposeBuiltin (decomposeExprlist args (fun xs => C (.Ebuiltin ef tys xs ty))
        (.builtin ef tys .Enil ty C hC) hsafe)
  | Eloc b ofs bf ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact .simple rfl
  | Eparen r tycast ty =>
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact decomposeParen (decomposeExpr r .RV (fun x => C (.Eparen x tycast ty))
        (Cstrategy.Context.compose hC
          (.ctx_paren .RV (fun x => x) tycast ty (.ctx_top .RV))) hsafe)

theorem decomposeExprlist {S : ExtSpec} {ge : CGenv} {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} (rl : Exprlist) :
    ∀ (D : Exprlist → Expr), ContextlistPrime D →
      Cstrategy.Safe S ge (.ExprState f (D rl) k e m) →
      ExprlistDecomposition rl := by
  intro D hD hsafe
  cases rl with
  | Enil => exact .simple rfl
  | Econs r rs =>
      exact decomposeListCons
        (decomposeExpr r .RV (fun x => D (.Econs x rs)) (hD.head rs) hsafe)
        (decomposeExprlist rs (fun xs => D (.Econs r xs)) (hD.tail r) hsafe)

end

/-- Every safe simple expression has the corresponding big-step value or
location.  This is the constructive core used by `canEstep`. -/
theorem simpleCanEval {S : ExtSpec} {ge : CGenv} {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} (a : Expr) :
    ∀ (frm : Kind) (C : Expr → Expr), Simple a = true → Context frm .RV C →
      Cstrategy.Safe S ge (.ExprState f (C a) k e m) →
      match frm with
      | .LV => ∃ b ofs bf, EvalSimpleLvalue ge e m a b ofs bf
      | .RV => ∃ v, EvalSimpleRvalue ge e m a v := by
  intro frm C
  induction a using Expr.rec (motive_2 := fun _ => True) generalizing frm C with
  | Eval v ty =>
      intro hs hC hsafe
      have hk := Cstrategy.safe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact ⟨v, .esr_val v ty⟩
  | Evar x ty =>
      intro hs hC hsafe
      have hk := Cstrategy.safe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hi := CstrategyStuckProof.immSafe_invert
        (Cstrategy.safe_imm_safe hsafe hC) (by simp) (by simp)
      exact Cstrategy.simpleCanEval_var_of_inversion hi
  | Efield l fld ty ih =>
      intro hs hC hsafe
      have hk := Cstrategy.safe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hctx : Context .RV .RV (fun x => C (.Efield x fld ty)) :=
        Cstrategy.Context.compose hC (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))
      obtain ⟨v, hv⟩ := ih .RV _ (by simpa [Simple] using hs) hctx hsafe
      have hsafe' := hv.safe _ hctx hsafe
      have hi := CstrategyStuckProof.immSafe_invert
        (Cstrategy.safe_imm_safe hsafe' hC) (by simp) (by simp)
      obtain ⟨b, ofs, rfl, hi⟩ := hi
      cases hty : l.typeof <;> simp [hty] at hi
      case Tstruct id attr =>
        obtain ⟨co, hco, delta, bf, hoff⟩ := hi
        exact ⟨b, Ptrofs.add ofs (Ptrofs.repr delta), bf,
          .esl_field_struct l fld ty b ofs id co attr delta bf hv hty hco hoff⟩
      case Tunion id attr =>
        obtain ⟨co, hco, delta, bf, hoff⟩ := hi
        exact ⟨b, Ptrofs.add ofs (Ptrofs.repr delta), bf,
          .esl_field_union l fld ty b ofs id co attr delta bf hv hty hoff hco⟩
  | Evalof l ty ih =>
      intro hs hC hsafe
      have hk := Cstrategy.safe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hs' : Simple l = true ∧ typeIsVolatile l.typeof = false := by
        simpa [Simple, Bool.not_eq_true] using hs
      have hctx : Context .LV .RV (fun x => C (.Evalof x ty)) :=
        Cstrategy.Context.compose hC (.ctx_rvalof .LV (fun x => x) ty (.ctx_top .LV))
      obtain ⟨b, ofs, bf, hl⟩ := ih .LV _ hs'.1 hctx hsafe
      have hsafe' := hl.safe _ hctx hsafe
      have hi := CstrategyStuckProof.immSafe_invert
        (Cstrategy.safe_imm_safe hsafe' hC) (by simp) (by simp)
      obtain ⟨hty, t, v, hderef⟩ := hi
      have hnvty : typeIsVolatile ty = false := by simpa [← hty] using hs'.2
      have ht : t = E0 := by
        cases hderef with
        | deref_loc_value => rfl
        | deref_loc_volatile _ _ _ _ hvol _ =>
            rw [hnvty] at hvol
            contradiction
        | deref_loc_reference => rfl
        | deref_loc_copy => rfl
        | deref_loc_bitfield => rfl
      subst t
      exact ⟨v, .esr_rvalof b ofs bf l ty v hl hty.symm hnvty hderef⟩
  | Ederef r ty ih =>
      intro hs hC hsafe
      have hk := Cstrategy.safe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hctx : Context .RV .RV (fun x => C (.Ederef x ty)) :=
        Cstrategy.Context.compose hC (.ctx_deref .RV (fun x => x) ty (.ctx_top .RV))
      obtain ⟨v, hv⟩ := ih .RV _ (by simpa [Simple] using hs) hctx hsafe
      have hsafe' := hv.safe _ hctx hsafe
      have hi := CstrategyStuckProof.immSafe_invert
        (Cstrategy.safe_imm_safe hsafe' hC) (by simp) (by simp)
      obtain ⟨b, ofs, rfl⟩ := hi
      exact ⟨b, ofs, .Full, .esl_deref r ty b ofs hv⟩
  | Eaddrof l ty ih =>
      intro hs hC hsafe
      have hk := Cstrategy.safe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hctx : Context .LV .RV (fun x => C (.Eaddrof x ty)) :=
        Cstrategy.Context.compose hC (.ctx_addrof .LV (fun x => x) ty (.ctx_top .LV))
      obtain ⟨b, ofs, bf, hl⟩ := ih .LV _ (by simpa [Simple] using hs) hctx hsafe
      have hsafe' := hl.safe _ hctx hsafe
      have hi := CstrategyStuckProof.immSafe_invert
        (Cstrategy.safe_imm_safe hsafe' hC) (by simp) (by simp)
      subst bf
      exact ⟨.Vptr b ofs, .esr_addrof b ofs l ty hl⟩
  | Eunop op r ty ih =>
      intro hs hC hsafe
      have hk := Cstrategy.safe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hctx : Context .RV .RV (fun x => C (.Eunop op x ty)) :=
        Cstrategy.Context.compose hC (.ctx_unop .RV (fun x => x) op ty (.ctx_top .RV))
      obtain ⟨v1, hv1⟩ := ih .RV _ (by simpa [Simple] using hs) hctx hsafe
      have hsafe' := hv1.safe _ hctx hsafe
      obtain ⟨v, hop⟩ := CstrategyStuckProof.immSafe_invert
        (Cstrategy.safe_imm_safe hsafe' hC) (by simp) (by simp)
      exact ⟨v, .esr_unop op r ty v1 v hv1 hop⟩
  | Ebinop op r1 r2 ty ih1 ih2 =>
      intro hs hC hsafe
      have hk := Cstrategy.safe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hs' : Simple r1 = true ∧ Simple r2 = true := by simpa [Simple] using hs
      have hctx1 : Context .RV .RV (fun x => C (.Ebinop op x r2 ty)) :=
        Cstrategy.Context.compose hC
          (.ctx_binop_left .RV (fun x => x) op r2 ty (.ctx_top .RV))
      obtain ⟨v1, hv1⟩ := ih1 .RV _ hs'.1 hctx1 hsafe
      have hsafe1 := hv1.safe _ hctx1 hsafe
      have hctx2 : Context .RV .RV (fun x => C (.Ebinop op (.Eval v1 r1.typeof) x ty)) :=
        Cstrategy.Context.compose hC
          (.ctx_binop_right .RV (fun x => x) op (.Eval v1 r1.typeof) ty (.ctx_top .RV))
      obtain ⟨v2, hv2⟩ := ih2 .RV _ hs'.2 hctx2 hsafe1
      have hsafe2 := hv2.safe _ hctx2 hsafe1
      obtain ⟨v, hop⟩ := CstrategyStuckProof.immSafe_binop
        (Cstrategy.safe_imm_safe hsafe2 hC)
      exact ⟨v, .esr_binop op r1 r2 ty v1 v2 v hv1 hv2 hop⟩
  | Ecast r ty ih =>
      intro hs hC hsafe
      have hk := Cstrategy.safe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hctx : Context .RV .RV (fun x => C (.Ecast x ty)) :=
        Cstrategy.Context.compose hC (.ctx_cast .RV (fun x => x) ty (.ctx_top .RV))
      obtain ⟨v1, hv1⟩ := ih .RV _ (by simpa [Simple] using hs) hctx hsafe
      have hsafe' := hv1.safe _ hctx hsafe
      obtain ⟨v, hcast⟩ := CstrategyStuckProof.immSafe_invert
        (Cstrategy.safe_imm_safe hsafe' hC) (by simp) (by simp)
      exact ⟨v, .esr_cast ty r v1 v hv1 hcast⟩
  | Esizeof ty1 ty =>
      intro hs hC hsafe
      have hk := Cstrategy.safe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact Cstrategy.simpleCanEval_sizeof ge e m ty1 ty
  | Ealignof ty1 ty =>
      intro hs hC hsafe
      have hk := Cstrategy.safe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact Cstrategy.simpleCanEval_alignof ge e m ty1 ty
  | Eloc b ofs bf ty =>
      intro hs hC hsafe
      have hk := Cstrategy.safe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact ⟨b, ofs, bf, .esl_loc b ofs ty bf⟩
  | Eseqand | Eseqor | Econdition | Eassign | Eassignop | Epostincr | Ecomma |
    Ecall | Ebuiltin | Eparen =>
      intros
      simp_all [Simple]
  | Enil => trivial
  | Econs => trivial

theorem simpleCanEvalRvalue {S : ExtSpec} {ge : CGenv} {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} {a : Expr} {C : Expr → Expr}
    (hs : Simple a = true) (hC : Context .RV .RV C)
    (hsafe : Cstrategy.Safe S ge (.ExprState f (C a) k e m)) :
    ∃ v, EvalSimpleRvalue ge e m a v ∧
      Cstrategy.Safe S ge (.ExprState f (C (.Eval v a.typeof)) k e m) := by
  obtain ⟨v, hv⟩ := simpleCanEval a .RV C hs hC hsafe
  exact ⟨v, hv, hv.safe C hC hsafe⟩

theorem simpleCanEvalLvalue {S : ExtSpec} {ge : CGenv} {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} {a : Expr} {C : Expr → Expr}
    (hs : Simple a = true) (hC : Context .LV .RV C)
    (hsafe : Cstrategy.Safe S ge (.ExprState f (C a) k e m)) :
    ∃ b ofs bf, EvalSimpleLvalue ge e m a b ofs bf ∧
      Cstrategy.Safe S ge (.ExprState f (C (.Eloc b ofs bf a.typeof)) k e m) := by
  obtain ⟨b, ofs, bf, hv⟩ := simpleCanEval a .LV C hs hC hsafe
  exact ⟨b, ofs, bf, hv, hv.safe C hC hsafe⟩

theorem simpleListCanEval {S : ExtSpec} {ge : CGenv} {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} (rl : Exprlist) :
    ∀ (D : Exprlist → Expr), SimpleList rl = true → ContextlistPrime D →
      Cstrategy.Safe S ge (.ExprState f (D rl) k e m) →
      ∃ vs, EvalSimpleListRaw ge e m rl vs := by
  intro D hs hD hsafe
  cases rl with
  | Enil => exact ⟨[], .nil⟩
  | Econs r rs =>
      have hs' : Simple r = true ∧ SimpleList rs = true := by
        simpa [SimpleList] using hs
      obtain ⟨v, hv, hsafe'⟩ := simpleCanEvalRvalue hs'.1 (hD.head rs) hsafe
      obtain ⟨vs, hvs⟩ := simpleListCanEval rs
        (fun xs => D (.Econs (.Eval v r.typeof) xs)) hs'.2 (hD.tail (.Eval v r.typeof)) hsafe'
      exact ⟨v :: vs, .cons r rs v vs hv hvs⟩
termination_by rl

theorem EvalSimpleListRaw.ofCast {ge : CGenv} {e : CEnv} {m : Mem}
    {rl : Exprlist} {raw : List Val} (h : EvalSimpleListRaw ge e m rl raw) :
    ∀ {tys vals}, CastArguments m (RvalList raw rl) tys vals →
      EvalSimpleList ge e m rl tys vals := by
  intro tys vals hcast
  induction h generalizing tys vals with
  | nil =>
      cases hcast
      exact .esrl_nil
  | cons r rl v raw hr hraw ih =>
      cases hcast with
      | cast_args_cons _ _ _ ty tys value vals hval htail =>
          exact .esrl_cons r rl ty tys value v vals hr hval (ih htail)

theorem rvalList_allValues_stuck (vs : List Val) (rl : Exprlist) :
    CstrategyStuckProof.ExprlistAllValues (RvalList vs rl) := by
  induction vs generalizing rl with
  | nil => simp [RvalList, CstrategyStuckProof.ExprlistAllValues]
  | cons v vs ih =>
      cases rl with
      | Enil => simp [RvalList, CstrategyStuckProof.ExprlistAllValues]
      | Econs r rl =>
          simpa [RvalList, CstrategyStuckProof.ExprlistAllValues] using ih rl

theorem nonEval_match : (a : Expr) → (∀ v ty, a ≠ .Eval v ty) →
    (match a with | .Eval _ _ => False | _ => True)
  | .Eval v ty, h => h v ty rfl
  | .Evar _ _, _ | .Efield _ _ _, _ | .Evalof _ _, _ | .Ederef _ _, _
  | .Eaddrof _ _, _ | .Eunop _ _ _, _ | .Ebinop _ _ _ _, _ | .Ecast _ _, _
  | .Eseqand _ _ _, _ | .Eseqor _ _ _, _ | .Econdition _ _ _ _, _
  | .Esizeof _ _, _ | .Ealignof _ _, _ | .Eassign _ _ _, _
  | .Eassignop _ _ _ _ _, _ | .Epostincr _ _ _, _ | .Ecomma _ _ _, _
  | .Ecall _ _ _, _ | .Ebuiltin _ _ _ _, _ | .Eloc _ _ _ _, _
  | .Eparen _ _ _, _ => True.intro

/-- A safe non-value expression admits the next deterministic expression
step selected by `Cstrategy`. -/
theorem canEstep {S : ExtSpec} {ge : CGenv} {f : Function} {a : Expr}
    {k : Cont} {e : CEnv} {m : Mem}
    (hsafe : Cstrategy.Safe S ge (.ExprState f a k e m))
    (hnot : ∀ v ty, a ≠ .Eval v ty) :
    ∃ t s', Cstrategy.Estep S ge (.ExprState f a k e m) t s' := by
  have hd := decomposeExpr a .RV (fun x => x) (.ctx_top .RV) hsafe
  rcases Cstrategy.decomposeTop_of_decompose hd with hs | ⟨C, redex, heq, hside, hleft⟩
  ·
      obtain ⟨v, hv⟩ := simpleCanEval a .RV (fun x => x) hs (.ctx_top .RV) hsafe
      exact ⟨E0, .ExprState f (.Eval v a.typeof) k e m,
        .step_expr f a k e m v a.typeof hv (nonEval_match a hnot) rfl⟩
  ·
      subst a
      have hC := hleft.toContext
      cases redex with
      | Eval => contradiction
      | Evar => contradiction
      | Efield => contradiction
      | Ederef => contradiction
      | Eaddrof => contradiction
      | Eunop => contradiction
      | Ebinop => contradiction
      | Ecast => contradiction
      | Esizeof => contradiction
      | Ealignof => contradiction
      | Eloc => contradiction
      | Evalof l ty =>
          obtain ⟨hs, hvol⟩ := hside
          have hctx : Context .LV .RV (fun x => C (.Evalof x ty)) :=
            Cstrategy.Context.compose hC (.ctx_rvalof .LV (fun x => x) ty (.ctx_top .LV))
          obtain ⟨b, ofs, bf, hl, hsafe'⟩ := simpleCanEvalLvalue hs hctx hsafe
          obtain ⟨hty, t, v, hderef⟩ := CstrategyStuckProof.immSafe_invert
            (Cstrategy.safe_imm_safe hsafe' hC) (by simp) (by simp)
          exact ⟨t, .ExprState f (C (.Eval v ty)) k e m,
            .step_rvalof_volatile f C l ty k e m b ofs bf t v
              hleft hl hderef hty.symm (by simpa [← hty] using hvol)⟩
      | Eseqand r1 r2 ty =>
          have hctx : Context .RV .RV (fun x => C (.Eseqand x r2 ty)) :=
            Cstrategy.Context.compose hC (.ctx_seqand .RV (fun x => x) r2 ty (.ctx_top .RV))
          obtain ⟨v, hv, hsafe'⟩ := simpleCanEvalRvalue hside hctx hsafe
          obtain ⟨b, hb⟩ := CstrategyStuckProof.immSafe_invert
            (Cstrategy.safe_imm_safe hsafe' hC) (by simp) (by simp)
          cases b with
          | false => exact ⟨E0, _, .step_seqand_false f C r1 r2 ty k e m v hleft hv hb⟩
          | true => exact ⟨E0, _, .step_seqand_true f C r1 r2 ty k e m v hleft hv hb⟩
      | Eseqor r1 r2 ty =>
          have hctx : Context .RV .RV (fun x => C (.Eseqor x r2 ty)) :=
            Cstrategy.Context.compose hC (.ctx_seqor .RV (fun x => x) r2 ty (.ctx_top .RV))
          obtain ⟨v, hv, hsafe'⟩ := simpleCanEvalRvalue hside hctx hsafe
          obtain ⟨b, hb⟩ := CstrategyStuckProof.immSafe_invert
            (Cstrategy.safe_imm_safe hsafe' hC) (by simp) (by simp)
          cases b with
          | false => exact ⟨E0, _, .step_seqor_false f C r1 r2 ty k e m v hleft hv hb⟩
          | true => exact ⟨E0, _, .step_seqor_true f C r1 r2 ty k e m v hleft hv hb⟩
      | Econdition r1 r2 r3 ty =>
          have hctx : Context .RV .RV (fun x => C (.Econdition x r2 r3 ty)) :=
            Cstrategy.Context.compose hC
              (.ctx_condition .RV (fun x => x) r2 r3 ty (.ctx_top .RV))
          obtain ⟨v, hv, hsafe'⟩ := simpleCanEvalRvalue hside hctx hsafe
          obtain ⟨b, hb⟩ := CstrategyStuckProof.immSafe_invert
            (Cstrategy.safe_imm_safe hsafe' hC) (by simp) (by simp)
          exact ⟨E0, _, .step_condition f C r1 r2 r3 ty k e m v b hleft hv hb⟩
      | Eassign l r ty =>
          obtain ⟨hsl, hsr⟩ := hside
          have hctxl : Context .LV .RV (fun x => C (.Eassign x r ty)) :=
            Cstrategy.Context.compose hC
              (.ctx_assign_left .LV (fun x => x) r ty (.ctx_top .LV))
          obtain ⟨b, ofs, bf, hl, hsafe1⟩ := simpleCanEvalLvalue hsl hctxl hsafe
          have hctxr : Context .RV .RV
              (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x ty)) :=
            Cstrategy.Context.compose hC
              (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) ty
                (.ctx_top .RV))
          obtain ⟨v, hr, hsafe2⟩ := simpleCanEvalRvalue hsr hctxr hsafe1
          obtain ⟨v1, m', v', t, hty, hcast, hstore⟩ :=
            CstrategyStuckProof.immSafe_assign (Cstrategy.safe_imm_safe hsafe2 hC)
          exact ⟨t, .ExprState f (C (.Eval v' ty)) k e m',
            .step_assign f C l r ty k e m b ofs bf v v1 t m' v'
              hleft hl hr hcast hstore hty⟩
      | Eassignop op l r tyres ty =>
          obtain ⟨hsl, hsr⟩ := hside
          have hctxl : Context .LV .RV (fun x => C (.Eassignop op x r tyres ty)) :=
            Cstrategy.Context.compose hC
              (.ctx_assignop_left .LV (fun x => x) op r tyres ty (.ctx_top .LV))
          obtain ⟨b, ofs, bf, hl, hsafe1⟩ := simpleCanEvalLvalue hsl hctxl hsafe
          have hctxr : Context .RV .RV
              (fun x => C (.Eassignop op (.Eloc b ofs bf l.typeof) x tyres ty)) :=
            Cstrategy.Context.compose hC
              (.ctx_assignop_right .RV (fun x => x) op (.Eloc b ofs bf l.typeof)
                tyres ty (.ctx_top .RV))
          obtain ⟨v2, hr, hsafe2⟩ := simpleCanEvalRvalue hsr hctxr hsafe1
          obtain ⟨t1, v1, hty, hderef⟩ := CstrategyStuckProof.immSafe_invert
            (Cstrategy.safe_imm_safe hsafe2 hC) (by simp) (by simp)
          cases hbin : semBinaryOperation ge.genvCenv op v1 l.typeof v2 r.typeof m with
          | none =>
              exact ⟨t1, .Stuckstate,
                .step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1 v2 t1
                  hleft hl hderef hr (by simp [hbin]) hty⟩
          | some v3 =>
              cases hcast : semCast v3 tyres l.typeof m with
              | none =>
                  exact ⟨t1, .Stuckstate,
                    .step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1 v2 t1
                      hleft hl hderef hr (by simp [hbin, hcast]) hty⟩
              | some v4 =>
                  by_cases hstore : ∃ t2 m' v', AssignLoc ge l.typeof m b ofs bf v4 t2 m' v'
                  · obtain ⟨t2, m', v', hstore⟩ := hstore
                    exact ⟨t1 ++ t2, .ExprState f (C (.Eval v' ty)) k e m',
                      .step_assignop f C op l r tyres ty k e m b ofs bf v1 v2 v3 v4
                        t1 t2 m' v' (t1 ++ t2) hleft hl hderef hr hbin hcast hstore
                        hty rfl⟩
                  · exact ⟨t1, .Stuckstate,
                      .step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1 v2 t1
                        hleft hl hderef hr (by simpa [hbin, hcast] using hstore) hty⟩
      | Epostincr id l ty =>
          have hctx : Context .LV .RV (fun x => C (.Epostincr id x ty)) :=
            Cstrategy.Context.compose hC
              (.ctx_postincr .LV (fun x => x) id ty (.ctx_top .LV))
          obtain ⟨b, ofs, bf, hl, hsafe'⟩ := simpleCanEvalLvalue hside hctx hsafe
          obtain ⟨t1, v1, hty, hderef⟩ := CstrategyStuckProof.immSafe_invert
            (Cstrategy.safe_imm_safe hsafe' hC) (by simp) (by simp)
          cases hincr : semIncrdecr ge.genvCenv id v1 ty m with
          | none =>
              exact ⟨t1, .Stuckstate,
                .step_postincr_stuck f C id l ty k e m b ofs bf v1 t1
                  hleft hl hderef (by simp [hincr]) hty⟩
          | some v2 =>
              cases hcast : semCast v2 (incrdecrType ty) ty m with
              | none =>
                  exact ⟨t1, .Stuckstate,
                    .step_postincr_stuck f C id l ty k e m b ofs bf v1 t1
                      hleft hl hderef (by simp [hincr, hcast]) hty⟩
              | some v3 =>
                  by_cases hstore : ∃ t2 m' v', AssignLoc ge ty m b ofs bf v3 t2 m' v'
                  · obtain ⟨t2, m', v', hstore⟩ := hstore
                    exact ⟨t1 ++ t2, .ExprState f (C (.Eval v1 ty)) k e m',
                      .step_postincr f C id l ty k e m b ofs bf v1 v2 v3 t1 t2 m' v'
                        (t1 ++ t2) hleft hl hderef hincr hcast hstore hty rfl⟩
                  · exact ⟨t1, .Stuckstate,
                      have hbad : ∀ t2 m' v',
                          ¬ AssignLoc ge l.typeof m b ofs bf v3 t2 m' v' := by
                        intro t2 m' v' ha
                        apply hstore
                        exact ⟨t2, m', v', hty ▸ ha⟩
                      .step_postincr_stuck f C id l ty k e m b ofs bf v1 t1
                        hleft hl hderef (by simpa [hincr, hcast] using hbad) hty⟩
      | Ecomma r1 r2 ty =>
          have hctx : Context .RV .RV (fun x => C (.Ecomma x r2 ty)) :=
            Cstrategy.Context.compose hC (.ctx_comma .RV (fun x => x) r2 ty (.ctx_top .RV))
          obtain ⟨v, hv, hsafe'⟩ := simpleCanEvalRvalue hside hctx hsafe
          have hty := CstrategyStuckProof.immSafe_invert
            (Cstrategy.safe_imm_safe hsafe' hC) (by simp) (by simp)
          exact ⟨E0, .ExprState f (C r2) k e m,
            .step_comma f C r1 r2 ty k e m v hleft hv hty.symm⟩
      | Ecall rf args ty =>
          obtain ⟨hsf, hsa⟩ := hside
          have hctx : Context .RV .RV (fun x => C (.Ecall x args ty)) :=
            Cstrategy.Context.compose hC
              (.ctx_call_left .RV (fun x => x) args ty (.ctx_top .RV))
          obtain ⟨vf, hvf, hsafe1⟩ := simpleCanEvalRvalue hsf hctx hsafe
          let D := fun xs => C (.Ecall (.Eval vf rf.typeof) xs ty)
          have hD : ContextlistPrime D := .call (.Eval vf rf.typeof) .Enil ty C hC
          obtain ⟨raw, hraw⟩ := simpleListCanEval args D hsa hD hsafe1
          have hsteps := hraw.steps (S := S) (f := f) (k := k) D hD
          have hsafe2 := Cstrategy.safe_steps hsafe1 hsteps
          have hi := CstrategyStuckProof.immSafe_invert
            (Cstrategy.safe_imm_safe hsafe2 hC) (by simp) (by simp)
          obtain ⟨targs, tres, cc, fd, vargs, hclass, hfind, hcast, htype⟩ :=
            hi (rvalList_allValues_stuck raw args)
          have hargs := EvalSimpleListRaw.ofCast hraw hcast
          exact ⟨E0, .Callstate fd vargs (.Kcall f e C ty k) m,
            .step_call f C rf args ty k e m targs tres cc vf vargs fd
              hleft hclass hvf hargs hfind htype⟩
      | Ebuiltin ef tys args ty =>
          let D := fun xs => C (.Ebuiltin ef tys xs ty)
          have hD : ContextlistPrime D := .builtin ef tys .Enil ty C hC
          obtain ⟨raw, hraw⟩ := simpleListCanEval args D hside hD hsafe
          have hsteps := hraw.steps (S := S) (f := f) (k := k) D hD
          have hsafe' := Cstrategy.safe_steps hsafe hsteps
          have hi := CstrategyStuckProof.immSafe_invert
            (Cstrategy.safe_imm_safe hsafe' hC) (by simp) (by simp)
          obtain ⟨vargs, t, vres, m', hcast, hext⟩ :=
            hi (rvalList_allValues_stuck raw args)
          exact ⟨t, .ExprState f (C (.Eval vres ty)) k e m',
            .step_builtin f C ef tys args ty k e m vargs t vres m'
              hleft (EvalSimpleListRaw.ofCast hraw hcast) hext⟩
      | Eparen r tycast ty =>
          have hctx : Context .RV .RV (fun x => C (.Eparen x tycast ty)) :=
            Cstrategy.Context.compose hC
              (.ctx_paren .RV (fun x => x) tycast ty (.ctx_top .RV))
          obtain ⟨v1, hv1, hsafe'⟩ := simpleCanEvalRvalue hside hctx hsafe
          obtain ⟨v, hcast⟩ := CstrategyStuckProof.immSafe_invert
            (Cstrategy.safe_imm_safe hsafe' hC) (by simp) (by simp)
          exact ⟨E0, .ExprState f (C (.Eval v ty)) k e m,
            .step_paren f C r tycast ty k e m v1 v hleft hv1 hcast⟩

theorem context_nonEval {C : Expr → Expr} {a : Expr} {frm : Kind}
    (hC : Context frm .RV C) (ha : ∀ v ty, a ≠ .Eval v ty) :
    ∀ v ty, C a ≠ .Eval v ty := by
  cases hC with
  | ctx_top => exact ha
  | ctx_rvalof | ctx_addrof | ctx_unop
  | ctx_binop_left | ctx_binop_right | ctx_cast | ctx_seqand | ctx_seqor
  | ctx_condition | ctx_assign_left | ctx_assign_right | ctx_assignop_left
  | ctx_assignop_right | ctx_postincr | ctx_call_left | ctx_call_right
  | ctx_builtin | ctx_comma | ctx_paren => simp

theorem lred_nonEval {ge : CGenv} {e : CEnv} {a a' : Expr} {m m' : Mem}
    (h : Lred ge e a m a' m') : ∀ v ty, a ≠ .Eval v ty := by
  cases h <;> simp

theorem rred_nonEval {S : ExtSpec} {ge : CGenv} {a a' : Expr}
    {m m' : Mem} {t : Trace} (h : Rred S ge a m t a' m') :
    ∀ v ty, a ≠ .Eval v ty := by
  cases h <;> simp

theorem callred_nonEval {ge : CGenv} {a : Expr} {m : Mem} {fd : CFundefC}
    {args : List Val} {ty : CType} (h : Callred ge a m fd args ty) :
    ∀ v ty, a ≠ .Eval v ty := by
  cases h <;> simp

/-- Safe C states either are final or can take a strategy step. -/
theorem progress {S : ExtSpec} {ge : CGenv} {s : CState}
    (hsafe : Cstrategy.Safe S ge s) :
    (∃ r, FinalState s r) ∨ (∃ t s', Cstrategy.Step S ge s t s') := by
  rcases hsafe s (Smallstep.Star.refl s) with hfinal | ⟨t, s', hstep⟩
  · exact .inl hfinal
  · right
    rcases hstep with hestep | hsstep
    · cases hestep with
      | step_lred C f a k e m a' m' hred hC =>
          obtain ⟨t, s', hs⟩ := canEstep hsafe (context_nonEval hC (lred_nonEval hred))
          exact ⟨t, s', .inl hs⟩
      | step_rred C f a k e m t a' m' hred hC =>
          obtain ⟨t, s', hs⟩ := canEstep hsafe (context_nonEval hC (rred_nonEval hred))
          exact ⟨t, s', .inl hs⟩
      | step_call C f a k e m fd args ty hred hC =>
          obtain ⟨t, s', hs⟩ := canEstep hsafe (context_nonEval hC (callred_nonEval hred))
          exact ⟨t, s', .inl hs⟩
      | step_stuck C f a k e m K hC hnot =>
          exact False.elim (hnot (Cstrategy.safe_imm_safe hsafe hC))
    · exact ⟨t, s', .inr hsstep⟩

/-- The deterministic strategy is a backward simulation of Csem.  Equality
is the match relation and every strategy step is simulated by a positive Csem
execution, so the well-founded stuttering branch is never used. -/
def strategySimulation (S : ExtSpec) (p : CsyntaxProgram) :
    Smallstep.BackwardSimulation (Cstrategy.csemSemantics S p)
      (Cstrategy.semantics S p) where
  Index := Unit
  order := fun _ _ => False
  order_wf := by
    exact WellFounded.intro (fun i => Acc.intro i (fun _ h => h.elim))
  matchState := fun _ s1 s2 => s1 = s2
  initial_exists := by
    intro s hs
    exact ⟨s, hs⟩
  match_initial := by
    intro s1 s2 hs1 hs2
    exact ⟨(), s2, hs2, rfl⟩
  match_final := by
    intro i s1 s2 r hm hsafe hfinal
    subst s2
    exact ⟨s1, Smallstep.Star.refl s1, hfinal⟩
  progress := by
    intro i s1 s2 hm hsafe
    subst s2
    exact progress hsafe
  simulate := by
    intro i s2 t s2' s1 hstep hm hsafe
    subst s2
    exact ⟨(), s2', .inl (CstrategyStuckProof.stepSimulation hstep), rfl⟩

end CstrategyProgressFinal
end CompCert
