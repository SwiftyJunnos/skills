/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.CstrategyProgressFinal
import SafeCompCert.CsemStrategyShape

/-!
# Cstrategy progress from local pure safety

CompCert's `CstrategyProgressFinal.canEstep` derives a strategy expression
step from *Csem safety* of the state (`Cstrategy.Safe`: no stuck state along
any silent Csem execution, including through calls).  That hypothesis is not
available for a terminating run of a call (a later part of the program may go
wrong, and silent external calls may be nondeterministic).

This file establishes the same progress statement from the weaker *local pure
safety* `PSafe`: no state reachable by **pure** Csem steps
(`CsemPureStep.PStep`) has a pure step into `Stuckstate`, i.e. every redex
in an evaluation context of such a state is immediately safe.
`psafe_of_safe`: `Cstrategy.Safe` implies `PSafe`, so the hypothesis is
indeed weaker.

The proofs of `decomposeExpr`, `simpleCanEval`, `simpleListCanEval` and
`canEstep` are copies of those of the port (`CstrategyProgressFinal`), with
`Cstrategy.Safe` replaced by `PSafe`.  They use the pure-step versions of
the simple-evaluation executions (`EvalSimpleRvalue.psteps`,
`EvalSimpleLvalue.psteps`, `EvalSimpleListRaw.psteps`), which are not new:
they are those of `CsemStrategyShape` (simple evaluation only fires `Lred`
and silent non-builtin `Rred` redexes).  The only lemmas specific to this
file are `PSafe`, `psafe_steps`, `psafe_imm_safe`, `psafe_expr_kind`,
`psafe_of_safe` and the `.psafe` corollaries of the `psteps` lemmas.
-/

namespace SafeCompCert
namespace CstrategyProgressPure

open CompCert
open CompCert.Cstrategy
open CompCert.CstrategyProgressFinal (nonEval_match EvalSimpleListRaw.ofCast
  rvalList_allValues_stuck)
open CsemPureStep
open CsemStrategyShape (PS ps_trans ps_one)

/-- Local pure safety: no pure-reachable state has a pure step into
`Stuckstate`. -/
def PSafe (S : ExtSpec) (ge : CGenv) (s : CState) : Prop :=
  ∀ s', PS S ge s s' → ¬ PStep S ge s' .Stuckstate

section Basic

variable {S : ExtSpec} {ge : CGenv}

theorem psafe_steps {s s' : CState} (hs : PSafe S ge s) (h : PS S ge s s') :
    PSafe S ge s' :=
  fun s'' h' => hs s'' (ps_trans h h')

theorem psafe_imm_safe {f : Function} {C : Expr → Expr} {a : Expr} {k : Cont} {e : CEnv}
    {m : Mem} {K : Kind} (hsafe : PSafe S ge (.ExprState f (C a) k e m))
    (hctx : Context K .RV C) : ImmSafe S ge e K a m := by
  classical
  apply Classical.byContradiction
  intro hnot
  exact hsafe _ (.refl _) (.stuck C f a k e m K hctx hnot)

theorem psafe_expr_kind {frm : Kind} {C : Expr → Expr} {f : Function} {a : Expr}
    {k : Cont} {e : CEnv} {m : Mem} (hctx : Context frm .RV C)
    (hsafe : PSafe S ge (.ExprState f (C a) k e m)) : ExprKind a = frm :=
  imm_safe_kind S ge e frm a m (psafe_imm_safe hsafe hctx)

/-- Csem safety (`Cstrategy.Safe`, the hypothesis of the port's
`canEstep`) implies local pure safety. -/
theorem psafe_of_safe {s : CState} (h : Cstrategy.Safe S ge s) : PSafe S ge s := by
  intro s' hps hst
  have hstar : Smallstep.Star (CompCert.Step S ge) s E0 s' := by
    clear h hst
    induction hps with
    | refl => exact .refl _
    | step hp _ ih => exact Smallstep.Star.step (pstep_step hp) ih
  rcases h _ (hstar.trans (Smallstep.Star.one (pstep_step hst))) with ⟨r, hr⟩ | ⟨t, s'', hs⟩
  · cases hr
  · rcases hs with hs | hs <;> cases hs

theorem _root_.CompCert.Cstrategy.EvalSimpleRvalue.psafe {f : Function} {k : Cont} {e : CEnv} {m : Mem} {a : Expr}
    {v : Val} (h : EvalSimpleRvalue ge e m a v) (C : Expr → Expr)
    (hC : Context .RV .RV C) (hs : PSafe S ge (.ExprState f (C a) k e m)) :
    PSafe S ge (.ExprState f (C (.Eval v a.typeof)) k e m) :=
  psafe_steps hs (SafeCompCert.CsemStrategyShape.EvalSimpleRvalue.psteps (S := S) (f := f) (k := k) h C hC)

theorem _root_.CompCert.Cstrategy.EvalSimpleLvalue.psafe {f : Function} {k : Cont} {e : CEnv} {m : Mem} {a : Expr}
    {b : Block} {ofs : Ptrofs} {bf : Bitfield} (h : EvalSimpleLvalue ge e m a b ofs bf)
    (C : Expr → Expr) (hC : Context .LV .RV C) (hs : PSafe S ge (.ExprState f (C a) k e m)) :
    PSafe S ge (.ExprState f (C (.Eloc b ofs bf a.typeof)) k e m) :=
  psafe_steps hs (SafeCompCert.CsemStrategyShape.EvalSimpleLvalue.psteps (S := S) (f := f) (k := k) h C hC)

end Basic


mutual

theorem decomposeExpr {S : ExtSpec} {ge : CGenv} {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} (a : Expr) :
    ∀ (frm : Kind) (C : Expr → Expr), Context frm .RV C →
      PSafe S ge (.ExprState f (C a) k e m) →
      ExprDecomposition a frm := by
  intro frm C hC hsafe
  have hk := psafe_expr_kind hC hsafe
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
      PSafe S ge (.ExprState f (D rl) k e m) →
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
      PSafe S ge (.ExprState f (C a) k e m) →
      match frm with
      | .LV => ∃ b ofs bf, EvalSimpleLvalue ge e m a b ofs bf
      | .RV => ∃ v, EvalSimpleRvalue ge e m a v := by
  intro frm C
  induction a using Expr.rec (motive_2 := fun _ => True) generalizing frm C with
  | Eval v ty =>
      intro hs hC hsafe
      have hk := psafe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact ⟨v, .esr_val v ty⟩
  | Evar x ty =>
      intro hs hC hsafe
      have hk := psafe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hi := CstrategyStuckProof.immSafe_invert
        (psafe_imm_safe hsafe hC) (by simp) (by simp)
      exact Cstrategy.simpleCanEval_var_of_inversion hi
  | Efield l fld ty ih =>
      intro hs hC hsafe
      have hk := psafe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hctx : Context .RV .RV (fun x => C (.Efield x fld ty)) :=
        Cstrategy.Context.compose hC (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))
      obtain ⟨v, hv⟩ := ih .RV _ (by simpa [Simple] using hs) hctx hsafe
      have hsafe' := hv.psafe _ hctx hsafe
      have hi := CstrategyStuckProof.immSafe_invert
        (psafe_imm_safe hsafe' hC) (by simp) (by simp)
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
      have hk := psafe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hs' : Simple l = true ∧ typeIsVolatile l.typeof = false := by
        simpa [Simple, Bool.not_eq_true] using hs
      have hctx : Context .LV .RV (fun x => C (.Evalof x ty)) :=
        Cstrategy.Context.compose hC (.ctx_rvalof .LV (fun x => x) ty (.ctx_top .LV))
      obtain ⟨b, ofs, bf, hl⟩ := ih .LV _ hs'.1 hctx hsafe
      have hsafe' := hl.psafe _ hctx hsafe
      have hi := CstrategyStuckProof.immSafe_invert
        (psafe_imm_safe hsafe' hC) (by simp) (by simp)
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
      have hk := psafe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hctx : Context .RV .RV (fun x => C (.Ederef x ty)) :=
        Cstrategy.Context.compose hC (.ctx_deref .RV (fun x => x) ty (.ctx_top .RV))
      obtain ⟨v, hv⟩ := ih .RV _ (by simpa [Simple] using hs) hctx hsafe
      have hsafe' := hv.psafe _ hctx hsafe
      have hi := CstrategyStuckProof.immSafe_invert
        (psafe_imm_safe hsafe' hC) (by simp) (by simp)
      obtain ⟨b, ofs, rfl⟩ := hi
      exact ⟨b, ofs, .Full, .esl_deref r ty b ofs hv⟩
  | Eaddrof l ty ih =>
      intro hs hC hsafe
      have hk := psafe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hctx : Context .LV .RV (fun x => C (.Eaddrof x ty)) :=
        Cstrategy.Context.compose hC (.ctx_addrof .LV (fun x => x) ty (.ctx_top .LV))
      obtain ⟨b, ofs, bf, hl⟩ := ih .LV _ (by simpa [Simple] using hs) hctx hsafe
      have hsafe' := hl.psafe _ hctx hsafe
      have hi := CstrategyStuckProof.immSafe_invert
        (psafe_imm_safe hsafe' hC) (by simp) (by simp)
      subst bf
      exact ⟨.Vptr b ofs, .esr_addrof b ofs l ty hl⟩
  | Eunop op r ty ih =>
      intro hs hC hsafe
      have hk := psafe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hctx : Context .RV .RV (fun x => C (.Eunop op x ty)) :=
        Cstrategy.Context.compose hC (.ctx_unop .RV (fun x => x) op ty (.ctx_top .RV))
      obtain ⟨v1, hv1⟩ := ih .RV _ (by simpa [Simple] using hs) hctx hsafe
      have hsafe' := hv1.psafe _ hctx hsafe
      obtain ⟨v, hop⟩ := CstrategyStuckProof.immSafe_invert
        (psafe_imm_safe hsafe' hC) (by simp) (by simp)
      exact ⟨v, .esr_unop op r ty v1 v hv1 hop⟩
  | Ebinop op r1 r2 ty ih1 ih2 =>
      intro hs hC hsafe
      have hk := psafe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hs' : Simple r1 = true ∧ Simple r2 = true := by simpa [Simple] using hs
      have hctx1 : Context .RV .RV (fun x => C (.Ebinop op x r2 ty)) :=
        Cstrategy.Context.compose hC
          (.ctx_binop_left .RV (fun x => x) op r2 ty (.ctx_top .RV))
      obtain ⟨v1, hv1⟩ := ih1 .RV _ hs'.1 hctx1 hsafe
      have hsafe1 := hv1.psafe _ hctx1 hsafe
      have hctx2 : Context .RV .RV (fun x => C (.Ebinop op (.Eval v1 r1.typeof) x ty)) :=
        Cstrategy.Context.compose hC
          (.ctx_binop_right .RV (fun x => x) op (.Eval v1 r1.typeof) ty (.ctx_top .RV))
      obtain ⟨v2, hv2⟩ := ih2 .RV _ hs'.2 hctx2 hsafe1
      have hsafe2 := hv2.psafe _ hctx2 hsafe1
      obtain ⟨v, hop⟩ := CstrategyStuckProof.immSafe_binop
        (psafe_imm_safe hsafe2 hC)
      exact ⟨v, .esr_binop op r1 r2 ty v1 v2 v hv1 hv2 hop⟩
  | Ecast r ty ih =>
      intro hs hC hsafe
      have hk := psafe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      have hctx : Context .RV .RV (fun x => C (.Ecast x ty)) :=
        Cstrategy.Context.compose hC (.ctx_cast .RV (fun x => x) ty (.ctx_top .RV))
      obtain ⟨v1, hv1⟩ := ih .RV _ (by simpa [Simple] using hs) hctx hsafe
      have hsafe' := hv1.psafe _ hctx hsafe
      obtain ⟨v, hcast⟩ := CstrategyStuckProof.immSafe_invert
        (psafe_imm_safe hsafe' hC) (by simp) (by simp)
      exact ⟨v, .esr_cast ty r v1 v hv1 hcast⟩
  | Esizeof ty1 ty =>
      intro hs hC hsafe
      have hk := psafe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact Cstrategy.simpleCanEval_sizeof ge e m ty1 ty
  | Ealignof ty1 ty =>
      intro hs hC hsafe
      have hk := psafe_expr_kind hC hsafe
      cases frm <;> simp [Cstrategy.ExprKind] at hk ⊢
      exact Cstrategy.simpleCanEval_alignof ge e m ty1 ty
  | Eloc b ofs bf ty =>
      intro hs hC hsafe
      have hk := psafe_expr_kind hC hsafe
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
    (hsafe : PSafe S ge (.ExprState f (C a) k e m)) :
    ∃ v, EvalSimpleRvalue ge e m a v ∧
      PSafe S ge (.ExprState f (C (.Eval v a.typeof)) k e m) := by
  obtain ⟨v, hv⟩ := simpleCanEval a .RV C hs hC hsafe
  exact ⟨v, hv, hv.psafe C hC hsafe⟩

theorem simpleCanEvalLvalue {S : ExtSpec} {ge : CGenv} {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} {a : Expr} {C : Expr → Expr}
    (hs : Simple a = true) (hC : Context .LV .RV C)
    (hsafe : PSafe S ge (.ExprState f (C a) k e m)) :
    ∃ b ofs bf, EvalSimpleLvalue ge e m a b ofs bf ∧
      PSafe S ge (.ExprState f (C (.Eloc b ofs bf a.typeof)) k e m) := by
  obtain ⟨b, ofs, bf, hv⟩ := simpleCanEval a .LV C hs hC hsafe
  exact ⟨b, ofs, bf, hv, hv.psafe C hC hsafe⟩

theorem simpleListCanEval {S : ExtSpec} {ge : CGenv} {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} (rl : Exprlist) :
    ∀ (D : Exprlist → Expr), SimpleList rl = true → ContextlistPrime D →
      PSafe S ge (.ExprState f (D rl) k e m) →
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


theorem canEstep {S : ExtSpec} {ge : CGenv} {f : Function} {a : Expr}
    {k : Cont} {e : CEnv} {m : Mem}
    (hsafe : PSafe S ge (.ExprState f a k e m))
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
            (psafe_imm_safe hsafe' hC) (by simp) (by simp)
          exact ⟨t, .ExprState f (C (.Eval v ty)) k e m,
            .step_rvalof_volatile f C l ty k e m b ofs bf t v
              hleft hl hderef hty.symm (by simpa [← hty] using hvol)⟩
      | Eseqand r1 r2 ty =>
          have hctx : Context .RV .RV (fun x => C (.Eseqand x r2 ty)) :=
            Cstrategy.Context.compose hC (.ctx_seqand .RV (fun x => x) r2 ty (.ctx_top .RV))
          obtain ⟨v, hv, hsafe'⟩ := simpleCanEvalRvalue hside hctx hsafe
          obtain ⟨b, hb⟩ := CstrategyStuckProof.immSafe_invert
            (psafe_imm_safe hsafe' hC) (by simp) (by simp)
          cases b with
          | false => exact ⟨E0, _, .step_seqand_false f C r1 r2 ty k e m v hleft hv hb⟩
          | true => exact ⟨E0, _, .step_seqand_true f C r1 r2 ty k e m v hleft hv hb⟩
      | Eseqor r1 r2 ty =>
          have hctx : Context .RV .RV (fun x => C (.Eseqor x r2 ty)) :=
            Cstrategy.Context.compose hC (.ctx_seqor .RV (fun x => x) r2 ty (.ctx_top .RV))
          obtain ⟨v, hv, hsafe'⟩ := simpleCanEvalRvalue hside hctx hsafe
          obtain ⟨b, hb⟩ := CstrategyStuckProof.immSafe_invert
            (psafe_imm_safe hsafe' hC) (by simp) (by simp)
          cases b with
          | false => exact ⟨E0, _, .step_seqor_false f C r1 r2 ty k e m v hleft hv hb⟩
          | true => exact ⟨E0, _, .step_seqor_true f C r1 r2 ty k e m v hleft hv hb⟩
      | Econdition r1 r2 r3 ty =>
          have hctx : Context .RV .RV (fun x => C (.Econdition x r2 r3 ty)) :=
            Cstrategy.Context.compose hC
              (.ctx_condition .RV (fun x => x) r2 r3 ty (.ctx_top .RV))
          obtain ⟨v, hv, hsafe'⟩ := simpleCanEvalRvalue hside hctx hsafe
          obtain ⟨b, hb⟩ := CstrategyStuckProof.immSafe_invert
            (psafe_imm_safe hsafe' hC) (by simp) (by simp)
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
            CstrategyStuckProof.immSafe_assign (psafe_imm_safe hsafe2 hC)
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
            (psafe_imm_safe hsafe2 hC) (by simp) (by simp)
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
            (psafe_imm_safe hsafe' hC) (by simp) (by simp)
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
            (psafe_imm_safe hsafe' hC) (by simp) (by simp)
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
          have hsteps := CsemStrategyShape.EvalSimpleListRaw.psteps (S := S) (f := f) (k := k) hraw D hD
          have hsafe2 := psafe_steps hsafe1 hsteps
          have hi := CstrategyStuckProof.immSafe_invert
            (psafe_imm_safe hsafe2 hC) (by simp) (by simp)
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
          have hsteps := CsemStrategyShape.EvalSimpleListRaw.psteps (S := S) (f := f) (k := k) hraw D hD
          have hsafe' := psafe_steps hsafe hsteps
          have hi := CstrategyStuckProof.immSafe_invert
            (psafe_imm_safe hsafe' hC) (by simp) (by simp)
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
            (psafe_imm_safe hsafe' hC) (by simp) (by simp)
          exact ⟨E0, .ExprState f (C (.Eval v ty)) k e m,
            .step_paren f C r tycast ty k e m v1 v hleft hv1 hcast⟩

end CstrategyProgressPure
end SafeCompCert
