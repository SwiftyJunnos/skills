/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.WP.Core
import SafeCompCert.CsemDirect.WP.Steps

/-!
# `CsemWP`, part 4: rules for deterministic steps, builtins and the local-store frame

* `wp_det` / `wp_det_later`: a deterministic step (`DetStep`) at the same index / with the index
  decreased (once per loop iteration);
* `wp_builtin`: an external call inside an expression (`Ebuiltin`), for every result allowed by
  the external specification, with the frame of the promoted locals
  (`LocalStore.builtin_unchanged`);
* `wp_assign_frame`: an assignment through an l-value that is not a promoted local leaves every
  protected block unchanged (`LocalStore.assign_other_unchanged`): the ghost store of the
  promoted locals (this frame and the callers') is framed automatically;
* `wp_assign_local`: an assignment to a promoted local is a store into its block and leaves the
  other protected blocks unchanged (`LocalStore.assign_promoted`, `assign_promoted_frame`).
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert
open CompCert.Cstrategy
open LocalStore (Inv protS protE protK)

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace}

/-! ## Deterministic steps -/

theorem append_E0 (t : Trace) : t ++ E0 = t := List.append_nil t


theorem wp_det {s s' : CState} (h : DetStep c.S c.ge s E0 s') (hw : Wp c Q n t s') :
    Wp c Q n t s :=
  wp_step_det0 (fun _ => h.1) h.2 hw

theorem wp_det_later {s s' : CState} (h : DetStep c.S c.ge s E0 s') (hw : Wp c Q n t s') :
    Wp c Q (n + 1) t s :=
  wp_later_det0 (fun _ => h.1) h.2 hw

/-- A deterministic step with a trace. -/
theorem wp_det_t {s s' : CState} {t₁ : Trace} (h : DetStep c.S c.ge s t₁ s')
    (hw : Wp c Q n (t ++ t₁) s') : Wp c Q n t s :=
  wp_step_det (fun _ => h.1) h.2 hw

/-! ## External calls inside expressions -/

/-- **Builtins** (`Ebuiltin ef tyargs rargs ty` in a left context): the arguments evaluate, the
external call has a result, and every result continues; the protected blocks (promoted locals
of this frame and of the callers) are unchanged by the call. -/
theorem wp_builtin {f : Function} {C : Expr → Expr} {k : Cont} {e : CEnv} {m : Mem}
    {ef : ExternalFunction} {tyargs : List CType} {rargs : Exprlist} {ty : CType}
    {vargs : List Val} (hC : Leftcontext .RV .RV C)
    (hargs : EvalSimpleList c.ge e m rargs tyargs vargs)
    (hex : ∃ t' vres m', externalCall c.S ef c.ge vargs m t' vres m')
    (hall : ∀ t' vres m', externalCall c.S ef c.ge vargs m t' vres m' →
      Mem.UnchangedOn (fun b _ => protS f e k b) m m' →
      Wp c Q n (t ++ t') (.ExprState f (C (.Eval vres ty)) k e m')) :
    Wp c Q n t (.ExprState f (C (.Ebuiltin ef tyargs rargs ty)) k e m) := by
  refine wp_step fun hI => ⟨?_, fun t' s' hs => ?_⟩
  · obtain ⟨t', vres, m', hcall⟩ := hex
    exact ⟨t', _, .inl (.step_builtin f C ef tyargs rargs ty k e m vargs t' vres m' hC hargs hcall)⟩
  · cases step_ctx_inv (a := .Ebuiltin ef tyargs rargs ty) hC hargs.isSimpleList hs with
    | builtin _ _ _ _ vargs' t₂ vres m' hargs' hcall =>
        obtain rfl := CstrategyDeterminism.evalSimpleList_deterministic hargs hargs'
        obtain ⟨lo, hfi, hok⟩ := hI
        have hvals : LocalStore.ValsOk (protS f e k) m.nextblock vargs :=
          LocalStore.evalSimpleList_ok hfi hargs (LocalStore.exprOk_lctx_inner hC hok)
        exact hall _ vres m' hcall (LocalStore.builtin_unchanged c.hS hfi hcall hvals)

/-! ## Assignments -/

theorem wp_assign {f : Function} {C : Expr → Expr} {k : Cont} {e : CEnv} {m : Mem}
    {l r : Expr} {ty : CType} {b : Block} {ofs : Ptrofs} {bf : Bitfield} {v v1 : Val} {m' : Mem}
    {v' : Val} (hC : Leftcontext .RV .RV C) (hl : EvalSimpleLvalue c.ge e m l b ofs bf)
    (hr : EvalSimpleRvalue c.ge e m r v) (hc : semCast v r.typeof l.typeof m = some v1)
    (ha : AssignLoc c.ge l.typeof m b ofs bf v1 E0 m' v') (hvol : typeIsVolatile l.typeof = false)
    (hty : ty = l.typeof) (hw : Wp c Q n t (.ExprState f (C (.Eval v' ty)) k e m')) :
    Wp c Q n t (.ExprState f (C (.Eassign l r ty)) k e m) :=
  wp_det (det_assign hC hl hr hc ha hvol hty) hw

/-- **Assignment through anything but a promoted local**: the protected blocks (the promoted
locals of this frame and of the callers) are unchanged. -/
theorem wp_assign_frame {f : Function} {C : Expr → Expr} {k : Cont} {e : CEnv} {m : Mem}
    {l r : Expr} {ty : CType} {b : Block} {ofs : Ptrofs} {bf : Bitfield} {v v1 : Val} {m' : Mem}
    {v' : Val} (hC : Leftcontext .RV .RV C) (hl : EvalSimpleLvalue c.ge e m l b ofs bf)
    (hr : EvalSimpleRvalue c.ge e m r v) (hc : semCast v r.typeof l.typeof m = some v1)
    (ha : AssignLoc c.ge l.typeof m b ofs bf v1 E0 m' v') (hvol : typeIsVolatile l.typeof = false)
    (hty : ty = l.typeof) (hnot : ∀ x ty, l = .Evar x ty → LocalStore.isPromotable f x = false)
    (hw : Mem.UnchangedOn (fun b _ => protS f e k b) m m' →
      Wp c Q n t (.ExprState f (C (.Eval v' ty)) k e m')) :
    Wp c Q n t (.ExprState f (C (.Eassign l r ty)) k e m) := by
  have hd := det_assign (S := c.S) (f := f) (k := k) hC hl hr hc ha hvol hty
  refine wp_step fun hI => ⟨⟨E0, _, hd.1⟩, fun t' s' hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := hd.2 t' s' hs
  rw [append_E0]
  obtain ⟨lo, hfi, hok⟩ := hI
  have hok' := LocalStore.exprOk_lctx_inner hC hok
  have hv1 := LocalStore.cast_ok hfi.wf hfi.mem hc (LocalStore.rvalue_ok hfi hr hok'.2)
  exact hw (LocalStore.assign_other_unchanged hfi hl hok'.1 hnot ha hv1)

/-- **Assignment to a promoted local**: a store into its block, the other protected blocks
unchanged. -/
theorem wp_assign_local {f : Function} {C : Expr → Expr} {k : Cont} {e : CEnv} {m : Mem}
    {x : Ident} {r : Expr} {ty tyx : CType} {bx : Block} {chunk : MemoryChunk} {v v1 : Val}
    {m' : Mem} (hC : Leftcontext .RV .RV C) (hx : e.get x = some (bx, tyx))
    (hm : accessMode tyx = .By_value chunk) (hvol : typeIsVolatile tyx = false)
    (hr : EvalSimpleRvalue c.ge e m r v) (hc : semCast v r.typeof tyx m = some v1)
    (hst : Mem.store chunk m bx 0 v1 = some m') (hty : ty = tyx)
    (hw : Mem.UnchangedOn (fun b _ => protS f e k b ∧ b ≠ bx) m m' →
      Wp c Q n t (.ExprState f (C (.Eval v1 ty)) k e m')) :
    Wp c Q n t (.ExprState f (C (.Eassign (.Evar x tyx) r ty)) k e m) := by
  have ha : AssignLoc c.ge tyx m bx Ptrofs.zero .Full v1 E0 m' v1 :=
    .assign_loc_value v1 chunk m' hm hvol (by show Mem.store chunk m bx (Ptrofs.unsigned Ptrofs.zero) v1 = some m'; exact hst)
  have hd := det_assign (S := c.S) (f := f) (k := k) hC (.esl_var_local x tyx bx hx) hr hc ha
    hvol hty
  refine wp_step fun hI => ⟨⟨E0, _, hd.1⟩, fun t' s' hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := hd.2 t' s' hs
  rw [append_E0]
  obtain ⟨lo, hfi, hok⟩ := hI
  have hok' := LocalStore.exprOk_lctx_inner hC hok
  have hv1 := LocalStore.cast_ok hfi.wf hfi.mem hc (LocalStore.rvalue_ok hfi hr hok'.2)
  exact hw (LocalStore.assign_promoted_frame hfi ha hv1)

end WP
end CsemDirect
end SafeCompCert
