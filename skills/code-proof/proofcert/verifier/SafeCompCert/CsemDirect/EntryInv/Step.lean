/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.EntryInv.Inv

/-!
# Entry invariant: preservation by every Csem step

`step_finv`: under `ExtHides S` and `GenvOk ge`, every step of Csem (`CompCert.Step`: the
expression steps `Estep`, i.e. head reductions `Lred`, `Rred`, `Callred` in an arbitrary
reduction context, in every evaluation order, and the statement, call and return steps `Sstep`)
from a state satisfying `FInv` reaches a state satisfying `FInv`.

The head reductions: `lred_ok` (the `Eloc` forms created by Csem point to a block of the
environment, of a global symbol, or of a pointer value of the expression), `rred_ok` (memory
reads, writes, operators, casts and builtins, by the local-store lemmas `derefLoc_ok`,
`assignLoc_ok`, `cast_ok`, `binop_ok`, `externalCall_hides` with nothing protected), `callred_ok`.
The statement steps follow `LocalStore.sstep_ok` case by case.
-/

namespace SafeCompCert
namespace CsemDirect
namespace EntryInv

open CompCert
open LocalStore

section Heads

variable {S : ExtSpec} {ge : CGenv}

theorem symb_flat {m : Mem} (hm : MemFacts ge m) :
    ∀ id b, Genv.findSymbol ge.genvGenv id = some b → b < m.nextblock ∧ ¬ NoB b :=
  fun id b hb => ⟨hm.symb id b hb, fun h => h⟩

theorem castArguments_ok {m : Mem} (hm : MemFacts ge m) :
    ∀ {el : Exprlist} {tys : List CType} {vs : List Val}, CastArguments m el tys vs →
      XlOk m.nextblock el → ValsOk NoB m.nextblock vs := by
  intro el tys vs h
  induction h with
  | cast_args_nil => intro _ v hv; cases hv
  | cast_args_cons v ty el targ1 targs v1 vl hc _ ih =>
      intro hel v' hv'
      rcases List.mem_cons.1 hv' with rfl | hv'
      · exact cast_ok hm.wf hm.mem hc hel.1
      · exact ih hel.2 v' hv'

theorem lred_ok {e : CEnv} {a a' : Expr} {m m' : Mem} (hm : MemFacts ge m)
    (henv : EnvOk m.nextblock e) (hl : Lred ge e a m a' m') (ha : XOk m.nextblock a) :
    m' = m ∧ XOk m.nextblock a' := by
  cases hl with
  | red_var_local x ty _ b hx => exact ⟨rfl, henv x b ty hx, fun h => h⟩
  | red_var_global x ty _ b _ hb => exact ⟨rfl, hm.symb x b hb, fun h => h⟩
  | red_deref b ofs ty1 ty _ => exact ⟨rfl, valOk_ptr.1 ha⟩
  | red_field_struct b ofs id co a f ty _ delta bf _ _ => exact ⟨rfl, valOk_ptr.1 ha⟩
  | red_field_union b ofs id co a f ty _ delta bf _ _ => exact ⟨rfl, valOk_ptr.1 ha⟩

theorem vptrofs_ok {n : Block} (o : Ptrofs) : ValOk NoB n (Val.Vptrofs o) := by
  unfold Val.Vptrofs
  split <;> simp

theorem rred_ok (hS : ExtHides S) {a a' : Expr} {m m' : Mem} {t : Trace} (hm : MemFacts ge m)
    (hr : Rred S ge a m t a' m') (ha : XOk m.nextblock a) :
    MemFacts ge m' ∧ m.nextblock ≤ m'.nextblock ∧ XOk m'.nextblock a' := by
  cases hr with
  | red_rvalof b ofs bf ty _ t v hd =>
      exact ⟨hm, Nat.le_refl _, derefLoc_ok hm.mem (symb_flat hm) hd (.inl ha)⟩
  | red_addrof b ofs ty1 ty _ => exact ⟨hm, Nat.le_refl _, valOk_ptr.2 ha.2⟩
  | red_unop op v1 ty1 ty _ v hs => exact ⟨hm, Nat.le_refl _, unop_ok hm.wf hm.mem hs ha⟩
  | red_binop op v1 ty1 v2 ty2 ty _ v hs =>
      exact ⟨hm, Nat.le_refl _, binop_ok hm.wf hm.mem hs ha.1 ha.2⟩
  | red_cast ty v1 ty1 _ v hs => exact ⟨hm, Nat.le_refl _, cast_ok hm.wf hm.mem hs ha⟩
  | red_seqand_true v1 ty1 r2 ty _ _ => exact ⟨hm, Nat.le_refl _, ha.2⟩
  | red_seqand_false v1 ty1 r2 ty _ _ => exact ⟨hm, Nat.le_refl _, by simp [ExprOk]⟩
  | red_seqor_true v1 ty1 r2 ty _ _ => exact ⟨hm, Nat.le_refl _, by simp [ExprOk]⟩
  | red_seqor_false v1 ty1 r2 ty _ _ => exact ⟨hm, Nat.le_refl _, ha.2⟩
  | red_condition v1 ty1 r1 r2 ty b _ _ =>
      refine ⟨hm, Nat.le_refl _, ?_⟩
      cases b
      · exact ha.2.2
      · exact ha.2.1
  | red_sizeof ty1 ty _ => exact ⟨hm, Nat.le_refl _, vptrofs_ok _⟩
  | red_alignof ty1 ty _ => exact ⟨hm, Nat.le_refl _, vptrofs_ok _⟩
  | red_assign b ofs ty1 bf v2 ty2 _ v t m' v' hc hass =>
      have hv := cast_ok hm.wf hm.mem hc ha.2
      obtain ⟨a1, a2, a3, a4, _⟩ := assignLoc_ok hm.wf hm.mem hass hv
      refine ⟨⟨a1, a2, ?_⟩, Nat.le_of_eq a3.symm, ?_⟩ <;> rw [a3]
      · exact hm.symb
      · exact a4
  | red_assignop op b ofs ty1 bf v2 ty2 tyres _ t v1 hd =>
      exact ⟨hm, Nat.le_refl _, ha.1,
        derefLoc_ok hm.mem (symb_flat hm) hd (.inl ha.1), ha.2⟩
  | red_postincr id b ofs ty bf _ t v1 op hd _ =>
      have hv1 := derefLoc_ok hm.mem (symb_flat hm) hd (.inl ha)
      exact ⟨hm, Nat.le_refl _, ⟨ha, hv1, by simp [ExprOk]⟩, hv1⟩
  | red_comma v ty1 r2 ty _ _ => exact ⟨hm, Nat.le_refl _, ha.2⟩
  | red_paren v1 ty1 ty2 ty _ v hs => exact ⟨hm, Nat.le_refl _, cast_ok hm.wf hm.mem hs ha⟩
  | red_builtin ef tyargs el ty _ vargs t vres m' hargs hcall =>
      obtain ⟨a1, a2, a3, a4⟩ := externalCall_hides hS ef NoB _ vargs m t vres m' hcall
        hm.wf hm.mem (castArguments_ok hm hargs ha) (fun _ hb => hb.elim) (symb_flat hm)
      exact ⟨⟨a1, a2, hm.symb.mono a4.nextblock⟩, a4.nextblock, a3⟩

theorem callred_ok (hge : GenvOk ge) {a : Expr} {m : Mem} {fd : CFundefC} {vargs : List Val}
    {ty : CType} (hm : MemFacts ge m) (hc : Callred ge a m fd vargs ty)
    (ha : XOk m.nextblock a) : ValsOk NoB m.nextblock vargs ∧ FunOK fd := by
  cases hc with
  | red_call vf tyf _ tyargs tyres cconv el ty fd vargs hfind hcast _ _ =>
      exact ⟨castArguments_ok hm hcast ha.2, hge _ _ hfind⟩

end Heads

/-! ## Frame helpers -/

section Helpers

variable {ge : CGenv} {f : Function} {e : CEnv} {k : Cont} {m : Mem}

theorem FrameFacts.cont' (h : FrameFacts ge f e k m) {k' : Cont}
    (hc : ContSyn (isPromotable f) k') (hk : FCont m.nextblock k') : FrameFacts ge f e k' m :=
  ⟨h.mf, h.body, h.env, hc, hk⟩

theorem contSyn_of_isCallCont {P : Ident → Bool} {k : Cont} (hk : isCallCont k = true) :
    ContSyn P k := by
  cases k <;> simp_all [isCallCont, ContSyn]

/-- The return of the current function: freeing its blocks. -/
theorem return_finv (h : FrameFacts ge f e k m) {k' : Cont} {v : Val} {m' : Mem}
    (hfree : Mem.freeList m (blocksOfEnv ge e) = some m') (hv : ValOk NoB m.nextblock v)
    (hk' : FCont m.nextblock k') : FInv ge (.Returnstate v k' m') := by
  have hn := freeList_nextblock hfree
  refine ⟨⟨freeList_wf hfree h.mf.wf, freeList_memOk hfree h.mf.mem, ?_⟩, ?_, ?_⟩ <;> rw [hn]
  · exact h.mf.symb
  · exact hv
  · exact hk'

/-- Function entry: allocation of the variables, binding of the parameters. -/
theorem entry_finv {vargs : List Val} {m₁ m₂ : Mem} (hfd : BodyOk f)
    (ha : AllocVariables ge emptyEnv m (f.fnParams ++ f.fnVars) e m₁)
    (hb : BindParameters ge e m₁ f.fnParams vargs m₂) (hm : MemFacts ge m)
    (hargs : ValsOk NoB m.nextblock vargs) (hk : isCallCont k = true)
    (hc : FCont m.nextblock k) : FInv ge (.State f f.fnBody k e m₂) := by
  obtain ⟨a1, a2, a3, _, a5, _⟩ := allocVariables_facts ha
  have henv : EnvOk m₁.nextblock e := fun x b ty hx => by
    rcases a3 x b ty hx with h | h
    · rw [emptyEnv_get] at h; cases h
    · exact h.2.1
  obtain ⟨b1, b2, b3, _⟩ := bindParameters_facts (B := NoB) (Q := NoB) hb
    (fun _ _ _ _ h => h) (a2 hm.wf) (a5 hm.mem fun _ hb => hb.elim)
    (valsOk_mono (fun _ h => h) a1 hargs)
  refine ⟨⟨⟨b1, b2, ?_⟩, hfd, ?_, contSyn_of_isCallCont hk, ?_⟩, stmtSyn_body hfd⟩ <;>
    rw [b3]
  · exact hm.symb.mono a1
  · exact henv
  · exact fcont_mono a1 k hc

end Helpers

/-! ## The step lemma -/

section StepLemma

variable {S : ExtSpec} {ge : CGenv}

theorem estep_finv (hS : ExtHides S) (hge : GenvOk ge) {s s' : CState} {t : Trace}
    (hst : Estep S ge s t s') (hinv : FInv ge s) : FInv ge s' := by
  cases hst with
  | step_lred C f a k e m a' m' hl hC =>
      obtain ⟨h, hCa⟩ := hinv
      obtain ⟨rfl, ha'⟩ := lred_ok h.mf h.env hl (exprOk_ctx_inner hC hCa)
      exact ⟨h, xok_ctx_replace hC hCa ha'⟩
  | step_rred C f a k e m t a' m' hr hC =>
      obtain ⟨h, hCa⟩ := hinv
      obtain ⟨hm', hn, ha'⟩ := rred_ok hS h.mf hr (exprOk_ctx_inner hC hCa)
      exact ⟨h.update hm'.wf hm'.mem hn, xok_ctx_replace hC (xok_mono hn hCa) ha'⟩
  | step_call C f a k e m fd vargs ty hc hC =>
      obtain ⟨h, hCa⟩ := hinv
      obtain ⟨hv, hfd⟩ := callred_ok hge h.mf hc (exprOk_ctx_inner hC hCa)
      exact ⟨h.mf, hv, hfd, rfl, h.body, h.env, h.csyn,
        fun n' hn' a' ha' => xok_ctx_replace hC (xok_mono hn' hCa) ha', h.cont⟩
  | step_stuck => trivial

theorem sstep_finv (hS : ExtHides S) {s s' : CState} {t : Trace}
    (hst : Sstep S ge s t s') (hinv : FInv ge s) : FInv ge s' := by
  cases hst with
  | step_do_1 f x k e m =>
      obtain ⟨h, hs⟩ := hinv
      exact ⟨h.cont' h.csyn h.cont, xok_of_syn (stmtSyn_do hs)⟩
  | step_do_2 f v ty k e m =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn h.cont, stmtSyn_skip⟩
  | step_seq f s1 s2 k e m =>
      obtain ⟨h, hs⟩ := hinv
      exact ⟨h.cont' ⟨(stmtSyn_seq hs).2, h.csyn⟩ h.cont, (stmtSyn_seq hs).1⟩
  | step_skip_seq f s k e m =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn.2 h.cont, h.csyn.1⟩
  | step_continue_seq f s k e m =>
      obtain ⟨h, hs⟩ := hinv
      exact ⟨h.cont' h.csyn.2 h.cont, hs⟩
  | step_break_seq f s k e m =>
      obtain ⟨h, hs⟩ := hinv
      exact ⟨h.cont' h.csyn.2 h.cont, hs⟩
  | step_ifthenelse_1 f a s1 s2 k e m =>
      obtain ⟨h, hs⟩ := hinv
      obtain ⟨h1, h2, h3⟩ := stmtSyn_if hs
      exact ⟨h.cont' ⟨h2, h3, h.csyn⟩ h.cont, xok_of_syn h1⟩
  | step_ifthenelse_2 f v ty s1 s2 k e m b _ =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn.2.2 h.cont, by cases b; exact h.csyn.2.1; exact h.csyn.1⟩
  | step_while f x s k e m =>
      obtain ⟨h, hs⟩ := hinv
      obtain ⟨h1, h2⟩ := stmtSyn_while.1 hs
      exact ⟨h.cont' ⟨h1, h2, h.csyn⟩ h.cont, xok_of_syn h1⟩
  | step_while_false f v ty x s k e m _ =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn.2.2 h.cont, stmtSyn_skip⟩
  | step_while_true f v ty x s k e m _ =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn h.cont, h.csyn.2.1⟩
  | step_skip_or_continue_while f s0 x s k e m _ =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn.2.2 h.cont, stmtSyn_while.2 ⟨h.csyn.1, h.csyn.2.1⟩⟩
  | step_break_while f x s k e m =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn.2.2 h.cont, stmtSyn_skip⟩
  | step_dowhile f a s k e m =>
      obtain ⟨h, hs⟩ := hinv
      obtain ⟨h1, h2⟩ := stmtSyn_dowhile.1 hs
      exact ⟨h.cont' ⟨h1, h2, h.csyn⟩ h.cont, h2⟩
  | step_skip_or_continue_dowhile f s0 x s k e m _ =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn h.cont, xok_of_syn h.csyn.1⟩
  | step_dowhile_false f v ty x s k e m _ =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn.2.2 h.cont, stmtSyn_skip⟩
  | step_dowhile_true f v ty x s k e m _ =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn.2.2 h.cont, stmtSyn_dowhile.2 ⟨h.csyn.1, h.csyn.2.1⟩⟩
  | step_break_dowhile f a s k e m =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn.2.2 h.cont, stmtSyn_skip⟩
  | step_for_start f a1 a2 a3 s k e m _ =>
      obtain ⟨h, hs⟩ := hinv
      obtain ⟨h1, h2, h3, h4⟩ := stmtSyn_for.1 hs
      exact ⟨h.cont' ⟨stmtSyn_for.2 ⟨stmtSyn_skip, h2, h3, h4⟩, h.csyn⟩ h.cont, h1⟩
  | step_for f a2 a3 s k e m =>
      obtain ⟨h, hs⟩ := hinv
      obtain ⟨_, h2, h3, h4⟩ := stmtSyn_for.1 hs
      exact ⟨h.cont' ⟨h2, h3, h4, h.csyn⟩ h.cont, xok_of_syn h2⟩
  | step_for_false f v ty a2 a3 s k e m _ =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn.2.2.2 h.cont, stmtSyn_skip⟩
  | step_for_true f v ty a2 a3 s k e m _ =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn h.cont, h.csyn.2.2.1⟩
  | step_skip_or_continue_for3 f x a2 a3 s k e m _ =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn h.cont, h.csyn.2.1⟩
  | step_break_for3 f a2 a3 s k e m =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn.2.2.2 h.cont, stmtSyn_skip⟩
  | step_skip_for4 f a2 a3 s k e m =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn.2.2.2 h.cont,
        stmtSyn_for.2 ⟨stmtSyn_skip, h.csyn.1, h.csyn.2.1, h.csyn.2.2.1⟩⟩
  | step_return_0 f k e m m' hfree =>
      obtain ⟨h, _⟩ := hinv
      exact return_finv h hfree (by simp) ((fcont_callCont k).2 h.cont)
  | step_return_1 f x k e m =>
      obtain ⟨h, hs⟩ := hinv
      exact ⟨h.cont' h.csyn h.cont, xok_of_syn (stmtSyn_return hs)⟩
  | step_return_2 f v1 ty k e m v2 m' hcast hfree =>
      obtain ⟨h, hv⟩ := hinv
      exact return_finv h hfree (cast_ok h.mf.wf h.mf.mem hcast hv)
        ((fcont_callCont k).2 h.cont)
  | step_skip_call f k e m m' _ hfree =>
      obtain ⟨h, _⟩ := hinv
      exact return_finv h hfree (by simp) h.cont
  | step_switch f x sl k e m =>
      obtain ⟨h, hs⟩ := hinv
      obtain ⟨h1, h2⟩ := stmtSyn_switch hs
      exact ⟨h.cont' ⟨h2, h.csyn⟩ h.cont, xok_of_syn h1⟩
  | step_expr_switch f ty sl k e m v n _ =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn.2 h.cont, selectSwitch_syn n h.csyn.1⟩
  | step_skip_break_switch f x k e m _ =>
      obtain ⟨h, _⟩ := hinv
      exact ⟨h.cont' h.csyn h.cont, stmtSyn_skip⟩
  | step_continue_switch f k e m =>
      obtain ⟨h, hs⟩ := hinv
      exact ⟨h.cont' h.csyn h.cont, hs⟩
  | step_label f lbl s k e m =>
      obtain ⟨h, hs⟩ := hinv
      exact ⟨h, stmtSyn_label hs⟩
  | step_goto f lbl k e m s' k' hfind =>
      obtain ⟨h, _⟩ := hinv
      obtain ⟨h1, h2, _⟩ := findLabel_ok lbl f.fnBody (callCont k) hfind
        (stmtSyn_body h.body) (contSyn_callCont _ k h.csyn)
      exact ⟨h.cont' h2 ((fcont_findLabel hfind).2 ((fcont_callCont k).2 h.cont)), h1⟩
  | step_internal_function f vargs k m e m1 m2 _ ha hb =>
      obtain ⟨hm, hargs, hfd, hk, hc⟩ := hinv
      exact entry_finv hfd ha hb hm hargs hk hc
  | step_external_function ef targs tres cc vargs k m vres t m' hcall =>
      obtain ⟨hm, hargs, _, _, hc⟩ := hinv
      obtain ⟨a1, a2, a3, a4⟩ := externalCall_hides hS ef NoB _ vargs m t vres m' hcall
        hm.wf hm.mem hargs (fun _ hb => hb.elim) (symb_flat hm)
      exact ⟨⟨a1, a2, hm.symb.mono a4.nextblock⟩, a3, fcont_mono a4.nextblock k hc⟩
  | step_returnstate v f e C ty k m =>
      obtain ⟨hm, hv, hb, he, hcs, hctx, hc⟩ := hinv
      exact ⟨⟨hm, hb, he, hcs, hc⟩, hctx m.nextblock (Nat.le_refl _) _ hv⟩

/-- **Preservation**: every Csem step, in every evaluation order, keeps `FInv`. -/
theorem step_finv (hS : ExtHides S) (hge : GenvOk ge) {s s' : CState} {t : Trace}
    (hst : CompCert.Step S ge s t s') (hinv : FInv ge s) : FInv ge s' := by
  rcases hst with h | h
  · exact estep_finv hS hge h hinv
  · exact sstep_finv hS h hinv

/-- `FInv` holds along every Csem run. -/
theorem star_finv (hS : ExtHides S) (hge : GenvOk ge) {s s' : CState} {t : Trace}
    (hst : Smallstep.Star (CompCert.Step S ge) s t s') (hinv : FInv ge s) : FInv ge s' := by
  induction hst with
  | refl => exact hinv
  | step h _ ih => exact ih (step_finv hS hge h hinv)

end StepLemma

end EntryInv
end CsemDirect
end SafeCompCert
