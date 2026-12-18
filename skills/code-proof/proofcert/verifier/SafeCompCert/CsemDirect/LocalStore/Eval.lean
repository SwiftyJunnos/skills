/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.LocalStore.Inv

/-!
# Local store: evaluation of simple expressions under the invariant

In a state satisfying the frame invariant `FrameInv ge f e k m lo` (protected blocks
`B = protS f e k`, bound `n = m.nextblock`):

* `lvalue_cases`: a simple l-value whose evaluation denotes a protected block is the name `x`
  of a promotable local of the current frame (`Evar x ty`, `e.get x = some (b, ty)`, offset 0,
  no bit field); any other l-value denotes a clean block. **This is the "accessed only by
  `Evar x` in its own frame" property.**
* `rvalue_ok`: a simple r-value evaluates to a clean value;
* `derefLoc_ok`, `assignLoc_ok`, `evalSimpleList_ok`: reads, writes and argument lists.
-/

namespace SafeCompCert
namespace CsemDirect
namespace LocalStore

open CompCert
open Cstrategy

/-! ## Memory operations -/

theorem store_pos {chunk : MemoryChunk} {m m' : Mem} {b : Block} {ofs : Int} {v : Val}
    (hwf : Mem.Wf m) (hs : Mem.store chunk m b ofs v = some m') : 1 ≤ b := by
  unfold Mem.store at hs
  split at hs
  next hva =>
    simp only [Mem.validAccess, Bool.and_eq_true] at hva
    have hsize : 0 < chunk.size := by cases chunk <;> decide
    exact hwf.block_pos_of_perm (Mem.rangePerm_first (by omega) hva.1)
  next => cases hs

/-- The facts about a store of a clean value. -/
theorem store_facts {B : Block → Prop} {chunk : MemoryChunk} {m m' : Mem} {b : Block}
    {ofs : Int} {v : Val} (hs : Mem.store chunk m b ofs v = some m') (hwf : Mem.Wf m)
    (hok : MemOk B m) (hv : ValOk B m.nextblock v) :
    Mem.Wf m' ∧ MemOk B m' ∧ m'.nextblock = m.nextblock ∧
      ∀ Q : Block → Prop, ¬ Q b → Mem.UnchangedOn (fun b _ => Q b) m m' := by
  have hn := Mem.nextblock_store hs
  refine ⟨Mem.wf_store hwf (store_pos hwf hs) hs, ?_, hn, fun Q hQ => store_unchanged hs hQ⟩
  have := store_memOk hs hok hv
  exact this

theorem pmap_set_zero {A : Type} (v : A) (pm : PMap A) : PMap.set 0 v pm = pm := by
  cases pm with
  | mk d t =>
      simp only [PMap.set]
      congr 1
      rw [PTree.set.eq_def]; simp

/-- The facts about a byte store of clean memvals. -/
theorem storebytes_facts {B : Block → Prop} {m m' : Mem} {b : Block} {ofs : Int}
    {bytes : List Memval} (hs : Mem.storebytes m b ofs bytes = some m') (hwf : Mem.Wf m)
    (hok : MemOk B m) (hb : ∀ c ∈ bytes, MvOk B m.nextblock c) :
    Mem.Wf m' ∧ MemOk B m' ∧ m'.nextblock = m.nextblock ∧
      ∀ Q : Block → Prop, ¬ Q b → Mem.UnchangedOn (fun b _ => Q b) m m' := by
  have hn := Mem.nextblock_storebytes hs
  refine ⟨?_, ?_, hn, fun Q hQ => storebytes_unchanged hs hQ⟩
  · by_cases h1 : 1 ≤ b
    · exact Mem.wf_storebytes hwf h1 hs
    · have h0 : b = 0 := Nat.le_zero.mp (Nat.not_lt.mp h1)
      subst h0
      unfold Mem.storebytes at hs
      split at hs
      · cases hs; rw [pmap_set_zero]; exact hwf
      · cases hs
  · have := storebytes_memOk hs hok hb
    exact this

/-! ## Event values -/

theorem eventval_ok {ge : CGenv} {B : Block → Prop} {n : Block}
    (hsym : ∀ id b, Genv.findSymbol ge.genvGenv id = some b → b < n ∧ ¬ B b)
    {ev : Eventval} {ty : Typ} {v : Val} (h : EventvalMatch (ge : Senv) ev ty v) :
    ValOk B n v := by
  cases h with
  | ev_match_ptr id b ofs _ hs => exact valOk_ptr.2 (hsym id b hs)
  | _ => simp

theorem loadResult_ok {B : Block → Prop} {n : Block} (chunk : MemoryChunk) {v : Val}
    (h : ValOk B n v) : ValOk B n (Val.loadResult chunk v) := Val.loadResult_inject chunk h

/-! ## Reads and writes -/

theorem derefLoc_ok {ge : CGenv} {B : Block → Prop} {m : Mem}
    (hok : MemOk B m)
    (hsym : ∀ id b, Genv.findSymbol ge.genvGenv id = some b → b < m.nextblock ∧ ¬ B b)
    {ty : CType} {b : Block} {ofs : Ptrofs} {bf : Bitfield} {t : Trace} {v : Val}
    (hd : DerefLoc ge ty m b ofs bf t v)
    (hb : (b < m.nextblock ∧ ¬ B b) ∨ promotableType ty = true) : ValOk B m.nextblock v := by
  cases hd with
  | deref_loc_value chunk v _ _ hl => exact loadv_ok hok hl
  | deref_loc_volatile chunk t v _ _ hvl =>
      cases hvl with
      | volatile_load_vol id ev v _ _ hev => exact loadResult_ok chunk (eventval_ok hsym hev)
      | volatile_load_nonvol v _ hl => exact load_ok hok hl
  | deref_loc_reference hm =>
      rcases hb with hb | hb
      · exact valOk_ptr.2 hb
      · obtain ⟨chunk, hm', _⟩ := promotableType_byValue hb
        rw [hm] at hm'; cases hm'
  | deref_loc_copy hm =>
      rcases hb with hb | hb
      · exact valOk_ptr.2 hb
      · obtain ⟨chunk, hm', _⟩ := promotableType_byValue hb
        rw [hm] at hm'; cases hm'
  | deref_loc_bitfield sz sg pos width v hl =>
      cases hl; simp

/-- A write of a clean value. -/
theorem assignLoc_ok {ge : CGenv} {B : Block → Prop} {m m' : Mem} (hwf : Mem.Wf m)
    (hok : MemOk B m) {ty : CType} {b : Block} {ofs : Ptrofs} {bf : Bitfield} {v : Val}
    {t : Trace} {v' : Val} (ha : AssignLoc ge ty m b ofs bf v t m' v')
    (hv : ValOk B m.nextblock v) :
    Mem.Wf m' ∧ MemOk B m' ∧ m'.nextblock = m.nextblock ∧ ValOk B m.nextblock v' ∧
      ∀ Q : Block → Prop, ¬ Q b → Mem.UnchangedOn (fun b _ => Q b) m m' := by
  cases ha with
  | assign_loc_value v chunk m' _ _ hs =>
      obtain ⟨h1, h2, h3, h4⟩ := store_facts hs hwf hok hv
      exact ⟨h1, h2, h3, hv, h4⟩
  | assign_loc_volatile v chunk t m' _ _ hvs =>
      cases hvs with
      | volatile_store_vol =>
          exact ⟨hwf, hok, rfl, hv, fun _ _ => Mem.unchangedOn_refl _ _⟩
      | volatile_store_nonvol _ _ _ hs =>
          obtain ⟨h1, h2, h3, h4⟩ := store_facts hs hwf hok hv
          exact ⟨h1, h2, h3, hv, h4⟩
  | assign_loc_copy b' ofs' bytes m' _ _ _ _ hl hs =>
      obtain ⟨h1, h2, h3, h4⟩ := storebytes_facts hs hwf hok (loadbytes_ok hok hl)
      exact ⟨h1, h2, h3, hv, h4⟩
  | assign_loc_bitfield sz sg pos width v m' v' hsb =>
      cases hsb with
      | store_bitfield_intro _ _ _ _ _ _ _ _ c n _ _ _ _ _ _ _ hs =>
          obtain ⟨h1, h2, h3, h4⟩ := store_facts hs hwf hok (by simp)
          exact ⟨h1, h2, h3, by simp, h4⟩

/-! ## Simple expressions -/

section Simple

variable {ge : CGenv} {f : Function} {e : CEnv} {k : Cont} {m : Mem} {lo : Block}

/-- The result of evaluating a simple l-value. -/
def LvRes (f : Function) (e : CEnv) (B : Block → Prop) (n : Block) (l : Expr) (b : Block)
    (ofs : Ptrofs) (bf : Bitfield) : Prop :=
  (b < n ∧ ¬ B b) ∨
    ∃ x ty, l = .Evar x ty ∧ isPromotable f x = true ∧ e.get x = some (b, ty) ∧
      ofs = Ptrofs.zero ∧ bf = .Full

theorem rvalue_ok (h : FrameInv ge f e k m lo) {a : Expr} {v : Val}
    (hev : EvalSimpleRvalue ge e m a v) :
    ExprOk (isPromotable f) (protS f e k) m.nextblock a → ValOk (protS f e k) m.nextblock v := by
  induction hev using EvalSimpleRvalue.rec
    (motive_1 := fun l b ofs bf _ => ExprOk (isPromotable f) (protS f e k) m.nextblock l →
      LvRes f e (protS f e k) m.nextblock l b ofs bf) with
  | esl_loc b ofs ty bf => rename_i hl; exact .inl hl
  | esl_var_local x ty b hx =>
      obtain ⟨hlt, hc⟩ := h.local_cases hx
      rcases hc with hc | hc
      · exact .inl ⟨hlt, hc⟩
      · exact .inr ⟨x, ty, rfl, hc, hx, rfl, rfl⟩
  | esl_var_global x ty b _ hs => exact .inl (h.symb hs)
  | esl_deref r ty b ofs _ ih => rename_i hr; exact .inl (valOk_ptr.1 (ih hr))
  | esl_field_struct r fld ty b ofs id co a delta bf _ _ _ _ ih =>
      rename_i hr; exact .inl (valOk_ptr.1 (ih hr))
  | esl_field_union r fld ty b ofs id co a delta bf _ _ _ _ ih =>
      rename_i hr; exact .inl (valOk_ptr.1 (ih hr))
  | esr_val v ty => intro hv; exact hv
  | esr_rvalof b ofs bf l ty v _ hty _ hderef ih =>
      intro hl
      refine derefLoc_ok h.mem (fun id b hb => h.symb hb) hderef ?_
      rcases ih hl with hc | ⟨x, ty', rfl, hp, hx, _, _⟩
      · exact .inl hc
      · subst hty; exact .inr (h.frame.ty x b _ hp hx)
  | esr_addrof b ofs l ty _ ih =>
      intro ⟨hao, hl⟩
      rcases ih hl with hc | ⟨x, ty', rfl, hp, _, _, _⟩
      · exact valOk_ptr.2 hc
      · simp only [AddrOk] at hao; rw [hp] at hao; cases hao
  | esr_unop op r ty v1 v _ hop ih => intro hr; exact unop_ok h.wf h.mem hop (ih hr)
  | esr_binop op r1 r2 ty v1 v2 v _ _ hop ih1 ih2 =>
      intro ⟨hr1, hr2⟩; exact binop_ok h.wf h.mem hop (ih1 hr1) (ih2 hr2)
  | esr_cast ty r v1 v _ hc ih => intro hr; exact cast_ok h.wf h.mem hc (ih hr)
  | esr_sizeof => intro _; exact valOk_vptrofs _
  | esr_alignof => intro _; exact valOk_vptrofs _

theorem lvalue_cases (h : FrameInv ge f e k m lo) {l : Expr} {b : Block} {ofs : Ptrofs}
    {bf : Bitfield} (hev : EvalSimpleLvalue ge e m l b ofs bf)
    (hl : ExprOk (isPromotable f) (protS f e k) m.nextblock l) :
    LvRes f e (protS f e k) m.nextblock l b ofs bf := by
  cases hev with
  | esl_loc => exact .inl hl
  | esl_var_local x ty b hx =>
      obtain ⟨hlt, hc⟩ := h.local_cases hx
      rcases hc with hc | hc
      · exact .inl ⟨hlt, hc⟩
      · exact .inr ⟨x, ty, rfl, hc, hx, rfl, rfl⟩
  | esl_var_global x ty b _ hs => exact .inl (h.symb hs)
  | esl_deref r ty b ofs hr => exact .inl (valOk_ptr.1 (rvalue_ok h hr hl))
  | esl_field_struct r fld ty b ofs id co a delta bf hr _ _ _ =>
      exact .inl (valOk_ptr.1 (rvalue_ok h hr hl))
  | esl_field_union r fld ty b ofs id co a delta bf hr _ _ _ =>
      exact .inl (valOk_ptr.1 (rvalue_ok h hr hl))

/-- The target block of a simple l-value is not protected by a frame below. -/
theorem LvRes.not_protK (h : FrameInv ge f e k m lo) {l : Expr} {b : Block} {ofs : Ptrofs}
    {bf : Bitfield} (hr : LvRes f e (protS f e k) m.nextblock l b ofs bf) : ¬ protK k b := by
  rcases hr with hc | ⟨x, ty, _, _, hx, _, _⟩
  · exact fun hb => hc.2 (.inr hb)
  · exact h.local_not_protK hx

/-- Reading through a simple l-value is a clean value. -/
theorem LvRes.deref_ok (h : FrameInv ge f e k m lo) {l : Expr} {b : Block} {ofs : Ptrofs}
    {bf : Bitfield} (hr : LvRes f e (protS f e k) m.nextblock l b ofs bf) {t : Trace} {v : Val}
    (hd : DerefLoc ge l.typeof m b ofs bf t v) : ValOk (protS f e k) m.nextblock v := by
  refine derefLoc_ok h.mem (fun id b hb => h.symb hb) hd ?_
  rcases hr with hc | ⟨x, ty, rfl, hp, hx, _, _⟩
  · exact .inl hc
  · exact .inr (h.frame.ty x b ty hp hx)

theorem evalSimpleList_ok (h : FrameInv ge f e k m lo) {rl : Exprlist} {tys : List CType}
    {vs : List Val} (hev : EvalSimpleList ge e m rl tys vs)
    (hl : ExprlistOk (isPromotable f) (protS f e k) m.nextblock rl) :
    ValsOk (protS f e k) m.nextblock vs := by
  induction hev with
  | esrl_nil => intro v hv; cases hv
  | esrl_cons r rl ty tyl v vh vl hr hc _ ih =>
      intro v' hv'
      rcases List.mem_cons.1 hv' with rfl | hv'
      · exact cast_ok h.wf h.mem hc (rvalue_ok h hr hl.1)
      · exact ih hl.2 v' hv'

end Simple

end LocalStore
end CsemDirect
end SafeCompCert
