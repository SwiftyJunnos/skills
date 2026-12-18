/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.WP.Array

/-!
# `CsemWP`: memory-resident locals (aggregates, address-taken scalars)

Track `csd-wp3` (plan M4b item 7).  Csem keeps every local in its own block.  The local store
(`LocalStore`) promotes the scalar locals whose address is never taken; the others (local arrays
and structures, scalars whose address is taken) are ordinary memory.  In the frame of a body
(`FrameAt`, `Loc`) every declaration has its block, a local block (`LBlock`, freeable on
`[0, sizeof ty)`); a memory-resident local has no known value (`none`), its contents are
described by the body's own predicates (`ArrayAt`, loads, `UndefAt`) on its block
`m₀.nextblock + idx f x`, whose address is computed by `lv_loc` / `ev_ref_` / `ev_addrof`.

* **Entry** (`wp_entry_locA`, `table_entry_locA`): any declarations (`entryCheck` only asks for
  scalar parameters); the variables' blocks are uninitialised (`UndefVars`: `UndefAt`, every load
  gives `Vundef`, `undefAt_load`), freeable on their whole size (`Loc.lblock`).
* **Loads and stores** through the local's address (`Evar` of an array / structure, `&x`,
  `a[i]`, `s.f`, `*p`): the evaluation lemmas of `WP/Eval.lean` and the store rule
  `wp_storev_at`, with the permission `Loc.validAccess_local` (in bounds and aligned); the frame
  after the store is `Loc.store_mem` (the local loses its known value) or `Loc.store_mem'` (it had
  none).  A scalar memory-resident local is assigned by name with the usual rules
  (`wp_set_loc_at`: it gets a known value again).  `int` arrays in local blocks:
  `arrayAt_snoc` (initialisation cell by cell), `writableAt_local` (an uninitialised buffer).
* **Passing `&local` to a callee** (`loc_modifies_mem`): a callee whose postcondition gives
  `UnchangedOn (¬ fp)` and keeps the permissions inside `fp` (`PermsGe fp`) may write the
  memory-resident locals of the caller; the caller's frame (blocks still freeable, known values)
  and its footprint (`W ∨ fp`) are kept.  The permission conjunct is what lets the caller free
  its frame at return: a trusted `Modifies fp` alone does not give it.
* **Address-taken parameters.**  A parameter starts with a known value (the argument,
  `entryVals`), also when its address is taken; that value must be forgotten (`Loc.forget`)
  before `loc_modifies_mem` with a footprint touching its block.  Real cases: miniz
  `tinfl_decompress_mem_to_mem` (`&src_buf_len`, `&out_buf_len`), `mz_uncompress`
  (`&source_len`), `mz_inflate`/`mz_deflate` (`&in_bytes`, `&out_bytes`).  A store through the
  pointer drops the value by itself (`Loc.store_mem`).
* **Permissions of the entry memory** (`PermsGe`, `Loc.pk_entry`, `pk_store`, `Loc.pk_call`,
  `Loc.pk_ret`): what a callee proves to give the `PermsGe fp` conjunct to its callers.
* **Return**: `wp_ret_loc` / `wp_skip_ret_loc` (`WP/Loc.lean`) free every block of the frame
  (`Mem.free_list` of `blocksOfEnv`), memory-resident locals included, and give
  `UnchangedOn (b < m₀.nextblock) m m'`: the caller's memory is unaffected by the frees; with
  `FrW` it is unchanged outside the footprint `W`.
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert LocalStore

variable {ge : CGenv} {f : Function} {e : CEnv} {m₀ : Mem} {W : Mem.LocPred} {m : Mem}
  {vs : List (Option Val)}

/-! ## Entry -/

/-- The variables (declarations after the parameters) are uninitialised. -/
def UndefVars (ge : CGenv) (f : Function) (nb : Block) (m : Mem) : Prop :=
  ∀ i (h : i < (decls f).length), f.fnParams.length ≤ i →
    UndefAt m (nb + i) (sizeof ge.genvCenv (decls f)[i].2)

/-- The local state at entry, for any declarations (scalar parameters). -/
theorem loc_entry' {args : List Val} {m₂ : Mem} (hent : Entry ge f m₀ args e m₂)
    (hwf : Mem.Wf m₀) (hchk : entryCheck ge.genvCenv f = true)
    (hlen : args.length = f.fnParams.length) : Loc ge f e m₀ W m₂ (entryVals f args) :=
  ⟨frame_entry' hent hchk hlen, Mem.unchangedOn_mono hent.fr (fun _ _ h _ => h.1), hwf,
    Nat.le_of_eq hent.next.symm, ⟨args, m₂, hent⟩⟩

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace} {k : Cont}

/-- **Function entry with memory-resident locals**: the local state (empty footprint) and the
uninitialised variables. -/
theorem wp_entry_locA {args : List Val}
    (hchk : entryCheck c.ge.genvCenv f = true) (hlen : args.length = f.fnParams.length)
    (hwf : Mem.Wf m₀)
    (hw : ∀ e m₂, Loc c.ge f e m₀ (fun _ _ => False) m₂ (entryVals f args) →
      UndefVars c.ge f m₀.nextblock m₂ → Wp c Q n t (.State f f.fnBody k e m₂)) :
    Wp c Q n t (.Callstate (.Internal f) args k m₀) := by
  intro hE hI
  obtain ⟨e, m₂, hent, hdet, hun⟩ := entry_det_undef (c := c) (k := k) hchk hlen hwf
  exact wp_det hdet (hw e m₂ (loc_entry' hent hwf hchk hlen) hun) hE hI

/-- **Function entry with memory-resident locals, in the table form** (`table_ok`). -/
theorem table_entry_locA {args : List Val}
    (hchk : entryCheck c.ge.genvCenv f = true) (hlen : args.length = f.fnParams.length)
    (hwf : Mem.Wf m₀)
    (hw : ∀ e m₂, Loc c.ge f e m₀ (fun _ _ => False) m₂ (entryVals f args) →
      UndefVars c.ge f m₀.nextblock m₂ → ∀ n, Wp c Q n E0 (.State f f.fnBody .Kstop e m₂)) :
    (∃ t' s', Cstrategy.Step c.S c.ge (.Callstate (.Internal f) args .Kstop m₀) t' s') ∧
      ∀ t' s', Cstrategy.Step c.S c.ge (.Callstate (.Internal f) args .Kstop m₀) t' s' →
        ∀ n, Wp c Q n t' s' := by
  obtain ⟨e, m₂, hent, hdet, hun⟩ := entry_det_undef (c := c) (k := .Kstop) hchk hlen hwf
  refine ⟨⟨_, _, hdet.1⟩, fun t' s' hs n => ?_⟩
  obtain ⟨rfl, rfl⟩ := hdet.2 t' s' hs
  exact hw e m₂ (loc_entry' hent hwf hchk hlen) hun n

/-! ## The block of a local -/

theorem Loc.local_pos (h : Loc ge f e m₀ W m vs) (j : Nat) : 1 ≤ m₀.nextblock + j := by
  have := h.wf₀.nextblockPos; bomega

theorem Loc.local_lt (h : Loc ge f e m₀ W m vs) {j : Nat} (hj : j < (decls f).length) :
    m₀.nextblock + j < m.nextblock := by
  have := h.next; bomega

/-- The block of declaration `j`: a local block of the size of its type. -/
theorem Loc.lblock (h : Loc ge f e m₀ W m vs) {j : Nat} (hj : j < (decls f).length) :
    LBlock m (m₀.nextblock + j) (sizeof ge.genvCenv (decls f)[j].2) :=
  frame_lblock' h.frame hj

/-- An access inside a local block, in bounds and aligned, is allowed (any permission). -/
theorem lblock_validAccess_at {b : Block} {sz : Int} (h : LBlock m b sz) {chunk : MemoryChunk}
    {o : Int} (h0 : 0 ≤ o) (h1 : o + chunk.size ≤ sz) (hal : zdivides chunk.align o = true)
    (p : Permission) : Mem.validAccess m chunk b o p = true := by
  simp only [Mem.validAccess, Bool.and_eq_true]
  exact ⟨(rangePerm_iff m b .Cur p o (o + chunk.size)).2 fun x hx1 hx2 =>
    perm_of_freeable (h.perm x (by omega) (by omega)), hal⟩

/-- **An access to a memory-resident local**, in bounds and aligned, is allowed. -/
theorem Loc.validAccess_local (h : Loc ge f e m₀ W m vs) {j : Nat} (hj : j < (decls f).length)
    {chunk : MemoryChunk} {o : Int} (h0 : 0 ≤ o)
    (h1 : o + chunk.size ≤ sizeof ge.genvCenv (decls f)[j].2)
    (hal : zdivides chunk.align o = true) (p : Permission) :
    Mem.validAccess m chunk (m₀.nextblock + j) o p = true :=
  lblock_validAccess_at (h.lblock hj) h0 h1 hal p

/-- `n` writable `int` cells at the start of a local block of at least `4 n` bytes (an
uninitialised local buffer passed as an output array). -/
theorem writableAt_lblock {b : Block} {sz : Int} (h : LBlock m b sz) {n : Nat}
    (hn : 4 * (n : Int) ≤ sz) : WritableAt m b 0 n := by
  intro i hi
  refine lblock_validAccess_at h (by omega) (by simp only [MemoryChunk.size]; omega) ?_ _
  simp only [MemoryChunk.align, zdivides, Int.zero_add, zmod]
  simp [Int.fmod_eq_emod_of_nonneg _ (show (0 : Int) ≤ 4 by omega)]

/-! ## Stores into memory-resident locals -/

/-- **A store into the block of a local** (any chunk, any offset): the local state is kept, the
local has no known value any more. -/
theorem Loc.store_mem (h : Loc ge f e m₀ W m vs) {j : Nat} {chunk : MemoryChunk} {o : Int}
    {v : Val} {m' : Mem} (hs : Mem.store chunk m (m₀.nextblock + j) o v = some m') :
    Loc ge f e m₀ W m' (vs.set j none) :=
  ⟨frame_store_mem h.frame hs (h.local_pos j), frw_store h.fr hs (by bomega), h.wf₀,
    by rw [Mem.nextblock_store hs]; exact h.next, h.ent⟩

/-- Forgetting the known value of declaration `j`, e.g. a parameter whose address is taken,
before a callee that receives that address (`loc_modifies_mem` requires `none`). -/
theorem Loc.forget (h : Loc ge f e m₀ W m vs) (j : Nat) : Loc ge f e m₀ W m (vs.set j none) :=
  ⟨frame_forget h.frame j, h.fr, h.wf₀, h.next, h.ent⟩

/-- `Loc.store_mem` for a local without known value. -/
theorem Loc.store_mem' (h : Loc ge f e m₀ W m vs) {j : Nat} {chunk : MemoryChunk} {o : Int}
    {v : Val} {m' : Mem} (hs : Mem.store chunk m (m₀.nextblock + j) o v = some m')
    (hj : vs[j]? = some none) : Loc ge f e m₀ W m' vs := by
  have := h.store_mem hs
  rwa [list_set_of_getElem? hj] at this

/-! ## Calls that write memory-resident locals of the caller -/

/-- The permissions inside `P` do not decrease from `m` to `m'` (every permission held in `m` is
held in `m'`).  Not the trusted `SafeCsharpminorPermsFrame.PermsKept`: that one states equal
permissions on the locations of the blocks valid in
`m` and a monotone `nextblock`. -/
def PermsGe (P : Mem.LocPred) (m m' : Mem) : Prop :=
  ∀ b o k p, P b o → Mem.perm m b o k p = true → Mem.perm m' b o k p = true

theorem PermsGe.refl (P : Mem.LocPred) (m : Mem) : PermsGe P m m := fun _ _ _ _ _ h => h

theorem PermsGe.mono {P P' : Mem.LocPred} {m m' : Mem} (h : PermsGe P m m')
    (hP : ∀ b o, P' b o → P b o) : PermsGe P' m m' :=
  fun b o k p hb hp => h b o k p (hP b o hb) hp

theorem PermsGe.trans {P : Mem.LocPred} {m₁ m₂ m₃ : Mem} (h₁ : PermsGe P m₁ m₂)
    (h₂ : PermsGe P m₂ m₃) : PermsGe P m₁ m₃ :=
  fun b o k p hb hp => h₂ b o k p hb (h₁ b o k p hb hp)

theorem pk_store {P : Mem.LocPred} {m₁ m m' : Mem} (h : PermsGe P m₁ m) {chunk : MemoryChunk}
    {b : Block} {o : Int} {v : Val} (hs : Mem.store chunk m b o v = some m') :
    PermsGe P m₁ m' :=
  fun b' o' k p hb hp => by rw [Mem.perm_store hs]; exact h b' o' k p hb hp

/-- **The local state after a call whose callee modified the locations `fp`, possibly in the
caller's memory-resident locals** (`&local` passed to the callee): the callee left everything
outside `fp` unchanged and kept the permissions inside `fp`; `fp` meets the frame only in
blocks of locals without known value.  The frame (blocks still freeable, known values) is kept,
the footprint grows by `fp`. -/
theorem loc_modifies_mem (h : Loc ge f e m₀ W m vs) {fp : Mem.LocPred} {m' : Mem}
    (hu : Mem.UnchangedOn (fun b o => ¬ fp b o) m m') (hpk : PermsGe fp m m')
    (hfp : ∀ i, i < (decls f).length → ∀ o, fp (m₀.nextblock + i) o → vs[i]? = some none) :
    Loc ge f e m₀ (fun b o => W b o ∨ fp b o) m' vs := by
  refine ⟨⟨h.frame.len, fun i hi => ?_⟩,
    Mem.unchangedOn_trans (Mem.unchangedOn_mono h.fr fun _ _ hP _ => ⟨hP.1, fun hw => hP.2 (.inl hw)⟩)
      (Mem.unchangedOn_mono hu fun _ _ hP _ hf => hP.2 (.inr hf)),
    h.wf₀, Nat.le_trans h.next hu.nextblock, h.ent⟩
  obtain ⟨hbk, hl⟩ := h.frame.blk i hi
  have hv : Mem.validBlock m (m₀.nextblock + i) = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact h.local_lt hi
  refine ⟨⟨hbk.pos, fun o h1 h2 => ?_⟩, fun w hw => ?_⟩
  · by_cases hf : fp (m₀.nextblock + i) o
    · exact hpk _ _ _ _ hf (hbk.perm o h1 h2)
    · rw [← hu.perm _ o .Cur .Freeable hf hv]; exact hbk.perm o h1 h2
  · obtain ⟨chunk, hc, hl'⟩ := hl w hw
    refine ⟨chunk, hc, load_unchanged hu hv (fun o _ _ hf => ?_) hl'⟩
    rw [hfp i hi o hf] at hw; cases hw

/-! ## Permissions of the entry memory -/

/-- Outside the footprint, the permissions of the caller's memory are kept. -/
theorem Loc.pk_out (h : Loc ge f e m₀ W m vs) : PermsGe (fun b o => ¬ W b o) m₀ m :=
  fun b o k p hW hp => by
    rw [← h.perm (lt_of_perm h.wf₀ hp) hW]; exact hp

/-- At entry (empty footprint), every permission of the caller's memory is kept. -/
theorem Loc.pk_entry (h : Loc ge f e m₀ (fun _ _ => False) m vs) :
    PermsGe (fun _ _ => True) m₀ m :=
  h.pk_out.mono fun _ _ _ h => h

/-- After a call that left the memory unchanged outside `fp` and kept the permissions inside
`fp`, the permissions of the caller's memory are still kept. -/
theorem Loc.pk_call (h : Loc ge f e m₀ W m vs) (hpk : PermsGe (fun _ _ => True) m₀ m)
    {fp : Mem.LocPred} {m' : Mem} (hu : Mem.UnchangedOn (fun b o => ¬ fp b o) m m')
    (hfp : PermsGe fp m m') : PermsGe (fun _ _ => True) m₀ m' := by
  intro b o k p _ hp
  have hp' := hpk b o k p trivial hp
  by_cases hf : fp b o
  · exact hfp b o k p hf hp'
  · have hb : b < m₀.nextblock := lt_of_perm h.wf₀ hp
    have hv : Mem.validBlock m b = true := by
      simp only [Mem.validBlock, decide_eq_true_eq]; have := h.next; bomega
    rw [← hu.perm b o k p hf hv]; exact hp'

/-- At return (the frame freed, the caller's blocks unchanged), the permissions of the caller's
memory are still kept. -/
theorem Loc.pk_ret (h : Loc ge f e m₀ W m vs) (hpk : PermsGe (fun _ _ => True) m₀ m)
    {m' : Mem} (hu : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m') :
    PermsGe (fun _ _ => True) m₀ m' := by
  intro b o k p _ hp
  have hb : b < m₀.nextblock := lt_of_perm h.wf₀ hp
  have hv : Mem.validBlock m b = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; have := h.next; bomega
  rw [← hu.perm b o k p hb hv]; exact hpk b o k p trivial hp

/-- An access allowed in `m` stays allowed in `m'` if the permissions of its cells are kept. -/
theorem validAccess_pk {P : Mem.LocPred} {m m' : Mem} (h : PermsGe P m m') {chunk : MemoryChunk}
    {b : Block} {o : Int} {p : Permission} (hP : ∀ o', o ≤ o' → o' < o + chunk.size → P b o')
    (hva : Mem.validAccess m chunk b o p = true) : Mem.validAccess m' chunk b o p = true := by
  simp only [Mem.validAccess, Bool.and_eq_true] at hva ⊢
  exact ⟨(rangePerm_iff m' b .Cur p _ _).2 fun x h1 h2 =>
    h b x .Cur p (hP x h1 h2) ((rangePerm_iff m b .Cur p _ _).1 hva.1 x h1 h2), hva.2⟩

/-- `n` writable cells stay writable if their permissions are kept. -/
theorem writableAt_pk {P : Mem.LocPred} {m m' : Mem} (h : PermsGe P m m') {b : Block} {o : Int}
    {n : Nat} (hP : ∀ o', o ≤ o' → o' < o + 4 * n → P b o') (hw : WritableAt m b o n) :
    WritableAt m' b o n :=
  fun i hi => validAccess_pk h (fun o' h1 h2 => hP o' (by omega)
    (by simp only [MemoryChunk.size] at h2; omega)) (hw i hi)

/-- **A callee wrote the cell right after an `int` array** (e.g. an output buffer filled cell by
cell by a helper): the array is extended, provided the callee changed nothing else and kept the
permissions of the cell. -/
theorem arrayAt_extend {m m' : Mem} {b : Block} {o : Int} {l : List Int} {z : Int}
    (h : ArrayAt m b o l) (hv : Mem.validBlock m b = true)
    (hw : Mem.validAccess m .Mint32 b (o + 4 * l.length) .Writable = true)
    (hu : Mem.UnchangedOn (fun b' o' => ¬ locRange b (o + 4 * l.length) (o + 4 * l.length + 4) b' o')
      m m')
    (hpk : PermsGe (locRange b (o + 4 * l.length) (o + 4 * l.length + 4)) m m')
    (hl : Mem.load .Mint32 m' b (o + 4 * l.length) = some (.Vint (Wrd.repr 32 z))) (hz : IsInt z) :
    ArrayAt m' b o (l ++ [z]) := by
  have hA' := arrayAt_unchanged h hu hv fun x _ h2 hc => by
    simp only [locRange] at hc; omega
  refine ⟨fun x hx => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.ints x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact hz
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hil : i < l.length
    · rw [List.getElem_append_left hil]; exact hA'.load i hil
    · have : i = l.length := by omega
      subst this
      rw [List.getElem_append_right (Nat.le_refl _)]
      simpa using hl
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hil : i < l.length
    · exact hA'.writable i hil
    · have : i = l.length := by omega
      subst this
      exact validAccess_pk hpk (fun o' h1 h2 => ⟨rfl, h1, by simp only [MemoryChunk.size] at h2; omega⟩) hw

/-! ## `int` arrays in local blocks -/

/-- A store that succeeds was allowed to write: `Mem.store` returns `none` exactly when the
write-access test fails.  Stated as an implication over an arbitrary result. -/
theorem store_validAccess {chunk : MemoryChunk} {m : Mem} {b : Block} {o : Int} {v : Val} :
    ∀ {r : Mem}, Mem.store chunk m b o v = some r → Mem.validAccess m chunk b o .Writable := by
  intro r hr
  cases hva : Mem.validAccess m chunk b o .Writable with
  | true => rfl
  | false => simp [Mem.store, hva] at hr

/-- **Initialising an `int` array cell by cell**: a store of an `int` right after the cells of
`l` extends the array. -/
theorem arrayAt_snoc {m m' : Mem} {b : Block} {o ofs : Int} {l : List Int} {z : Int}
    (h : ArrayAt m b o l) (hz : IsInt z) (hpos : 1 ≤ b)
    (hs : Mem.store .Mint32 m b ofs (.Vint (Wrd.repr 32 z)) = some m')
    (hofs : ofs = o + 4 * l.length) : ArrayAt m' b o (l ++ [z]) := by
  subst hofs
  refine ⟨fun x hx => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.ints x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact hz
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hil : i < l.length
    · rw [List.getElem_append_left hil]
      exact Mem.load_store_other hpos hs (h.load i hil)
        (.inr (by simp only [MemoryChunk.size]; omega))
    · have : i = l.length := by omega
      subst this
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact Mem.load_store_same hpos hs
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hil : i < l.length
    · exact validAccess_store hs (h.writable i hil)
    · have : i = l.length := by omega
      subst this
      exact validAccess_store hs (store_validAccess hs)

/-- An uninitialised `int` buffer in a local block of at least `4 n` bytes. -/
theorem Loc.writableAt_local (h : Loc ge f e m₀ W m vs) {j : Nat} (hj : j < (decls f).length)
    {n : Nat} (hn : 4 * (n : Int) ≤ sizeof ge.genvCenv (decls f)[j].2) :
    WritableAt m (m₀.nextblock + j) 0 n :=
  writableAt_lblock (h.lblock hj) hn

end WP
end CsemDirect
end SafeCompCert
