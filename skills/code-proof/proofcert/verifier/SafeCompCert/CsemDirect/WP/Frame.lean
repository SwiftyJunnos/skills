/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.WP.Eval
import SafeCompCert.CsemDirect.WP.Entry

/-!
# `CsemWP`, part 10: the frame of a function as a list of values

After the entry of `f` from memory `m₀` (`Entry`), the `i`-th declaration lives in block
`nb + i` (`nb = m₀.nextblock`).  `FrameAt ge f m nb vs` describes the frame in the current memory
`m`, with one optional value per declaration (`vs[i] = some v`: the block holds `v`; `none`:
nothing known, e.g. not yet initialised):

* `frame_entry`: the frame at entry (the parameters hold the arguments);
* `frame_load`: a known value is what the block loads;
* `frame_store`: a store into the block of declaration `j` updates `vs[j]` and keeps the other
  entries (blocks are distinct);
* `frame_store_out`, `frame_unchanged`: stores outside the frame and memory changes that leave
  the frame's blocks unchanged keep the frame (the latter is what the local-store frame of
  callees and of stores through pointers provides, `WP/Rules.lean`, `WP/Call.lean`);
* `frame_free`: at return, `free_list` of the frame succeeds and leaves the caller's memory
  unchanged.

Every declaration has its block, a local block (`LBlock`) of the size of its type; a known
value (`some v`) is only recorded for a scalar declaration (by-value access, block of the chunk's
size: `declChunk`).  Memory-resident locals (aggregates, scalars whose address is taken) have the
entry `none`: their contents are described by the body's own memory predicates (track `csd-wp3`,
`WP/LocalMem.lean`), and a store into their block at any offset keeps the frame
(`frame_store_mem`).  A parameter whose address is taken starts with a known value (the argument):
it must be forgotten (`frame_forget`, `Loc.forget`) before a callee that receives its address
(`loc_modifies_mem`).
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert

/-- The chunk of a scalar declaration (by value, block of the chunk's size). -/
def declChunk (ce : CompositeEnv) (ty : CType) : Option MemoryChunk :=
  match accessMode ty with
  | .By_value chunk => if sizeof ce ty = chunk.size then some chunk else none
  | _ => none

/-- The declarations of `f`. -/
abbrev decls (f : Function) : List (Ident × CType) := f.fnParams ++ f.fnVars

/-- The frame of `f` in memory `m`, blocks from `nb`, known values `vs`. -/
structure FrameAt (ge : CGenv) (f : Function) (m : Mem) (nb : Block) (vs : List (Option Val)) :
    Prop where
  len : vs.length = (decls f).length
  /-- every declaration's block is a local block of the size of its type; a known value is
  that of a scalar declaration, loaded from its block -/
  blk : ∀ i (h : i < (decls f).length), LBlock m (nb + i) (sizeof ge.genvCenv (decls f)[i].2) ∧
    ∀ v, vs[i]? = some (some v) → ∃ chunk, declChunk ge.genvCenv (decls f)[i].2 = some chunk ∧
      Mem.load chunk m (nb + i) 0 = some v

variable {ge : CGenv} {f : Function} {m : Mem} {nb : Block} {vs : List (Option Val)}

theorem declChunk_size {ce : CompositeEnv} {ty : CType} {chunk : MemoryChunk}
    (h : declChunk ce ty = some chunk) : sizeof ce ty = chunk.size ∧ accessMode ty = .By_value chunk := by
  unfold declChunk at h
  split at h
  · rename_i ch hacc
    split at h
    · rename_i hs; cases h; exact ⟨hs, hacc⟩
    · cases h
  · cases h

theorem frame_load (h : FrameAt ge f m nb vs) {j : Nat} {chunk : MemoryChunk} {v : Val}
    (hj : j < (decls f).length) (hc : declChunk ge.genvCenv (decls f)[j].2 = some chunk)
    (hv : vs[j]? = some (some v)) : Mem.load chunk m (nb + j) 0 = some v := by
  obtain ⟨chunk', hc', hl⟩ := (h.blk j hj).2 v hv
  rw [hc] at hc'; cases hc'
  exact hl

/-- The block of declaration `j`, of the size of its type. -/
theorem frame_lblock' (h : FrameAt ge f m nb vs) {j : Nat} (hj : j < (decls f).length) :
    LBlock m (nb + j) (sizeof ge.genvCenv (decls f)[j].2) :=
  (h.blk j hj).1

theorem frame_lblock (h : FrameAt ge f m nb vs) {j : Nat} {chunk : MemoryChunk}
    (hj : j < (decls f).length) (hc : declChunk ge.genvCenv (decls f)[j].2 = some chunk) :
    LBlock m (nb + j) chunk.size := by
  have := frame_lblock' h hj
  rwa [(declChunk_size hc).1] at this

theorem frame_store_exists (h : FrameAt ge f m nb vs) {j : Nat} {chunk : MemoryChunk}
    (hj : j < (decls f).length) (hc : declChunk ge.genvCenv (decls f)[j].2 = some chunk)
    (v : Val) : ∃ m', Mem.store chunk m (nb + j) 0 v = some m' :=
  lblock_store_exists (frame_lblock h hj hc) v

/-- A store into the block of declaration `j`. -/
theorem frame_store (h : FrameAt ge f m nb vs) {j : Nat} {chunk : MemoryChunk} {v : Val}
    {m' : Mem} (hj : j < (decls f).length) (hc : declChunk ge.genvCenv (decls f)[j].2 = some chunk)
    (hs : Mem.store chunk m (nb + j) 0 v = some m') :
    FrameAt ge f m' nb (vs.set j (some (Val.loadResult chunk v))) := by
  have hbj := frame_lblock h hj hc
  refine ⟨by simp [h.len], fun i hi => ?_⟩
  obtain ⟨hb, hl⟩ := h.blk i hi
  refine ⟨lblock_store hs hb, fun w hw => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [List.getElem?_set_self (by rw [h.len]; exact hi)] at hw
    cases hw
    exact ⟨chunk, hc, lblock_load_store hbj hs⟩
  · rw [List.getElem?_set_ne (Ne.symm hij)] at hw
    obtain ⟨chunk', hc', hl'⟩ := hl w hw
    exact ⟨chunk', hc', load_store_ne hs hbj.pos (by bomega) hl'⟩

/-- A local block survives a memory change that leaves it unchanged (valid or not: the
permissions of a block of a well-formed memory make it valid). -/
theorem lblock_unchanged_wf {P : Mem.LocPred} {m' : Mem} {b : Block} {sz : Int}
    (hu : Mem.UnchangedOn P m m') (hwf : Mem.Wf m) (h : LBlock m b sz)
    (hP : ∀ o, 0 ≤ o → o < sz → P b o) : LBlock m' b sz := by
  refine ⟨h.pos, fun o h1 h2 => ?_⟩
  have hp := h.perm o h1 h2
  have hv : Mem.validBlock m b = true := by
    cases hv : Mem.validBlock m b
    · have := hwf.nextblockNoAccess b o .Cur hv
      simp [Mem.perm, permOrder', this] at hp
    · rfl
  rw [← hu.perm b o .Cur .Freeable (hP o h1 h2) hv]; exact hp

/-- A memory change that leaves the frame's blocks unchanged (on the valid blocks). -/
theorem frame_unchanged (h : FrameAt ge f m nb vs) {P : Mem.LocPred} {m' : Mem}
    (hu : Mem.UnchangedOn P m m') (hwf : Mem.Wf m)
    (hP : ∀ i, i < (decls f).length → ∀ o, P (nb + i) o) : FrameAt ge f m' nb vs := by
  refine ⟨h.len, fun i hi => ?_⟩
  obtain ⟨hbk, hl⟩ := h.blk i hi
  refine ⟨lblock_unchanged_wf hu hwf hbk (fun o _ _ => hP i hi o), fun w hw => ?_⟩
  obtain ⟨chunk, hc, hl'⟩ := hl w hw
  exact ⟨chunk, hc, load_unchanged hu (valid_of_load hwf hl') (fun o _ _ => hP i hi o) hl'⟩

/-- A store outside the frame. -/
theorem frame_store_out (h : FrameAt ge f m nb vs) (hwf : Mem.Wf m) {chunk : MemoryChunk}
    {b : Block} {ofs : Int} {v : Val} {m' : Mem} (hs : Mem.store chunk m b ofs v = some m')
    (hb : b < nb ∨ nb + (decls f).length ≤ b) : FrameAt ge f m' nb vs :=
  frame_unchanged h (LocalStore.store_unchanged (P := fun b' => b' ≠ b) hs (by simp)) hwf
    (fun i hi _ => by bomega)

/-- Forgetting a known value. -/
theorem frame_forget (h : FrameAt ge f m nb vs) (j : Nat) :
    FrameAt ge f m nb (vs.set j none) := by
  refine ⟨by simp [h.len], fun i hi => ?_⟩
  obtain ⟨hbk, hl⟩ := h.blk i hi
  refine ⟨hbk, fun w hw => ?_⟩
  by_cases hij : i = j
  · subst hij; rw [List.getElem?_set_self (by rw [h.len]; exact hi)] at hw; cases hw
  · rw [List.getElem?_set_ne (Ne.symm hij)] at hw; exact hl w hw

/-- **A store into the block of a memory-resident local** `j` (any chunk, any offset: a cell
of a local array or structure, or a scalar local written through its address): the frame is
kept, with no known value for `j`. -/
theorem frame_store_mem (h : FrameAt ge f m nb vs) {j : Nat} {chunk : MemoryChunk} {o : Int}
    {v : Val} {m' : Mem} (hs : Mem.store chunk m (nb + j) o v = some m') (hpos : 1 ≤ nb + j) :
    FrameAt ge f m' nb (vs.set j none) := by
  refine ⟨by simp [h.len], fun i hi => ?_⟩
  obtain ⟨hbk, hl⟩ := h.blk i hi
  refine ⟨lblock_store hs hbk, fun w hw => ?_⟩
  by_cases hij : i = j
  · subst hij; rw [List.getElem?_set_self (by rw [h.len]; exact hi)] at hw; cases hw
  · rw [List.getElem?_set_ne (Ne.symm hij)] at hw
    obtain ⟨chunk', hc', hl'⟩ := hl w hw
    exact ⟨chunk', hc', load_store_ne hs hpos (by bomega) hl'⟩

theorem list_set_of_getElem? {α : Type} {l : List α} {j : Nat} {x : α} (h : l[j]? = some x) :
    l.set j x = l := by
  apply List.ext_getElem?
  intro i
  by_cases hij : i = j
  · subst hij; rw [h, List.getElem?_set_self (by
      cases hl : l[i]? with
      | none => rw [hl] at h; cases h
      | some _ => exact (List.getElem?_eq_some_iff.1 hl).1)]
  · rw [List.getElem?_set_ne (Ne.symm hij)]

/-- `frame_store_mem` when `j` has no known value. -/
theorem frame_store_mem' (h : FrameAt ge f m nb vs) {j : Nat} {chunk : MemoryChunk} {o : Int}
    {v : Val} {m' : Mem} (hs : Mem.store chunk m (nb + j) o v = some m') (hpos : 1 ≤ nb + j)
    (hj : vs[j]? = some none) : FrameAt ge f m' nb vs := by
  have := frame_store_mem h hs hpos
  rwa [list_set_of_getElem? hj] at this

/-! ## Entry and return -/

/-- The value stored by `bind_parameters` for an argument of a declared type. -/
def argVal (ty : CType) (v : Val) : Option Val :=
  match accessMode ty with
  | .By_value chunk => some (Val.loadResult chunk v)
  | _ => none

/-- The known values at entry: the parameters hold the arguments, the other locals nothing. -/
def entryVals (f : Function) (args : List Val) : List (Option Val) :=
  (f.fnParams.zip args).map (fun p => argVal p.1.2 p.2) ++ f.fnVars.map (fun _ => none)

/-- The boolean check that every declaration is a scalar (`declChunk`). -/
def frameCheck (ce : CompositeEnv) (f : Function) : Bool :=
  (decls f).all fun d => (declChunk ce d.2).isSome

/-- The frame at entry, for parameters of scalar types (`declChunk`); the other declarations
(scalars or aggregates) have no known value. -/
theorem frame_entry_of {f : Function} {m₀ : Mem} {args : List Val} {e : CEnv} {m₂ : Mem}
    (hent : Entry ge f m₀ args e m₂)
    (hpar : ∀ p ∈ f.fnParams, (declChunk ge.genvCenv p.2).isSome = true)
    (hlen : args.length = f.fnParams.length) :
    FrameAt ge f m₂ m₀.nextblock (entryVals f args) := by
  refine ⟨by simp [entryVals, decls, hlen], fun i hi => ⟨hent.blocks i hi, fun v hv => ?_⟩⟩
  simp only [entryVals] at hv
  by_cases hip : i < f.fnParams.length
  · have hz : i < (f.fnParams.zip args).length := by simp [hlen, hip]
    rw [List.getElem?_append_left (by simpa using hz)] at hv
    simp only [List.getElem?_map] at hv
    have hia : i < args.length := by omega
    rw [(List.getElem?_zip_eq_some (z := (f.fnParams[i], args[i]))).2
      ⟨List.getElem?_eq_getElem hip, List.getElem?_eq_getElem hia⟩] at hv
    have hd : (decls f)[i] = f.fnParams[i] := List.getElem_append_left hip
    obtain ⟨chunk, hc⟩ := Option.isSome_iff_exists.1 (hpar _ (List.getElem_mem hip))
    obtain ⟨_, hacc⟩ := declChunk_size hc
    simp only [Option.map, Option.some.injEq, argVal, hacc] at hv
    cases hv
    exact ⟨chunk, hd ▸ hc, hent.params i hip hia chunk hacc⟩
  · rw [List.getElem?_append_right (by simp [hlen]; omega)] at hv
    simp at hv

theorem frame_entry {f : Function} {m₀ : Mem} {args : List Val} {e : CEnv} {m₂ : Mem}
    (hent : Entry ge f m₀ args e m₂) (hchk : frameCheck ge.genvCenv f = true)
    (hlen : args.length = f.fnParams.length) :
    FrameAt ge f m₂ m₀.nextblock (entryVals f args) := by
  simp only [frameCheck, decls, List.all_eq_true] at hchk
  exact frame_entry_of hent (fun p hp => hchk p (List.mem_append_left _ hp)) hlen

/-- A scalar parameter type (`scalarParamB`, checked by `entryCheck`) has a chunk. -/
theorem declChunk_of_scalarParamB {ce : CompositeEnv} {ty : CType} (h : scalarParamB ce ty = true) :
    (declChunk ce ty).isSome = true := by
  obtain ⟨chunk, hacc, -, hsz⟩ := scalarParam_of h
  simp [declChunk, hacc, hsz]

/-- **The frame at entry, for any declarations** (scalars, aggregates, address-taken locals):
the parameters are scalars by `entryCheck`; every declaration has its block (`LBlock` of the
size of its type), the parameters hold the arguments, the variables have no known value. -/
theorem frame_entry' {f : Function} {m₀ : Mem} {args : List Val} {e : CEnv} {m₂ : Mem}
    (hent : Entry ge f m₀ args e m₂) (hchk : entryCheck ge.genvCenv f = true)
    (hlen : args.length = f.fnParams.length) :
    FrameAt ge f m₂ m₀.nextblock (entryVals f args) := by
  simp only [entryCheck, Bool.and_eq_true, List.all_eq_true] at hchk
  exact frame_entry_of hent (fun p hp => declChunk_of_scalarParamB (hchk.2 p hp)) hlen

theorem frame_free {f : Function} {m₀ : Mem} {args : List Val} {e : CEnv} {m₂ m' : Mem}
    (hent : Entry ge f m₀ args e m₂) (h : FrameAt ge f m' m₀.nextblock vs) :
    ∃ m'', Mem.freeList m' (blocksOfEnv ge e) = some m'' ∧
      Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m' m'' :=
  hent.free fun i hi => (h.blk i hi).1

/-! ## Reading and writing locals of the frame -/

/-- Reading a local of the frame whose value is known. -/
theorem ev_frame {e : CEnv} (h : FrameAt ge f m nb vs) {x : Ident} {ty : CType} {j : Nat}
    {chunk : MemoryChunk} {v : Val} (hx : e.get x = some (nb + j, ty))
    (hj : j < (decls f).length) (hty : (decls f)[j].2 = ty)
    (hc : declChunk ge.genvCenv ty = some chunk) (hvol : typeIsVolatile ty = false)
    (hv : vs[j]? = some (some v)) :
    Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar x ty) ty) v :=
  ev_local hx (declChunk_size hc).2 hvol (frame_load h hj (hty ▸ hc) hv)

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace} {k : Cont} {e : CEnv}

/-- **Assignment to a local of the frame** (a promoted local): the frame is updated, the other
protected blocks are unchanged. -/
theorem wp_set_local_at {a : Expr} {C : Expr → Expr} {x : Ident} {r : Expr} {ty tyx : CType}
    {j : Nat} {chunk : MemoryChunk} {v v1 : Val}
    (hf : Exec.findRedex .RV a = some (C, .Eassign (.Evar x tyx) r ty))
    (hfr : FrameAt c.ge f m nb vs) (hx : e.get x = some (nb + j, tyx))
    (hj : j < (decls f).length) (htj : (decls f)[j].2 = tyx)
    (hc : declChunk c.ge.genvCenv tyx = some chunk) (hvol : typeIsVolatile tyx = false)
    (hr : Cstrategy.EvalSimpleRvalue c.ge e m r v) (hcast : semCast v r.typeof tyx m = some v1)
    (hty : ty = tyx)
    (hw : ∀ m', FrameAt c.ge f m' nb (vs.set j (some (Val.loadResult chunk v1))) →
      Mem.store chunk m (nb + j) 0 v1 = some m' →
      Mem.UnchangedOn (fun b _ => LocalStore.protS f e k b ∧ b ≠ nb + j) m m' →
      Wp c Q n t (.ExprState f (C (.Eval v1 ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) := by
  obtain ⟨m', hs⟩ := frame_store_exists hfr hj (htj ▸ hc) v1
  exact wp_assign_local_at hf hx (declChunk_size hc).2 hvol hr hcast hs hty
    (hw m' (frame_store hfr hj (htj ▸ hc) hs) hs)

/-- **`x++` / `x--` on a local of the frame** whose value is known. -/
theorem wp_postincr_local_at {a : Expr} {C : Expr → Expr} {id : IncrOrDecr} {x : Ident}
    {ty : CType} {j : Nat} {chunk : MemoryChunk} {v1 v2 v3 : Val}
    (hf : Exec.findRedex .RV a = some (C, .Epostincr id (.Evar x ty) ty))
    (hfr : FrameAt c.ge f m nb vs) (hx : e.get x = some (nb + j, ty))
    (hj : j < (decls f).length) (htj : (decls f)[j].2 = ty)
    (hc : declChunk c.ge.genvCenv ty = some chunk) (hvol : typeIsVolatile ty = false)
    (hv : vs[j]? = some (some v1))
    (hi : semIncrdecr c.ge.genvCenv id v1 ty m = some v2)
    (hcast : semCast v2 (incrdecrType ty) ty m = some v3)
    (hw : ∀ m', FrameAt c.ge f m' nb (vs.set j (some (Val.loadResult chunk v3))) →
      Mem.store chunk m (nb + j) 0 v3 = some m' →
      Mem.UnchangedOn (fun b _ => LocalStore.protS f e k b ∧ b ≠ nb + j) m m' →
      Wp c Q n t (.ExprState f (C (.Eval v1 ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) := by
  obtain ⟨m', hs⟩ := frame_store_exists hfr hj (htj ▸ hc) v3
  obtain ⟨hsz, hacc⟩ := declChunk_size hc
  have hd : DerefLoc c.ge ty m (nb + j) Ptrofs.zero .Full E0 v1 :=
    .deref_loc_value chunk v1 hacc hvol (frame_load hfr hj (htj ▸ hc) hv)
  have ha : AssignLoc c.ge ty m (nb + j) Ptrofs.zero .Full v3 E0 m' v3 :=
    .assign_loc_value v3 chunk m' hacc hvol (by show Mem.store chunk m _ (Ptrofs.unsigned Ptrofs.zero) v3 = _; exact hs)
  obtain ⟨hC, rfl⟩ := findRedex_ctx hf
  have hdet := det_postincr (S := c.S) (f := f) (k := k) hC (lv_local hx) hd hi hcast ha hvol rfl
  refine wp_step fun hI => ⟨⟨E0, _, hdet.1⟩, fun t' s' hs' => ?_⟩
  obtain ⟨rfl, rfl⟩ := hdet.2 t' s' hs'
  rw [append_E0]
  obtain ⟨lo, hfi, hok⟩ := hI
  have hok' := LocalStore.exprOk_lctx_inner hC hok
  -- the stored value is clean (it is computed from a clean value)
  have hv1 : LocalStore.ValOk (LocalStore.protS f e k) m.nextblock v1 :=
    LocalStore.LvRes.deref_ok hfi (LocalStore.lvalue_cases hfi (lv_local hx) hok') hd
  have hv2 := LocalStore.incrdecr_ok hfi.wf hfi.mem hi hv1
  have hv3 := LocalStore.cast_ok hfi.wf hfi.mem hcast hv2
  exact hw m' (frame_store hfr hj (htj ▸ hc) hs) hs (LocalStore.assign_promoted_frame hfi ha hv3)

/-- **Compound assignment `x op= r` on a local of the frame** whose value is known (review
`csd-wp-review2`, S1; adapted from its scratch `AdlerRules.lean`). -/
theorem wp_assignop_local_at {a : Expr} {C : Expr → Expr} {op : BinaryOperation} {x : Ident}
    {r : Expr} {tyres ty : CType} {j : Nat} {chunk : MemoryChunk} {v1 v2 v3 v4 : Val}
    (hf : Exec.findRedex .RV a = some (C, .Eassignop op (.Evar x ty) r tyres ty))
    (hfr : FrameAt c.ge f m nb vs) (hx : e.get x = some (nb + j, ty))
    (hj : j < (decls f).length) (htj : (decls f)[j].2 = ty)
    (hc : declChunk c.ge.genvCenv ty = some chunk) (hvol : typeIsVolatile ty = false)
    (hv : vs[j]? = some (some v1))
    (hr : Cstrategy.EvalSimpleRvalue c.ge e m r v2)
    (hop : semBinaryOperation c.ge.genvCenv op v1 ty v2 r.typeof m = some v3)
    (hcast : semCast v3 tyres ty m = some v4)
    (hw : ∀ m', FrameAt c.ge f m' nb (vs.set j (some (Val.loadResult chunk v4))) →
      Mem.store chunk m (nb + j) 0 v4 = some m' →
      Mem.UnchangedOn (fun b _ => LocalStore.protS f e k b ∧ b ≠ nb + j) m m' →
      Wp c Q n t (.ExprState f (C (.Eval v4 ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) := by
  obtain ⟨m', hs⟩ := frame_store_exists hfr hj (htj ▸ hc) v4
  obtain ⟨hsz, hacc⟩ := declChunk_size hc
  have hd : DerefLoc c.ge ty m (nb + j) Ptrofs.zero .Full E0 v1 :=
    .deref_loc_value chunk v1 hacc hvol (frame_load hfr hj (htj ▸ hc) hv)
  have ha : AssignLoc c.ge ty m (nb + j) Ptrofs.zero .Full v4 E0 m' v4 :=
    .assign_loc_value v4 chunk m' hacc hvol
      (by show Mem.store chunk m _ (Ptrofs.unsigned Ptrofs.zero) v4 = _; exact hs)
  obtain ⟨hC, rfl⟩ := findRedex_ctx hf
  have hdet := det_assignop (S := c.S) (f := f) (k := k) hC (lv_local hx) hd hr hop hcast ha
    hvol rfl
  refine wp_step fun hI => ⟨⟨E0, _, hdet.1⟩, fun t' s' hs' => ?_⟩
  obtain ⟨rfl, rfl⟩ := hdet.2 t' s' hs'
  rw [append_E0]
  obtain ⟨lo, hfi, hok⟩ := hI
  have hok' := LocalStore.exprOk_lctx_inner hC hok
  have hv1 : LocalStore.ValOk (LocalStore.protS f e k) m.nextblock v1 :=
    LocalStore.LvRes.deref_ok hfi (LocalStore.lvalue_cases hfi (lv_local hx) hok'.1) hd
  have hv2 := LocalStore.rvalue_ok hfi hr hok'.2
  have hv3 := LocalStore.binop_ok hfi.wf hfi.mem hop hv1 hv2
  have hv4 := LocalStore.cast_ok hfi.wf hfi.mem hcast hv3
  exact hw m' (frame_store hfr hj (htj ▸ hc) hs) hs (LocalStore.assign_promoted_frame hfi ha hv4)

end WP
end CsemDirect
end SafeCompCert
