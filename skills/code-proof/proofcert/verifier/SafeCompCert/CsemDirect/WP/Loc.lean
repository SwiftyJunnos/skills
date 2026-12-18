/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.WP.Frame
import SafeCompCert.CsemDirect.WP.Call
import SafeCompCert.LibcStrlen

/-!
# `CsemWP`, part 11: the local state of a function body

`Loc ge f e m₀ W m vs` bundles what a proof of the body of `f` (entered from the caller's memory
`m₀`, environment `e`) carries in the current memory `m`:

* the frame of the locals, `vs` (`FrameAt`, blocks from `m₀.nextblock`; memory-resident locals,
  i.e. aggregates and address-taken scalars, have no known value: `WP/LocalMem.lean`);
* the caller's memory is unchanged outside the footprint `W` (`FrW m₀ W m`);
* `m₀` is well formed, the frame's blocks are valid, and the entry facts (`Entry`) hold.

A local is designated by its name `x`; its position in the declarations is `idx f x`, computed
(`decide`/`rfl` side conditions).  The rules:

* `wp_entry_loc` (function entry), `ev_loc`/`lv_loc` (reading a local, its address),
  `wp_set_loc_at`/`wp_incr_loc_at`/`wp_assignop_loc_at` (assignment, `x++`, `x op= r`; the primed
  versions also pass the store on), `Loc.mono` (weakening the footprint), `loc_load` (reading the caller's
  memory), `wp_store_ptr_at` + `loc_store_caller` (a store through a pointer into the caller's
  memory, which grows the footprint), `loc_unchanged`/`loc_modifies`/`loc_cell` (the local state
  after a call that changed nothing / modified the locations `fp` / wrote a local),
  `Loc.perm`/`Loc.validAccess` (permissions outside the footprint),
  `wp_ret_loc`/`wp_skip_ret_loc` (return: the frame is freed and the caller's memory is unchanged
  outside `W`).
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert LocalStore

/-- The caller's memory `m₀` is unchanged in `m`, outside the footprint `W`. -/
def FrW (m₀ : Mem) (W : Mem.LocPred) (m : Mem) : Prop :=
  Mem.UnchangedOn (fun b o => b < m₀.nextblock ∧ ¬ W b o) m₀ m

/-- The local state of a body of `f`. -/
structure Loc (ge : CGenv) (f : Function) (e : CEnv) (m₀ : Mem) (W : Mem.LocPred) (m : Mem)
    (vs : List (Option Val)) : Prop where
  frame : FrameAt ge f m m₀.nextblock vs
  fr : FrW m₀ W m
  wf₀ : Mem.Wf m₀
  next : m₀.nextblock + (decls f).length ≤ m.nextblock
  ent : ∃ args m₂, Entry ge f m₀ args e m₂

/-- The position of the local `x` in the declarations of `f`. -/
def idx (f : Function) (x : Ident) : Nat := (decls f).findIdx (fun d => d.1 == x)

variable {ge : CGenv} {f : Function} {e : CEnv} {m₀ : Mem} {W : Mem.LocPred} {m : Mem}
  {vs : List (Option Val)}

/-! ## Memory facts -/

theorem frw_store {m' : Mem} {chunk : MemoryChunk} {b : Block} {o : Int} {v : Val}
    (h : FrW m₀ W m) (hs : Mem.store chunk m b o v = some m') (hb : m₀.nextblock ≤ b) :
    FrW m₀ W m' :=
  Mem.unchangedOn_trans h (Mem.unchangedOn_mono
    (LocalStore.store_unchanged (P := fun b => b < m₀.nextblock) hs (by bomega))
    fun _ _ h _ => h.1)

/-- Closing: the caller's memory is unchanged outside `W` (every block, valid or not). -/
theorem frw_close {m' : Mem} (h : FrW m₀ W m)
    (hu : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m') :
    Mem.UnchangedOn (fun b o => ¬ W b o) m₀ m' := by
  have h2 := Mem.unchangedOn_trans h (Mem.unchangedOn_mono hu fun _ _ h _ => h.1)
  have hlt : ∀ b, Mem.validBlock m₀ b = true → b < m₀.nextblock := fun b hv => by
    simpa [Mem.validBlock] using hv
  exact ⟨h2.nextblock, fun b o k p hW hv => h2.perm b o k p ⟨hlt b hv, hW⟩ hv,
    fun b o hW hv hp => h2.contents b o ⟨hlt b hv, hW⟩ hv hp⟩

theorem frame_unchanged_next {nb : Block} (h : FrameAt ge f m nb vs) {P : Mem.LocPred} {m' : Mem}
    (hu : Mem.UnchangedOn P m m') (hn : nb + (decls f).length ≤ m.nextblock)
    (hP : ∀ i, i < (decls f).length → ∀ o, P (nb + i) o) : FrameAt ge f m' nb vs := by
  refine ⟨h.len, fun i hi => ?_⟩
  obtain ⟨hbk, hl⟩ := h.blk i hi
  have hv : Mem.validBlock m (nb + i) = true := by simp [Mem.validBlock]; bomega
  refine ⟨lblock_unchanged hu hbk hv (fun o _ _ => hP i hi o), fun w hw => ?_⟩
  obtain ⟨chunk, hc, hl'⟩ := hl w hw
  exact ⟨chunk, hc, load_unchanged hu hv (fun o _ _ => hP i hi o) hl'⟩

theorem Loc.env (h : Loc ge f e m₀ W m vs) {j : Nat} (hj : j < (decls f).length) :
    e.get (decls f)[j].1 = some (m₀.nextblock + j, (decls f)[j].2) := by
  obtain ⟨_, _, hent⟩ := h.ent
  exact hent.env j hj

theorem Loc.get (h : Loc ge f e m₀ W m vs) {x : Ident} {ty : CType}
    (hj : idx f x < (decls f).length) (hx : (decls f)[idx f x].1 = x)
    (hty : (decls f)[idx f x].2 = ty) : e.get x = some (m₀.nextblock + idx f x, ty) := by
  have := h.env hj
  rw [hx, hty] at this
  exact this

theorem Loc.get_none (h : Loc ge f e m₀ W m vs) {x : Ident}
    (hx : ((decls f).map Prod.fst).contains x = false) : e.get x = none := by
  obtain ⟨_, _, hent⟩ := h.ent
  cases hg : e.get x with
  | none => rfl
  | some p =>
    obtain ⟨i, hi, rfl, -, -⟩ := hent.env_inv x p.1 p.2 hg
    have : ((decls f).map Prod.fst).contains (decls f)[i].1 = true := by
      simp only [List.contains_iff_mem, List.mem_map]
      exact ⟨_, List.getElem_mem hi, rfl⟩
    rw [hx] at this; cases this

theorem lt_of_perm {m : Mem} (hwf : Mem.Wf m) {b : Block} {o : Int} {k : PermKind}
    {p : Permission} (hp : Mem.perm m b o k p = true) : b < m.nextblock := by
  cases hv : Mem.validBlock m b
  · have := hwf.nextblockNoAccess b o k hv
    simp [Mem.perm, permOrder', this] at hp
  · simpa [Mem.validBlock] using hv

/-- The permissions of the caller's memory outside the footprint are those of the current
memory (review `csd-wp-review1`, S4: no permission fact is kept inside `W`). -/
theorem Loc.perm (h : Loc ge f e m₀ W m vs) {b : Block} {o : Int} {k : PermKind}
    {p : Permission} (hb : b < m₀.nextblock) (hW : ¬ W b o) :
    Mem.perm m₀ b o k p = Mem.perm m b o k p :=
  h.fr.perm b o k p ⟨hb, hW⟩ (by simpa [Mem.validBlock] using hb)

/-- An access allowed in the caller's memory, outside the footprint, is allowed in the current
memory. -/
theorem Loc.validAccess (h : Loc ge f e m₀ W m vs) {chunk : MemoryChunk} {b : Block} {o : Int}
    {p : Permission} (hva : Mem.validAccess m₀ chunk b o p = true)
    (hW : ∀ o', o ≤ o' → o' < o + chunk.size → ¬ W b o') :
    Mem.validAccess m chunk b o p = true := by
  simp only [Mem.validAccess, Bool.and_eq_true] at hva ⊢
  have hr := (rangePerm_iff m₀ b .Cur p o (o + chunk.size)).1 hva.1
  have hb : b < m₀.nextblock :=
    lt_of_perm h.wf₀ (hr o (Int.le_refl _) (by cases chunk <;> simp [MemoryChunk.size] <;> omega))
  exact ⟨(rangePerm_iff m b .Cur p o (o + chunk.size)).2 fun o' h1 h2 => by
    rw [← h.perm hb (hW o' h1 h2)]; exact hr o' h1 h2, hva.2⟩

theorem store_exists {m : Mem} {chunk : MemoryChunk} {b : Block} {o : Int}
    (hva : Mem.validAccess m chunk b o .Writable = true) (v : Val) :
    ∃ m', Mem.store chunk m b o v = some m' := by
  unfold Mem.store
  rw [if_pos hva]
  exact ⟨_, rfl⟩

/-! ## Entry -/

theorem loc_entry {args : List Val} {m₂ : Mem} (hent : Entry ge f m₀ args e m₂)
    (hwf : Mem.Wf m₀) (hchk : frameCheck ge.genvCenv f = true)
    (hlen : args.length = f.fnParams.length) : Loc ge f e m₀ W m₂ (entryVals f args) :=
  ⟨frame_entry hent hchk hlen, Mem.unchangedOn_mono hent.fr (fun _ _ h _ => h.1), hwf,
    Nat.le_of_eq hent.next.symm, ⟨args, m₂, hent⟩⟩

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace} {k : Cont}

/-- **Function entry**, with the local state (empty footprint). -/
theorem wp_entry_loc {args : List Val}
    (hchk : entryCheck c.ge.genvCenv f = true) (hfc : frameCheck c.ge.genvCenv f = true)
    (hlen : args.length = f.fnParams.length) (hwf : Mem.Wf m₀)
    (hw : ∀ e m₂, Loc c.ge f e m₀ (fun _ _ => False) m₂ (entryVals f args) →
      Wp c Q n t (.State f f.fnBody k e m₂)) :
    Wp c Q n t (.Callstate (.Internal f) args k m₀) :=
  wp_entry_auto hchk hlen fun e m₂ hent => hw e m₂ (loc_entry hent hwf hfc hlen)

/-- **Function entry in the table form** (recursion, `table_ok`): the entry step exists, and
every entry step leads to the body, where the judgement is proved at every index with the local
state. -/
theorem table_entry_loc {args : List Val}
    (hchk : entryCheck c.ge.genvCenv f = true) (hfc : frameCheck c.ge.genvCenv f = true)
    (hlen : args.length = f.fnParams.length) (hwf : Mem.Wf m₀)
    (hw : ∀ e m₂, Loc c.ge f e m₀ (fun _ _ => False) m₂ (entryVals f args) → ∀ n,
      Wp c Q n E0 (.State f f.fnBody .Kstop e m₂)) :
    (∃ t' s', Cstrategy.Step c.S c.ge (.Callstate (.Internal f) args .Kstop m₀) t' s') ∧
      ∀ t' s', Cstrategy.Step c.S c.ge (.Callstate (.Internal f) args .Kstop m₀) t' s' →
        ∀ n, Wp c Q n t' s' := by
  obtain ⟨e, m₂, hent, hdet⟩ := entry_det (c := c) (k := .Kstop) hchk hlen hwf
  refine ⟨⟨_, _, hdet.1⟩, fun t' s' hs n => ?_⟩
  obtain ⟨rfl, rfl⟩ := hdet.2 t' s' hs
  exact hw e m₂ (loc_entry hent hwf hfc hlen) n

/-! ## Locals -/

theorem ev_loc (h : Loc ge f e m₀ W m vs) {x : Ident} {ty : CType} {chunk : MemoryChunk} {v : Val}
    (hj : idx f x < (decls f).length) (hx : (decls f)[idx f x].1 = x)
    (hty : (decls f)[idx f x].2 = ty) (hc : declChunk ge.genvCenv ty = some chunk)
    (hvol : typeIsVolatile ty = false) (hv : vs[idx f x]? = some (some v)) :
    Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar x ty) ty) v :=
  ev_frame h.frame (h.get hj hx hty) hj hty hc hvol hv

theorem lv_loc (h : Loc ge f e m₀ W m vs) {x : Ident} {ty : CType}
    (hj : idx f x < (decls f).length) (hx : (decls f)[idx f x].1 = x)
    (hty : (decls f)[idx f x].2 = ty) :
    Cstrategy.EvalSimpleLvalue ge e m (.Evar x ty) (m₀.nextblock + idx f x) Ptrofs.zero .Full :=
  lv_local (h.get hj hx hty)

/-- A load from the caller's memory, outside the footprint. -/
theorem loc_load (h : Loc ge f e m₀ W m vs) {chunk : MemoryChunk} {b : Block} {o : Int} {v : Val}
    (hl : Mem.load chunk m₀ b o = some v)
    (hW : ∀ o', o ≤ o' → o' < o + chunk.size → ¬ W b o') : Mem.load chunk m b o = some v := by
  have hv := valid_of_load h.wf₀ hl
  have hlt : b < m₀.nextblock := by simpa [Mem.validBlock] using hv
  exact Mem.load_unchangedOn h.fr hv (fun o' h1 h2 => ⟨hlt, hW o' h1 h2⟩) hl

/-- `loc_load` for a `loadv` through a pointer. -/
theorem loc_loadv (h : Loc ge f e m₀ W m vs) {chunk : MemoryChunk} {b : Block} {o : Ptrofs}
    {v : Val} (hl : Mem.loadv chunk m₀ (.Vptr b o) = some v)
    (hW : ∀ o', Ptrofs.unsigned o ≤ o' → o' < Ptrofs.unsigned o + chunk.size → ¬ W b o') :
    Mem.loadv chunk m (.Vptr b o) = some v :=
  loc_load h hl hW

/-- A one-byte `loadbytes` from the caller's memory, outside the footprint. -/
theorem loc_loadbytes1 (h : Loc ge f e m₀ W m vs) {b : Block} {o : Int} {l : List Memval}
    (hl : Mem.loadbytes m₀ b o 1 = some l) (hW : ¬ W b o) : Mem.loadbytes m b o 1 = some l := by
  have hb := lt_of_perm h.wf₀ (LibcStrlen.perm_of_loadbytes1 hl)
  refine Mem.loadbytes_unchangedOn h.fr (by simpa [Mem.validBlock] using hb) (fun i h1 h2 => ?_) hl
  have hi : i = o := by omega
  subst hi
  exact ⟨hb, hW⟩

/-- The local state after a store into the block of a local (the new frame given). -/
theorem Loc.store_local (hL : Loc ge f e m₀ W m vs) {vs' : List (Option Val)} {m' : Mem}
    {chunk : MemoryChunk} {j : Nat} {v : Val} (hF : FrameAt ge f m' m₀.nextblock vs')
    (hs : Mem.store chunk m (m₀.nextblock + j) 0 v = some m') : Loc ge f e m₀ W m' vs' :=
  ⟨hF, frw_store hL.fr hs (by bomega), hL.wf₀, by rw [Mem.nextblock_store hs]; exact hL.next,
    hL.ent⟩

/-- Weakening the footprint (review `csd-wp-review1`, S2). -/
theorem Loc.mono (h : Loc ge f e m₀ W m vs) {W' : Mem.LocPred} (hW : ∀ b o, W b o → W' b o) :
    Loc ge f e m₀ W' m vs :=
  ⟨h.frame, Mem.unchangedOn_mono h.fr (fun b o hP _ => ⟨hP.1, fun hw => hP.2 (hW b o hw)⟩),
    h.wf₀, h.next, h.ent⟩

/-- **Assignment to a local**, keeping the store: after a write into the footprint `W`, the
continuation still knows the contents of `W` through the chain of stores (review
`csd-wp-review1`, S2). -/
theorem wp_set_loc_at' {a : Expr} {C : Expr → Expr} {x : Ident} {r : Expr} {ty tyx : CType}
    {chunk : MemoryChunk} {v v1 : Val}
    (hf : Exec.findRedex .RV a = some (C, .Eassign (.Evar x tyx) r ty))
    (hL : Loc c.ge f e m₀ W m vs) (hj : idx f x < (decls f).length)
    (hx : (decls f)[idx f x].1 = x) (htj : (decls f)[idx f x].2 = tyx)
    (hc : declChunk c.ge.genvCenv tyx = some chunk) (hvol : typeIsVolatile tyx = false)
    (hr : Cstrategy.EvalSimpleRvalue c.ge e m r v) (hcast : semCast v r.typeof tyx m = some v1)
    (hty : ty = tyx)
    (hw : ∀ m', Loc c.ge f e m₀ W m' (vs.set (idx f x) (some (Val.loadResult chunk v1))) →
      Mem.store chunk m (m₀.nextblock + idx f x) 0 v1 = some m' →
      Wp c Q n t (.ExprState f (C (.Eval v1 ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) :=
  wp_set_local_at hf hL.frame (hL.get hj hx htj) hj htj hc hvol hr hcast hty
    fun m' hF hs _ => hw m' (hL.store_local hF hs) hs

/-- **Assignment to a local.** -/
theorem wp_set_loc_at {a : Expr} {C : Expr → Expr} {x : Ident} {r : Expr} {ty tyx : CType}
    {chunk : MemoryChunk} {v v1 : Val}
    (hf : Exec.findRedex .RV a = some (C, .Eassign (.Evar x tyx) r ty))
    (hL : Loc c.ge f e m₀ W m vs) (hj : idx f x < (decls f).length)
    (hx : (decls f)[idx f x].1 = x) (htj : (decls f)[idx f x].2 = tyx)
    (hc : declChunk c.ge.genvCenv tyx = some chunk) (hvol : typeIsVolatile tyx = false)
    (hr : Cstrategy.EvalSimpleRvalue c.ge e m r v) (hcast : semCast v r.typeof tyx m = some v1)
    (hty : ty = tyx)
    (hw : ∀ m', Loc c.ge f e m₀ W m' (vs.set (idx f x) (some (Val.loadResult chunk v1))) →
      Wp c Q n t (.ExprState f (C (.Eval v1 ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) :=
  wp_set_loc_at' hf hL hj hx htj hc hvol hr hcast hty fun m' hL' _ => hw m' hL'

/-- **`x++` / `x--` on a local** whose value is known, keeping the store. -/
theorem wp_incr_loc_at' {a : Expr} {C : Expr → Expr} {id : IncrOrDecr} {x : Ident}
    {ty : CType} {chunk : MemoryChunk} {v1 v2 v3 : Val}
    (hf : Exec.findRedex .RV a = some (C, .Epostincr id (.Evar x ty) ty))
    (hL : Loc c.ge f e m₀ W m vs) (hj : idx f x < (decls f).length)
    (hx : (decls f)[idx f x].1 = x) (htj : (decls f)[idx f x].2 = ty)
    (hc : declChunk c.ge.genvCenv ty = some chunk) (hvol : typeIsVolatile ty = false)
    (hv : vs[idx f x]? = some (some v1))
    (hi : semIncrdecr c.ge.genvCenv id v1 ty m = some v2)
    (hcast : semCast v2 (incrdecrType ty) ty m = some v3)
    (hw : ∀ m', Loc c.ge f e m₀ W m' (vs.set (idx f x) (some (Val.loadResult chunk v3))) →
      Mem.store chunk m (m₀.nextblock + idx f x) 0 v3 = some m' →
      Wp c Q n t (.ExprState f (C (.Eval v1 ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) :=
  wp_postincr_local_at hf hL.frame (hL.get hj hx htj) hj htj hc hvol hv hi hcast
    fun m' hF hs _ => hw m' (hL.store_local hF hs) hs

/-- **`x++` / `x--` on a local** whose value is known. -/
theorem wp_incr_loc_at {a : Expr} {C : Expr → Expr} {id : IncrOrDecr} {x : Ident}
    {ty : CType} {chunk : MemoryChunk} {v1 v2 v3 : Val}
    (hf : Exec.findRedex .RV a = some (C, .Epostincr id (.Evar x ty) ty))
    (hL : Loc c.ge f e m₀ W m vs) (hj : idx f x < (decls f).length)
    (hx : (decls f)[idx f x].1 = x) (htj : (decls f)[idx f x].2 = ty)
    (hc : declChunk c.ge.genvCenv ty = some chunk) (hvol : typeIsVolatile ty = false)
    (hv : vs[idx f x]? = some (some v1))
    (hi : semIncrdecr c.ge.genvCenv id v1 ty m = some v2)
    (hcast : semCast v2 (incrdecrType ty) ty m = some v3)
    (hw : ∀ m', Loc c.ge f e m₀ W m' (vs.set (idx f x) (some (Val.loadResult chunk v3))) →
      Wp c Q n t (.ExprState f (C (.Eval v1 ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) :=
  wp_incr_loc_at' hf hL hj hx htj hc hvol hv hi hcast fun m' hL' _ => hw m' hL'

/-- **`x op= r` on a local** whose value is known, keeping the store (review `csd-wp-review2`,
S1). -/
theorem wp_assignop_loc_at' {a : Expr} {C : Expr → Expr} {op : BinaryOperation} {x : Ident}
    {r : Expr} {tyres ty : CType} {chunk : MemoryChunk} {v1 v2 v3 v4 : Val}
    (hf : Exec.findRedex .RV a = some (C, .Eassignop op (.Evar x ty) r tyres ty))
    (hL : Loc c.ge f e m₀ W m vs) (hj : idx f x < (decls f).length)
    (hx : (decls f)[idx f x].1 = x) (htj : (decls f)[idx f x].2 = ty)
    (hc : declChunk c.ge.genvCenv ty = some chunk) (hvol : typeIsVolatile ty = false)
    (hv : vs[idx f x]? = some (some v1))
    (hr : Cstrategy.EvalSimpleRvalue c.ge e m r v2)
    (hop : semBinaryOperation c.ge.genvCenv op v1 ty v2 r.typeof m = some v3)
    (hcast : semCast v3 tyres ty m = some v4)
    (hw : ∀ m', Loc c.ge f e m₀ W m' (vs.set (idx f x) (some (Val.loadResult chunk v4))) →
      Mem.store chunk m (m₀.nextblock + idx f x) 0 v4 = some m' →
      Wp c Q n t (.ExprState f (C (.Eval v4 ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) :=
  wp_assignop_local_at hf hL.frame (hL.get hj hx htj) hj htj hc hvol hv hr hop hcast
    fun m' hF hs _ => hw m' (hL.store_local hF hs) hs

/-- **`x op= r` on a local** whose value is known. -/
theorem wp_assignop_loc_at {a : Expr} {C : Expr → Expr} {op : BinaryOperation} {x : Ident}
    {r : Expr} {tyres ty : CType} {chunk : MemoryChunk} {v1 v2 v3 v4 : Val}
    (hf : Exec.findRedex .RV a = some (C, .Eassignop op (.Evar x ty) r tyres ty))
    (hL : Loc c.ge f e m₀ W m vs) (hj : idx f x < (decls f).length)
    (hx : (decls f)[idx f x].1 = x) (htj : (decls f)[idx f x].2 = ty)
    (hc : declChunk c.ge.genvCenv ty = some chunk) (hvol : typeIsVolatile ty = false)
    (hv : vs[idx f x]? = some (some v1))
    (hr : Cstrategy.EvalSimpleRvalue c.ge e m r v2)
    (hop : semBinaryOperation c.ge.genvCenv op v1 ty v2 r.typeof m = some v3)
    (hcast : semCast v3 tyres ty m = some v4)
    (hw : ∀ m', Loc c.ge f e m₀ W m' (vs.set (idx f x) (some (Val.loadResult chunk v4))) →
      Wp c Q n t (.ExprState f (C (.Eval v4 ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) :=
  wp_assignop_loc_at' hf hL hj hx htj hc hvol hv hr hop hcast fun m' hL' _ => hw m' hL'

/-! ## Stores into the caller's memory -/

/-- **A store through an l-value that is not a variable** (e.g. `*p = r`). -/
theorem wp_store_ptr_at {a : Expr} {C : Expr → Expr} {l r : Expr} {ty : CType} {b : Block}
    {ofs : Ptrofs} {chunk : MemoryChunk} {v v1 : Val} {m' : Mem}
    (hf : Exec.findRedex .RV a = some (C, .Eassign l r ty))
    (hl : Cstrategy.EvalSimpleLvalue c.ge e m l b ofs .Full)
    (hnot : ∀ x ty, l ≠ .Evar x ty)
    (hr : Cstrategy.EvalSimpleRvalue c.ge e m r v)
    (hacc : accessMode l.typeof = .By_value chunk) (hvol : typeIsVolatile l.typeof = false)
    (hc : semCast v r.typeof l.typeof m = some v1)
    (hs : Mem.store chunk m b (Ptrofs.unsigned ofs) v1 = some m') (hty : ty = l.typeof)
    (hw : Wp c Q n t (.ExprState f (C (.Eval v1 ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) :=
  wp_assign_frame_at hf hl hr hc (.assign_loc_value v1 chunk m' hacc hvol hs) hvol hty
    (fun x ty h => absurd h (hnot x ty)) fun _ => hw

/-- `wp_store_ptr_at` with the store obtained from the permission, and passed on to the
continuation (whatever the form of the computed address). -/
theorem wp_storev_at {a : Expr} {C : Expr → Expr} {l r : Expr} {ty : CType} {b : Block}
    {ofs : Ptrofs} {chunk : MemoryChunk} {v v1 : Val}
    (hf : Exec.findRedex .RV a = some (C, .Eassign l r ty))
    (hl : Cstrategy.EvalSimpleLvalue c.ge e m l b ofs .Full)
    (hnot : ∀ x ty, l ≠ .Evar x ty)
    (hr : Cstrategy.EvalSimpleRvalue c.ge e m r v)
    (hacc : accessMode l.typeof = .By_value chunk) (hvol : typeIsVolatile l.typeof = false)
    (hc : semCast v r.typeof l.typeof m = some v1) (hty : ty = l.typeof)
    (hva : Mem.validAccess m chunk b (Ptrofs.unsigned ofs) .Writable = true)
    (hw : ∀ m', Mem.store chunk m b (Ptrofs.unsigned ofs) v1 = some m' →
      Wp c Q n t (.ExprState f (C (.Eval v1 ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) :=
  let ⟨m', hs⟩ := store_exists hva v1
  wp_store_ptr_at hf hl hnot hr hacc hvol hc hs hty (hw m' hs)

/-- The local state after a store into a cell of the caller's memory: the cell joins the
footprint. -/
theorem loc_store_caller (h : Loc ge f e m₀ W m vs) {chunk : MemoryChunk} {b : Block} {o : Int}
    {v : Val} {m' : Mem} (hs : Mem.store chunk m b o v = some m') (hpos : 1 ≤ b)
    (hb : b < m₀.nextblock) :
    Loc ge f e m₀ (fun b' o' => W b' o' ∨ (b' = b ∧ o ≤ o' ∧ o' < o + chunk.size)) m' vs := by
  refine ⟨frame_unchanged_next h.frame (LocalStore.store_unchanged (P := fun b' => b' ≠ b) hs
      (by simp)) h.next (fun i _ _ => by bomega), ?_, h.wf₀,
    by rw [Mem.nextblock_store hs]; exact h.next, h.ent⟩
  have hu : Mem.UnchangedOn (fun b' o' => b' < m₀.nextblock ∧
      ¬ (W b' o' ∨ (b' = b ∧ o ≤ o' ∧ o' < o + chunk.size))) m m' :=
    storeUnchangedOn hpos hs fun i h1 h2 hP => hP.2 (.inr ⟨rfl, h1, h2⟩)
  exact Mem.unchangedOn_trans (Mem.unchangedOn_mono h.fr fun _ _ hP _ =>
    ⟨hP.1, fun hW => hP.2 (.inl hW)⟩) hu

/-! ## After a call -/

/-- The local state after a memory change that leaves everything unchanged. -/
theorem loc_unchanged (h : Loc ge f e m₀ W m vs) {P : Mem.LocPred} {m' : Mem}
    (hu : Mem.UnchangedOn P m m') (hP : ∀ b o, P b o) : Loc ge f e m₀ W m' vs :=
  ⟨frame_unchanged_next h.frame hu h.next (fun _ _ _ => hP _ _),
    Mem.unchangedOn_trans h.fr (Mem.unchangedOn_mono hu fun _ _ _ _ => hP _ _), h.wf₀,
    Nat.le_trans h.next hu.nextblock, h.ent⟩

/-- **The local state after a call whose callee modified the locations `fp`** (its
`Modifies fp`), disjoint from the frame's blocks: the footprint grows by `fp` (review
`csd-wp-review1`, S4). -/
theorem loc_modifies (h : Loc ge f e m₀ W m vs) {fp : Mem.LocPred} {m' : Mem}
    (hu : Mem.UnchangedOn (fun b o => ¬ fp b o) m m')
    (hfp : ∀ i, i < (decls f).length → ∀ o, ¬ fp (m₀.nextblock + i) o) :
    Loc ge f e m₀ (fun b o => W b o ∨ fp b o) m' vs :=
  ⟨frame_unchanged_next h.frame hu h.next hfp,
    Mem.unchangedOn_trans (Mem.unchangedOn_mono h.fr fun _ _ hP _ => ⟨hP.1, fun hw => hP.2 (.inl hw)⟩)
      (Mem.unchangedOn_mono hu fun _ _ hP _ hf => hP.2 (.inr hf)),
    h.wf₀, Nat.le_trans h.next hu.nextblock, h.ent⟩

/-- The local state after a callee wrote the local `j` (its address was passed): unchanged
elsewhere, permissions of the local kept, new value known. -/
theorem loc_cell (h : Loc ge f e m₀ W m vs) {j : Nat} {chunk : MemoryChunk} {v : Val} {m' : Mem}
    {P : Mem.LocPred} (hj : j < (decls f).length)
    (hc : declChunk ge.genvCenv (decls f)[j].2 = some chunk)
    (hu : Mem.UnchangedOn P m m') (hP : ∀ b o, b ≠ m₀.nextblock + j → P b o)
    (hperm : ∀ o k p, Mem.perm m (m₀.nextblock + j) o k p = true →
      Mem.perm m' (m₀.nextblock + j) o k p = true)
    (hl : Mem.load chunk m' (m₀.nextblock + j) 0 = some v) :
    Loc ge f e m₀ W m' (vs.set j (some v)) := by
  have hn := h.next
  refine ⟨⟨by simp [h.frame.len], fun i hi => ?_⟩, Mem.unchangedOn_trans h.fr
      (Mem.unchangedOn_mono hu fun b o hb _ => hP b o (by have := hb.1; bomega)), h.wf₀,
    Nat.le_trans h.next hu.nextblock, h.ent⟩
  obtain ⟨hbk, hl'⟩ := h.frame.blk i hi
  have hv : Mem.validBlock m (m₀.nextblock + i) = true := by simp [Mem.validBlock]; bomega
  by_cases hij : i = j
  · subst hij
    refine ⟨⟨hbk.pos, fun o h1 h2 => hperm o _ _ (hbk.perm o h1 h2)⟩, fun w hw => ?_⟩
    rw [List.getElem?_set_self (by rw [h.frame.len]; exact hi)] at hw
    cases hw; exact ⟨chunk, hc, hl⟩
  · have hne : m₀.nextblock + i ≠ m₀.nextblock + j := by bomega
    refine ⟨lblock_unchanged hu hbk hv (fun o _ _ => hP _ o hne), fun w hw => ?_⟩
    rw [List.getElem?_set_ne (Ne.symm hij)] at hw
    obtain ⟨chunk', hc', hl''⟩ := hl' w hw
    exact ⟨chunk', hc', load_unchanged hu hv (fun o _ _ => hP _ o hne) hl''⟩

/-! ## Return -/

/-- **`return v`** from the body (to the `Kstop` of the call). -/
theorem wp_ret_loc {v v2 : Val} {ty : CType} (hL : Loc c.ge f e m₀ W m vs)
    (hk : callCont k = .Kstop) (hc : semCast v ty f.fnReturn m = some v2)
    (hw : ∀ m', Mem.UnchangedOn (fun b o => ¬ W b o) m₀ m' →
      Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m' → Q t v2 m') :
    Wp c Q n t (.ExprState f (.Eval v ty) (.Kreturn k) e m) := by
  obtain ⟨args, m₂, hent⟩ := hL.ent
  obtain ⟨m', hfree, hun⟩ := frame_free hent hL.frame
  apply wp_det (det_val_return hc hfree)
  rw [hk]
  exact wp_kret (hw m' (frw_close hL.fr hun) hun)

/-- **End of a `void` body** (to the `Kstop` of the call). -/
theorem wp_skip_ret_loc (hL : Loc c.ge f e m₀ W m vs)
    (hw : ∀ m', Mem.UnchangedOn (fun b o => ¬ W b o) m₀ m' →
      Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m' → Q t .Vundef m') :
    Wp c Q n t (.State f .Sskip .Kstop e m) := by
  obtain ⟨args, m₂, hent⟩ := hL.ent
  obtain ⟨m', hfree, hun⟩ := frame_free hent hL.frame
  apply wp_det (det_skip_call rfl hfree)
  exact wp_kret (hw m' (frw_close hL.fr hun) hun)

end WP
end CsemDirect
end SafeCompCert
