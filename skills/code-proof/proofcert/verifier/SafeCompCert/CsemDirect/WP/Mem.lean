/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.LibMem.Perm
import SafeCompCert.LibcMemset
import SafeCompCert.CsemDirect.LocalStore.Clean

/-!
# `CsemWP`, part 6: memory vocabulary for symbolic execution

Csem keeps every local variable in memory.  A function's frame is described by:

* `LBlock m b sz`: `b` is a block of the frame, freeable on `[0, sz)` (so stores into it of
  any scalar chunk succeed, `lblock_store_exists`, and `Mem.free_list` of the frame succeeds at
  return, `freeList_exists`);
* `Fr m₀ m`: the caller's memory `m₀` is unchanged in `m` on its blocks
  (`Mem.UnchangedOn (· < m₀.nextblock)`); kept by stores, allocations and frees of blocks
  `≥ m₀.nextblock` (`fr_store`, `fr_alloc`, `fr_freeList`); loads of `m₀` stay valid
  (`load_fr`).

The promoted locals are the blocks of the local store (`LocalStore`): their contents are
changed only by assignments to their names, the other stores and the callees leave them
unchanged (`WP/Rules.lean`, `WP/Call.lean`); `LBlock` facts and the loads of a block survive
every `Mem.UnchangedOn` that covers the block (`lblock_unchanged`, `load_unchanged`).

`rangePerm_iff` and `perm_of_freeable` are the library memory vocabulary's
(`CsemDirect/LibMem/Perm.lean`, track `csd-px2`), kept here under their names.
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert

/-! ## Ranges of permissions -/

theorem rangePerm_iff (m : Mem) (b : Block) (k : PermKind) (p : Permission) :
    ∀ (lo hi : Int), Mem.rangePerm m b lo hi k p = true ↔
      ∀ o, lo ≤ o → o < hi → Mem.perm m b o k p = true :=
  LibMem.rangePerm_iff m b k p

theorem perm_of_freeable {m : Mem} {b : Block} {o : Int} {k : PermKind} {p : Permission}
    (h : Mem.perm m b o k .Freeable = true) : Mem.perm m b o k p = true :=
  LibMem.perm_of_freeable h

theorem zdivides_zero (chunk : MemoryChunk) : zdivides chunk.align 0 = true := by
  cases chunk <;> decide

/-! ## Local blocks -/

/-- `b` is a (positive) block, freeable on `[0, sz)`. -/
structure LBlock (m : Mem) (b : Block) (sz : Int) : Prop where
  pos : 1 ≤ b
  perm : ∀ o, 0 ≤ o → o < sz → Mem.perm m b o .Cur .Freeable = true

theorem LBlock.valid {m : Mem} {b : Block} {sz : Int} (h : LBlock m b sz) (hsz : 0 < sz)
    (hwf : Mem.Wf m) : Mem.validBlock m b = true := by
  cases hv : Mem.validBlock m b
  · have := hwf.nextblockNoAccess b 0 .Cur hv
    have hp := h.perm 0 (Int.le_refl _) hsz
    simp [Mem.perm, permOrder', this] at hp
  · rfl

theorem LBlock.validAccess {m : Mem} {b : Block} {chunk : MemoryChunk}
    (h : LBlock m b chunk.size) (p : Permission) : Mem.validAccess m chunk b 0 p = true := by
  simp only [Mem.validAccess, Bool.and_eq_true]
  refine ⟨(rangePerm_iff m b .Cur p 0 (0 + chunk.size)).2 fun o h1 h2 => ?_, zdivides_zero chunk⟩
  exact perm_of_freeable (h.perm o h1 (by omega))

theorem lblock_store_exists {m : Mem} {b : Block} {chunk : MemoryChunk}
    (h : LBlock m b chunk.size) (v : Val) : ∃ m', Mem.store chunk m b 0 v = some m' := by
  unfold Mem.store
  rw [if_pos (h.validAccess .Writable)]
  exact ⟨_, rfl⟩

theorem lblock_store {m m' : Mem} {b b' : Block} {sz : Int} {chunk : MemoryChunk} {ofs : Int}
    {v : Val} (hs : Mem.store chunk m b' ofs v = some m') (h : LBlock m b sz) : LBlock m' b sz :=
  ⟨h.pos, fun o h1 h2 => by rw [Mem.perm_store hs]; exact h.perm o h1 h2⟩

theorem lblock_load_store {m m' : Mem} {b : Block} {chunk : MemoryChunk} {v : Val}
    (h : LBlock m b chunk.size) (hs : Mem.store chunk m b 0 v = some m') :
    Mem.load chunk m' b 0 = some (Val.loadResult chunk v) :=
  Mem.load_store_same h.pos hs

theorem load_store_ne {m m' : Mem} {b b' : Block} {chunk chunk' : MemoryChunk} {ofs ofs' : Int}
    {v v' : Val} (hs : Mem.store chunk m b ofs v = some m') (hb : 1 ≤ b) (hne : b' ≠ b)
    (hl : Mem.load chunk' m b' ofs' = some v') : Mem.load chunk' m' b' ofs' = some v' :=
  Mem.load_store_other hb hs hl (.inl hne)

theorem lblock_alloc_other {m : Mem} {b : Block} {sz lo hi : Int} (h : LBlock m b sz)
    (hne : b ≠ m.nextblock) : LBlock (Mem.alloc m lo hi).1 b sz :=
  ⟨h.pos, fun o h1 h2 => by rw [Mem.perm_alloc_other m lo hi hne]; exact h.perm o h1 h2⟩

theorem lblock_alloc_same (m : Mem) (hwf : Mem.Wf m) (sz : Int) :
    LBlock (Mem.alloc m 0 sz).1 m.nextblock sz := by
  refine ⟨hwf.nextblockPos, fun o h1 h2 => ?_⟩
  simp only [Mem.alloc, Mem.perm, permOrder']
  rw [LocalStore.pmap_get_set_same hwf.nextblockPos]
  simp [h1, h2, Permission.order]

theorem lblock_unchanged {P : Mem.LocPred} {m m' : Mem} {b : Block} {sz : Int}
    (hu : Mem.UnchangedOn P m m') (h : LBlock m b sz) (hv : Mem.validBlock m b = true)
    (hP : ∀ o, 0 ≤ o → o < sz → P b o) : LBlock m' b sz :=
  ⟨h.pos, fun o h1 h2 => by rw [← hu.perm b o .Cur .Freeable (hP o h1 h2) hv]; exact h.perm o h1 h2⟩

theorem load_unchanged {P : Mem.LocPred} {m m' : Mem} {b : Block} {chunk : MemoryChunk}
    {ofs : Int} {v : Val} (hu : Mem.UnchangedOn P m m') (hv : Mem.validBlock m b = true)
    (hP : ∀ o, ofs ≤ o → o < ofs + chunk.size → P b o) (hl : Mem.load chunk m b ofs = some v) :
    Mem.load chunk m' b ofs = some v :=
  Mem.load_unchangedOn hu hv hP hl

/-! ## The caller's memory -/

/-- The caller's memory `m₀` is unchanged in `m` on the blocks of `m₀`. -/
def Fr (m₀ m : Mem) : Prop := Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m₀ m

theorem fr_refl (m : Mem) : Fr m m := Mem.unchangedOn_refl _ _

theorem fr_trans {m₀ m₁ m₂ : Mem} (h₁ : Fr m₀ m₁) (h₂ : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m₁ m₂) :
    Fr m₀ m₂ :=
  Mem.unchangedOn_trans h₁ h₂

theorem fr_store {m₀ m m' : Mem} {chunk : MemoryChunk} {b : Block} {ofs : Int} {v : Val}
    (h : Fr m₀ m) (hs : Mem.store chunk m b ofs v = some m') (hb : m₀.nextblock ≤ b) :
    Fr m₀ m' :=
  fr_trans h (LocalStore.store_unchanged hs (by bomega))

theorem fr_alloc {m₀ m : Mem} (h : Fr m₀ m) (hn : m₀.nextblock ≤ m.nextblock) (lo hi : Int) :
    Fr m₀ (Mem.alloc m lo hi).1 :=
  fr_trans h (LocalStore.alloc_unchanged m lo hi (by bomega))

theorem fr_freeList {m₀ m m' : Mem} {l : List (Block × Int × Int)} (h : Fr m₀ m)
    (hf : Mem.freeList m l = some m') (hl : ∀ x ∈ l, m₀.nextblock ≤ x.1) : Fr m₀ m' :=
  fr_trans h (LocalStore.freeList_unchanged hf fun x hx => by have := hl x hx; bomega)

theorem valid_of_load {m : Mem} (hwf : Mem.Wf m) {chunk : MemoryChunk} {b : Block} {ofs : Int}
    {v : Val} (hl : Mem.load chunk m b ofs = some v) : Mem.validBlock m b = true := by
  cases hv : Mem.validBlock m b
  · unfold Mem.load at hl
    split at hl
    · rename_i hacc
      simp only [Mem.validAccess, Bool.and_eq_true] at hacc
      have hr := (rangePerm_iff m b .Cur .Readable ofs (ofs + chunk.size)).1 hacc.1 ofs
        (Int.le_refl _) (by cases chunk <;> simp [MemoryChunk.size] <;> omega)
      have := hwf.nextblockNoAccess b ofs .Cur hv
      simp [Mem.perm, permOrder', this] at hr
    · cases hl
  · rfl

theorem load_fr {m₀ m : Mem} (hwf : Mem.Wf m₀) {chunk : MemoryChunk} {b : Block} {ofs : Int}
    {v : Val} (h : Fr m₀ m) (hl : Mem.load chunk m₀ b ofs = some v) :
    Mem.load chunk m b ofs = some v := by
  have hv := valid_of_load hwf hl
  exact Mem.load_unchangedOn h hv (fun _ _ _ => by simpa [Mem.validBlock] using hv) hl

/-- `Fr` gives the `Modifies`-style frame on every block of `m₀`. -/
theorem fr_all {m₀ m : Mem} (h : Fr m₀ m) (P : Mem.LocPred) : Mem.UnchangedOn P m₀ m :=
  ⟨h.nextblock, fun b o k p _ hv => h.perm b o k p (by simpa [Mem.validBlock] using hv) hv,
   fun b o _ hv hp => h.contents b o (by simpa [Mem.validBlock] using hv) hv hp⟩

/-! ## Freeing a frame -/

theorem freeList_exists {m : Mem} :
    ∀ (l : List (Block × Int × Int)), (∀ x ∈ l, x.2.1 = 0 ∧ LBlock m x.1 x.2.2) →
      (l.map Prod.fst).Nodup → ∃ m', Mem.freeList m l = some m'
  | [], _, _ => ⟨m, rfl⟩
  | (b, lo, hi) :: l, h, hnd => by
      obtain ⟨rfl, hb⟩ := h _ List.mem_cons_self
      have hr : Mem.rangePerm m b 0 hi .Cur .Freeable = true :=
        (rangePerm_iff m b .Cur .Freeable 0 hi).2 fun o h1 h2 => hb.perm o h1 h2
      simp only [Mem.freeList, Mem.free, hr, if_true]
      simp only [List.map_cons, List.nodup_cons] at hnd
      refine freeList_exists (m := Mem.uncheckedFree m b 0 hi) l (fun x hx => ?_) hnd.2
      obtain ⟨h1, h2⟩ := h x (List.mem_cons_of_mem _ hx)
      refine ⟨h1, h2.pos, fun o o1 o2 => ?_⟩
      have hne : x.1 ≠ b := fun he => hnd.1 (he ▸ List.mem_map_of_mem hx)
      rw [Mem.perm_free_outside hb.pos (show Mem.free m b 0 hi = some _ by
        simp only [Mem.free, hr, if_true]) (.inl hne)]
      exact h2.perm o o1 o2

/-! ## Uninitialised blocks (track `csd-wp3`) -/

/-- The bytes `[0, sz)` of block `b` are readable and uninitialised (`Undef`): a local variable
without initializer at function entry (`alloc_variables`). -/
def UndefAt (m : Mem) (b : Block) (sz : Int) : Prop :=
  Mem.loadbytes m b 0 sz = some (List.replicate sz.toNat .Undef)

theorem getN_init (v : Memval) : ∀ (n : Nat) (p : Int), Mem.getN n p (ZMap.init v) = List.replicate n v
  | 0, _ => rfl
  | n + 1, p => by
      simp only [Mem.getN, List.replicate_succ, getN_init v n (p + 1)]
      simp [ZMap.get, ZMap.init, PMap.get, PMap.init, PTree.empty, PTree.get]

theorem getN_getElem? : ∀ (n : Nat) (p : Int) (c : ZMap Memval) (i : Nat), i < n →
    (Mem.getN n p c)[i]? = some (ZMap.get (p + i) c)
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, p, c, 0, _ => by simp [Mem.getN]
  | n + 1, p, c, i + 1, h => by
      simp only [Mem.getN, List.getElem?_cons_succ]
      rw [getN_getElem? n (p + 1) c i (by omega)]
      congr 2; omega

theorem getN_undef_head : ∀ (n : Nat) (p : Int) (c : ZMap Memval), ZMap.get p c = .Undef →
    0 < n → ∃ l, Mem.getN n p c = .Undef :: l
  | 0, _, _, _, h => absurd h (Nat.lt_irrefl _)
  | n + 1, p, c, hc, _ => ⟨Mem.getN n (p + 1) c, by simp [Mem.getN, hc]⟩

theorem decodeVal_undef (chunk : MemoryChunk) (l : List Memval) :
    decodeVal chunk (.Undef :: l) = .Vundef := by
  cases chunk <;> rfl

/-- A fresh block of size `sz` is uninitialised. -/
theorem undefAt_alloc_same (m : Mem) (hwf : Mem.Wf m) (sz : Int) :
    UndefAt (Mem.alloc m 0 sz).1 m.nextblock sz := by
  have hlb := lblock_alloc_same m hwf sz
  unfold UndefAt Mem.loadbytes
  rw [if_pos ((rangePerm_iff _ _ .Cur .Readable 0 (0 + sz)).2 fun o h1 h2 =>
    perm_of_freeable (hlb.perm o h1 (by omega)))]
  simp only [Mem.alloc]
  rw [LocalStore.pmap_get_set_same hwf.nextblockPos, getN_init]

theorem undefAt_alloc_other {m : Mem} {b : Block} {sz : Int} (h : UndefAt m b sz)
    (hb : Mem.validBlock m b = true) (lo hi : Int) : UndefAt (Mem.alloc m lo hi).1 b sz :=
  Mem.loadbytes_alloc_other m lo hi hb h

theorem undefAt_unchanged {P : Mem.LocPred} {m m' : Mem} {b : Block} {sz : Int}
    (hu : Mem.UnchangedOn P m m') (h : UndefAt m b sz) (hb : Mem.validBlock m b = true)
    (hP : ∀ o, 0 ≤ o → o < sz → P b o) : UndefAt m' b sz :=
  Mem.loadbytes_unchangedOn hu hb (fun i h1 h2 => hP i h1 (by omega)) h

/-- **A load from an uninitialised block** gives `Vundef`. -/
theorem undefAt_load {m : Mem} {b : Block} {sz : Int} (h : UndefAt m b sz) {chunk : MemoryChunk}
    {o : Int} (h0 : 0 ≤ o) (hsz : o + chunk.size ≤ sz) (hal : zdivides chunk.align o = true) :
    Mem.load chunk m b o = some .Vundef := by
  unfold UndefAt Mem.loadbytes at h
  split at h
  · rename_i hr
    simp only [Option.some.injEq] at h
    have hcs : 0 < chunk.size := by cases chunk <;> decide
    have hr' := (rangePerm_iff m b .Cur .Readable 0 (0 + sz)).1 hr
    have hva : Mem.validAccess m chunk b o .Readable = true := by
      simp only [Mem.validAccess, Bool.and_eq_true]
      exact ⟨(rangePerm_iff m b .Cur .Readable o (o + chunk.size)).2 fun x h1 h2 =>
        hr' x (by omega) (by omega), hal⟩
    have hget : ZMap.get o (PMap.get b m.memContents) = .Undef := by
      have := getN_getElem? sz.toNat 0 (PMap.get b m.memContents) o.toNat (by omega)
      rw [h, List.getElem?_replicate] at this
      simp only [show o.toNat < sz.toNat by omega, if_true, Option.some.injEq] at this
      rw [show (0 : Int) + o.toNat = o by omega] at this
      exact this.symm
    obtain ⟨l, hl⟩ := getN_undef_head (sizeChunkNat chunk) o _ hget
      (by cases chunk <;> decide)
    unfold Mem.load
    rw [if_pos hva, hl, decodeVal_undef]
  · cases h

end WP
end CsemDirect
end SafeCompCert
