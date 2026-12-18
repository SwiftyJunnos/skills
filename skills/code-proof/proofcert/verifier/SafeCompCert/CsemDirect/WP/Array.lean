/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.WP.Vocab
import SafeCompCert.CsemDirect.WP.Loc
import SafeCompCert.CsemDirect.WP.Int

/-!
# `CsemWP`: `int` arrays (`ArrayAt`, `ArrayRO`)

Reading and writing the cells of an `int` array through a pointer `(b, ofs)` and an index `i`
(the address computed by C, `Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.ofInts i))`):

* `arrayRO_loadv`, `arrayAt_loadv`: the load of `a[i]`;
* `arrayAt_store`: a store into `a[i]` gives `ArrayAt` of `l.set i v`; `arrayAt_store_exists`;
* `arrayAt_store_other`, `arrayRO_store_other`: stores into other blocks (e.g. locals);
* `arrayAt_unchanged`, `arrayRO_unchanged`: memory changes that leave the array unchanged;
* `arrayRO_loc`, `arrayAt_loc`: an array of the caller's memory, read in a body (`Loc`) outside
  the footprint.
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert

variable {m m' : Mem} {b : Block} {o : Int} {l : List Int}

theorem ArrayAt.toRO (h : ArrayAt m b o l) : ArrayRO m b o l := ⟨h.ints, h.load⟩

theorem ArrayAt.int (h : ArrayAt m b o l) {i : Nat} (hi : i < l.length) : InInt l[i] :=
  h.ints _ (List.getElem_mem hi)

theorem ArrayRO.int (h : ArrayRO m b o l) {i : Nat} (hi : i < l.length) : InInt l[i] :=
  h.ints _ (List.getElem_mem hi)

/-- The byte offset of `a[i]` for an `int` index `i`. -/
theorem index_offset (ofs : Ptrofs) {i : Int} (h0 : 0 ≤ i) (h1 : i ≤ 2147483647) {len : Nat}
    (hi : i.toNat < len) (hb : Ptrofs.unsigned ofs + 4 * len ≤ Ptrofs.maxUnsigned + 1) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.ofInts (Wrd.repr 32 i)))) =
      Ptrofs.unsigned ofs + 4 * ↑i.toNat := by
  have hmax : Ptrofs.maxUnsigned = 18446744073709551615 := by decide
  rw [unsigned_index ofs h0 h1 (by omega), Int.toNat_of_nonneg h0]

/-- `index_offset` in the form produced by the evaluation of `a[i]` (`semAddPtrInt`): the element
size `sizeof ce ty` and the signed conversion `ptrofsOfInt`. -/
theorem index_offset_sz (ofs : Ptrofs) {ce : CompositeEnv} {ty : CType} (hsz : sizeof ce ty = 4)
    {i : Int} (h0 : 0 ≤ i) (h1 : i ≤ 2147483647) {len : Nat}
    (hi : i.toNat < len) (hb : Ptrofs.unsigned ofs + 4 * len ≤ Ptrofs.maxUnsigned + 1) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof ce ty))
      (ptrofsOfInt .Signed (Wrd.repr 32 i)))) = Ptrofs.unsigned ofs + 4 * ↑i.toNat := by
  rw [hsz]; exact index_offset ofs h0 h1 hi hb

theorem arrayRO_loadv {ofs : Ptrofs} (h : ArrayRO m b (Ptrofs.unsigned ofs) l)
    (hb : Ptrofs.unsigned ofs + 4 * l.length ≤ Ptrofs.maxUnsigned + 1) {i : Int} (h0 : 0 ≤ i)
    (h1 : i ≤ 2147483647) (hi : i.toNat < l.length) :
    Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.ofInts (Wrd.repr 32 i))))) = some (.Vint (Wrd.repr 32 l[i.toNat])) := by
  simp only [Mem.loadv]
  rw [index_offset ofs h0 h1 hi hb]
  exact h.load _ hi

theorem arrayAt_loadv {ofs : Ptrofs} (h : ArrayAt m b (Ptrofs.unsigned ofs) l)
    (hb : Ptrofs.unsigned ofs + 4 * l.length ≤ Ptrofs.maxUnsigned + 1) {i : Int} (h0 : 0 ≤ i)
    (h1 : i ≤ 2147483647) (hi : i.toNat < l.length) :
    Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.ofInts (Wrd.repr 32 i))))) = some (.Vint (Wrd.repr 32 l[i.toNat])) :=
  arrayRO_loadv h.toRO hb h0 h1 hi

theorem validAccess_store {sc chunk : MemoryChunk} {b' : Block} {o' : Int} {v : Val}
    {p : Permission} (hs : Mem.store sc m b' o' v = some m') {b : Block} {o : Int}
    (h : Mem.validAccess m chunk b o p = true) : Mem.validAccess m' chunk b o p = true := by
  simp only [Mem.validAccess, Bool.and_eq_true] at h ⊢
  refine ⟨(rangePerm_iff m' b .Cur p _ _).2 fun x h1 h2 => ?_, h.2⟩
  rw [Mem.perm_store hs]
  exact (rangePerm_iff m b .Cur p _ _).1 h.1 x h1 h2

theorem arrayAt_store_exists (h : ArrayAt m b o l) {i : Nat} (hi : i < l.length) (v : Val) :
    ∃ m', Mem.store .Mint32 m b (o + 4 * ↑i) v = some m' :=
  store_exists (h.writable i hi) v

/-- **A store into `a[i]`.** -/
theorem arrayAt_store (h : ArrayAt m b o l) {i : Nat} (hi : i < l.length) {v : Int}
    (hv : IsInt v) (hpos : 1 ≤ b)
    (hs : Mem.store .Mint32 m b (o + 4 * ↑i) (.Vint (Wrd.repr 32 v)) = some m') :
    ArrayAt m' b o (l.set i v) := by
  refine ⟨fun x hx => ?_, fun j hj => ?_, fun j hj => validAccess_store hs
    (h.writable j (by simpa using hj))⟩
  · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h.ints x hx
    · exact hv
  · have hj' : j < l.length := by simpa using hj
    by_cases hij : j = i
    · subst hij
      rw [List.getElem_set_self]
      exact Mem.load_store_same hpos hs
    · rw [List.getElem_set_ne (Ne.symm hij)]
      exact Mem.load_store_other hpos hs (h.load j hj')
        (.inr (by simp only [MemoryChunk.size]; omega))

theorem arrayAt_store_other {chunk : MemoryChunk} {b' : Block} {o' : Int} {v : Val}
    (h : ArrayAt m b o l) (hs : Mem.store chunk m b' o' v = some m') (hpos : 1 ≤ b')
    (hne : b ≠ b') : ArrayAt m' b o l :=
  ⟨h.ints, fun i hi => Mem.load_store_other hpos hs (h.load i hi) (.inl hne),
    fun i hi => validAccess_store hs (h.writable i hi)⟩

/-- `arrayAt_store_other` when the array may be empty (then its block is unconstrained). -/
theorem arrayAt_store_other' {chunk : MemoryChunk} {b' : Block} {o' : Int} {v : Val}
    (h : ArrayAt m b o l) (hs : Mem.store chunk m b' o' v = some m') (hpos : 1 ≤ b')
    (hne : 0 < l.length → b ≠ b') : ArrayAt m' b o l :=
  ⟨h.ints, fun i hi => Mem.load_store_other hpos hs (h.load i hi) (.inl (hne (by omega))),
    fun i hi => validAccess_store hs (h.writable i hi)⟩

theorem arrayRO_store_other {chunk : MemoryChunk} {b' : Block} {o' : Int} {v : Val}
    (h : ArrayRO m b o l) (hs : Mem.store chunk m b' o' v = some m') (hpos : 1 ≤ b')
    (hne : b ≠ b') : ArrayRO m' b o l :=
  ⟨h.ints, fun i hi => Mem.load_store_other hpos hs (h.load i hi) (.inl hne)⟩

theorem arrayRO_unchanged {P : Mem.LocPred} (h : ArrayRO m b o l) (hu : Mem.UnchangedOn P m m')
    (hv : Mem.validBlock m b = true)
    (hP : ∀ x, o ≤ x → x < o + 4 * l.length → P b x) : ArrayRO m' b o l :=
  ⟨h.ints, fun i hi => Mem.load_unchangedOn hu hv
    (fun x h1 h2 => hP x (by omega) (by simp only [MemoryChunk.size] at h2; omega)) (h.load i hi)⟩

theorem arrayAt_unchanged {P : Mem.LocPred} (h : ArrayAt m b o l) (hu : Mem.UnchangedOn P m m')
    (hv : Mem.validBlock m b = true)
    (hP : ∀ x, o ≤ x → x < o + 4 * l.length → P b x) : ArrayAt m' b o l := by
  refine ⟨h.ints, (arrayRO_unchanged h.toRO hu hv hP).load, fun i hi => ?_⟩
  have hw := h.writable i hi
  simp only [Mem.validAccess, Bool.and_eq_true] at hw ⊢
  refine ⟨(rangePerm_iff m' b .Cur _ _ _).2 fun x h1 h2 => ?_, hw.2⟩
  rw [← hu.perm b x .Cur _ (hP x (by omega) (by simp only [MemoryChunk.size] at h2; omega)) hv]
  exact (rangePerm_iff m b .Cur _ _ _).1 hw.1 x h1 h2

/-- The empty array is anywhere. -/
theorem ArrayAt.nil : ArrayAt m b o [] :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

/-- `arrayAt_unchanged` when the array may be empty. -/
theorem arrayAt_unchanged' {P : Mem.LocPred} (h : ArrayAt m b o l) (hu : Mem.UnchangedOn P m m')
    (hv : 0 < l.length → Mem.validBlock m b = true)
    (hP : ∀ x, o ≤ x → x < o + 4 * l.length → P b x) : ArrayAt m' b o l := by
  cases l with
  | nil => exact ArrayAt.nil
  | cons x l => exact arrayAt_unchanged h hu (hv (by simp)) hP

theorem arrayRO_loc {f : Function} {ge : CGenv} {e : CEnv} {m₀ : Mem} {W : Mem.LocPred}
    {vs : List (Option Val)} (hL : Loc ge f e m₀ W m vs) (h : ArrayRO m₀ b o l)
    (hW : ∀ x, o ≤ x → x < o + 4 * l.length → ¬ W b x) : ArrayRO m b o l :=
  ⟨h.ints, fun i hi => loc_load hL (h.load i hi)
    (fun x h1 h2 => hW x (by omega) (by simp only [MemoryChunk.size] at h2; omega))⟩

theorem arrayAt_loc {f : Function} {ge : CGenv} {e : CEnv} {m₀ : Mem} {W : Mem.LocPred}
    {vs : List (Option Val)} (hL : Loc ge f e m₀ W m vs) (h : ArrayAt m₀ b o l)
    (hW : ∀ x, o ≤ x → x < o + 4 * l.length → ¬ W b x) : ArrayAt m b o l :=
  ⟨h.ints, (arrayRO_loc hL h.toRO hW).load, fun i hi => hL.validAccess (h.writable i hi)
    (fun x h1 h2 => hW x (by omega) (by simp only [MemoryChunk.size] at h2; omega))⟩

/-- An array block of the caller's memory lies below the frame. -/
theorem ArrayAt.lt_next {m₀ : Mem} (hwf : Mem.Wf m₀) (h : ArrayAt m₀ b o l) (hl : 0 < l.length) :
    b < m₀.nextblock := by
  have hw := h.writable 0 hl
  simp only [Mem.validAccess, Bool.and_eq_true] at hw
  exact lt_of_perm hwf ((rangePerm_iff m₀ b .Cur _ _ _).1 hw.1 _ (Int.le_refl _)
    (by simp only [MemoryChunk.size]; omega))

theorem ArrayAt.pos {m₀ : Mem} (hwf : Mem.Wf m₀) (h : ArrayAt m₀ b o l) (hl : 0 < l.length) :
    1 ≤ b := by
  have hw := h.writable 0 hl
  simp only [Mem.validAccess, Bool.and_eq_true] at hw
  exact hwf.block_pos_of_perm ((rangePerm_iff m₀ b .Cur _ _ _).1 hw.1 _ (Int.le_refl _)
    (by simp only [MemoryChunk.size]; omega))

/-- A block with a successful `int` load lies below `nextblock`. -/
theorem load_lt_next {m₀ : Mem} (hwf : Mem.Wf m₀) {v : Val}
    (h : Mem.load .Mint32 m₀ b o = some v) : b < m₀.nextblock := by
  unfold Mem.load at h
  split at h
  · rename_i hv
    simp only [Mem.validAccess, Bool.and_eq_true] at hv
    exact lt_of_perm hwf ((rangePerm_iff m₀ b .Cur _ _ _).1 hv.1 _ (Int.le_refl _)
      (by simp only [MemoryChunk.size]; omega))
  · cases h

/-- A read-only array block of the caller's memory lies below the frame. -/
theorem ArrayRO.lt_next {m₀ : Mem} (hwf : Mem.Wf m₀) (h : ArrayRO m₀ b o l) (hl : 0 < l.length) :
    b < m₀.nextblock :=
  load_lt_next hwf (h.load 0 hl)

end WP
end CsemDirect
end SafeCompCert
