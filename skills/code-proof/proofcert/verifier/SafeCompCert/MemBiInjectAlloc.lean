/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.MemBiInject
import CompCert.Common.MemoryProof
import CompCert.Common.MemoryStoreProof

/-!
# Bi-injections: allocation and deallocation

Allocation and deallocation for the exact memory relation `BiInject` of
`SafeCompCert.MemBiInject`, in the two shapes `SimplLocals` produces:

* *parallel* operations (a non-lifted local exists in both memories): the
  bi-injection is extended by the pair of fresh blocks, or the same range is
  freed in both memories;
* *source-only* operations (a lifted local exists only in the source memory):
  the bi-injection is unchanged and the block stays outside the domain of `j`
  and outside the image of `k`.

For parallel operations the reflecting direction (target defined implies
source defined) follows from the symmetry of `BiInject`.  For `freeList`,
source-only entries have no target counterpart, so the reflecting lemma asks
for their permissions explicitly (`BiInject.freeList_reflect`).
-/

namespace SafeCompCert
namespace MemBiInject

open CompCert

/-! ## Allocation on both sides -/

private theorem allocInj_fwd {j k : MemInj} (h : InvPair j k) {nb nbt : Block}
    (hk : k nbt = none) :
    ∀ b b' delta, Mem.allocInj j nb nbt b = some (b', delta) →
      ∃ δ', Mem.allocInj k nbt nb b' = some (b, δ') ∧ DispInv delta δ' ∧ (delta = 0 → δ' = 0) := by
  intro b b' delta hm
  by_cases hb : b = nb
  · subst hb
    rw [Mem.allocInj_new] at hm
    cases hm
    exact ⟨0, Mem.allocInj_new _ _ _, dispInv_zero_zero, fun _ => rfl⟩
  · rw [Mem.allocInj_other _ hb] at hm
    obtain ⟨δ', hk', hd, hz⟩ := h.fwd b b' delta hm
    have hb' : b' ≠ nbt := by
      intro he; subst he; rw [hk] at hk'; cases hk'
    exact ⟨δ', by rw [Mem.allocInj_other _ hb']; exact hk', hd, hz⟩

theorem InvPair.allocInj {j k : MemInj} (h : InvPair j k) {nb nbt : Block}
    (hj : j nb = none) (hk : k nbt = none) :
    InvPair (Mem.allocInj j nb nbt) (Mem.allocInj k nbt nb) :=
  ⟨allocInj_fwd h hk, allocInj_fwd h.symm hj⟩

/-- Parallel allocation of the same bounds: the bi-injection is extended by
the two fresh blocks. -/
theorem BiInject.alloc {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm) (lo hi : Int) :
    BiInject (Mem.allocInj j m.nextblock tm.nextblock) (Mem.allocInj k tm.nextblock m.nextblock)
      (Mem.alloc m lo hi).1 (Mem.alloc tm lo hi).1 :=
  ⟨h.inv.allocInj (h.fwd.freeblocks _ (Mem.fresh_block_alloc m lo hi))
      (h.bwd.freeblocks _ (Mem.fresh_block_alloc tm lo hi)),
    (Mem.alloc_parallel_inject h.wf.nextblockPos h.twf.nextblockPos h.fwd
      (Int.le_refl lo) (Int.le_refl hi)).1,
    (Mem.alloc_parallel_inject h.twf.nextblockPos h.wf.nextblockPos h.bwd
      (Int.le_refl lo) (Int.le_refl hi)).1,
    Mem.wf_alloc m h.wf lo hi, Mem.wf_alloc tm h.twf lo hi⟩

/-- The extended injections only grow. -/
theorem BiInject.alloc_incr {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm) :
    MemInj.Incr j (Mem.allocInj j m.nextblock tm.nextblock) ∧
    MemInj.Incr k (Mem.allocInj k tm.nextblock m.nextblock) :=
  ⟨Mem.allocInj_incr (h.fwd.freeblocks _ (Mem.fresh_block_alloc m 0 0)),
    Mem.allocInj_incr (h.bwd.freeblocks _ (Mem.fresh_block_alloc tm 0 0))⟩

/-! ## Allocation of a lifted (source-only) block -/

/-- Allocating a source block with no target counterpart (a lifted local)
preserves the bi-injection with unchanged injections; the new block is
unmapped. -/
theorem BiInject.alloc_left {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm) (lo hi : Int) :
    BiInject j k (Mem.alloc m lo hi).1 tm ∧ j (Mem.alloc m lo hi).2 = none := by
  have hfresh : j m.nextblock = none := h.fwd.freeblocks _ (Mem.fresh_block_alloc m lo hi)
  obtain ⟨f', hinj, _, hnew, hold⟩ := Mem.alloc_left_unmapped_inject h.fwd lo hi
  have hf' : f' = j := by
    funext b
    by_cases hb : b = (Mem.alloc m lo hi).2
    · rw [hb, hnew]; exact hfresh.symm
    · exact hold b hb
  subst hf'
  exact ⟨⟨h.inv, hinj, Mem.alloc_right_inject h.bwd lo hi,
    Mem.wf_alloc m h.wf lo hi, h.twf⟩, hfresh⟩

/-! ## Freeing: generic facts -/

theorem free_zero_eq {m m' : Mem} {lo hi : Int} (hf : Mem.free m 0 lo hi = some m') :
    m' = m := by
  rw [Mem.free_result hf]
  cases m
  simp only [Mem.uncheckedFree, PMap.set, ptree_set_zero]

theorem wf_free_any {m m' : Mem} (hwf : Mem.Wf m) {b : Block} {lo hi : Int}
    (hf : Mem.free m b lo hi = some m') : Mem.Wf m' := by
  cases b with
  | zero => rw [free_zero_eq hf]; exact hwf
  | succ n => exact Mem.wf_free hwf (Nat.succ_le_succ (Nat.zero_le n)) hf

/-- Freeing an empty range changes nothing observable. -/
theorem free_empty_sameMem {m m' : Mem} {b : Block} {lo hi : Int} (hle : hi ≤ lo)
    (hf : Mem.free m b lo hi = some m') : SameMem m m' := by
  cases b with
  | zero => rw [free_zero_eq hf]; exact ⟨rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩
  | succ n =>
      refine ⟨Mem.nextblock_free hf, ?_, ?_⟩
      · intro b' ofs kd p
        exact Mem.perm_free_outside (Nat.succ_le_succ (Nat.zero_le n)) hf
          (by by_cases hlt : ofs < lo
              · exact .inr (.inl hlt)
              · exact .inr (.inr (by omega)))
      · intro b'; rw [Mem.memContents_free hf]

/-- A free of a non-empty range happens in a positive block. -/
theorem free_block_pos {m m' : Mem} (hwf : Mem.Wf m) {b : Block} {lo hi : Int}
    (hlt : lo < hi) (hf : Mem.free m b lo hi = some m') : 1 ≤ b :=
  hwf.block_pos_of_perm (Mem.rangePerm_first hlt (Mem.free_rangePerm hf))

/-! ## Freeing on both sides -/

private theorem inject_free_pair {j k : MemInj} (hinv : InvPair j k) {m m' tm tm' : Mem}
    {b bt : Block} {lo hi : Int} (hpos : 1 ≤ b) (htpos : 1 ≤ bt)
    (hinj : Mem.Inject j m tm) (hm : j b = some (bt, 0))
    (hf : Mem.free m b lo hi = some m') (htf : Mem.free tm bt lo hi = some tm') :
    Mem.Inject j m' tm' := by
  refine Mem.free_right_inject htpos (Mem.free_left_inject hpos hinj hf) htf ?_
  intro b₁ delta ofs kd p hm₁ hp hin
  have hb := hinv.injective hm₁ hm
  subst hb
  rw [hm] at hm₁
  cases hm₁
  rw [Int.add_zero] at hin
  rw [Mem.perm_free_removed hpos hf hin.1 hin.2] at hp
  cases hp

/-- Parallel free at a mapped block: if the source free is defined then so is
the target free, and the bi-injection is preserved. -/
theorem BiInject.free {j k : MemInj} {m tm m' : Mem} (h : BiInject j k m tm)
    {b bt : Block} (hm : j b = some (bt, 0)) {lo hi : Int}
    (hf : Mem.free m b lo hi = some m') :
    ∃ tm', Mem.free tm bt lo hi = some tm' ∧ BiInject j k m' tm' := by
  have htr : Mem.rangePerm tm bt lo hi .Cur .Freeable = true := by
    rw [← h.rangePerm_eq hm]; exact Mem.free_rangePerm hf
  obtain ⟨tm', htf⟩ : ∃ tm', Mem.free tm bt lo hi = some tm' :=
    ⟨_, by unfold Mem.free; rw [if_pos htr]⟩
  refine ⟨tm', htf, ?_⟩
  have hwf' := wf_free_any h.wf hf
  have htwf' := wf_free_any h.twf htf
  by_cases hlt : lo < hi
  · have hpos := free_block_pos h.wf hlt hf
    have htpos := free_block_pos h.twf hlt htf
    exact ⟨h.inv, inject_free_pair h.inv hpos htpos h.fwd hm hf htf,
      inject_free_pair h.inv.symm htpos hpos h.bwd (h.inv.inv0 hm) htf hf, hwf', htwf'⟩
  · have hle : hi ≤ lo := by omega
    have hs := free_empty_sameMem hle hf
    have hts := free_empty_sameMem hle htf
    exact ⟨h.inv, inject_sameMem h.fwd hs hts, inject_sameMem h.bwd hts hs, hwf', htwf'⟩

theorem BiInject.free_reflect {j k : MemInj} {m tm tm' : Mem} (h : BiInject j k m tm)
    {b bt : Block} (hm : j b = some (bt, 0)) {lo hi : Int}
    (htf : Mem.free tm bt lo hi = some tm') :
    ∃ m', Mem.free m b lo hi = some m' ∧ BiInject j k m' tm' := by
  obtain ⟨m', hf, h'⟩ := h.symm.free (h.inv.inv0 hm) htf
  exact ⟨m', hf, h'.symm⟩

/-! ## Freeing a lifted (source-only) block -/

/-- Freeing an unmapped source block preserves the bi-injection. -/
theorem BiInject.free_left {j k : MemInj} {m tm m' : Mem} (h : BiInject j k m tm)
    {b : Block} (hj : j b = none) {lo hi : Int} (hf : Mem.free m b lo hi = some m') :
    BiInject j k m' tm := by
  cases b with
  | zero => rw [free_zero_eq hf]; exact h
  | succ n =>
      have hpos : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      refine ⟨h.inv, Mem.free_left_inject hpos h.fwd hf, ?_, Mem.wf_free h.wf hpos hf, h.twf⟩
      refine Mem.free_right_inject hpos h.bwd hf ?_
      intro b₁ delta ofs kd p hk _ _
      exact h.inv.not_image hj b₁ delta hk

/-! ## Storing into a lifted (source-only) block -/

/-- A store into a target block outside the image of `f` preserves an
injection into that memory. -/
theorem store_outside_image_inject {f : MemInj} {chunk : MemoryChunk}
    {m₁ m₂ n₂ : Mem} {b : Block} {ofs : Int} {v : Val}
    (hi : Mem.Inject f m₁ m₂) (hs : Mem.store chunk m₂ b ofs v = some n₂)
    (hout : ∀ b₁ delta, f b₁ ≠ some (b, delta)) : Mem.Inject f m₁ n₂ where
  core := {
    perm := by
      intro b₁ b₂ delta ofs' kd p hm hp
      rw [Mem.perm_store hs]
      exact hi.core.perm b₁ b₂ delta ofs' kd p hm hp
    align := hi.core.align
    memval := by
      intro b₁ ofs' b₂ delta hm hp
      have hne : b₂ ≠ b := by
        intro he; subst he; exact hout b₁ delta hm
      rw [Mem.memContents_store_other hs hne]
      exact hi.core.memval b₁ ofs' b₂ delta hm hp }
  freeblocks := hi.freeblocks
  mappedblocks := by
    intro b₁ b₂ delta hm
    rw [Mem.validBlock_store hs]
    exact hi.mappedblocks b₁ b₂ delta hm
  noOverlap := hi.noOverlap
  representable := hi.representable
  permInv := by
    intro b₁ ofs' b₂ delta kd p hm hp
    rw [Mem.perm_store hs] at hp
    exact hi.permInv b₁ ofs' b₂ delta kd p hm hp

/-- Storing into an unmapped source block (a lifted local) preserves the
bi-injection. -/
theorem BiInject.store_left {j k : MemInj} {m tm m' : Mem} (h : BiInject j k m tm)
    {b : Block} (hj : j b = none) {chunk : MemoryChunk} {ofs : Int} {v : Val}
    (hs : Mem.store chunk m b ofs v = some m') : BiInject j k m' tm := by
  refine ⟨h.inv, Mem.store_unmapped_inject h.fwd hs hj,
    store_outside_image_inject h.bwd hs ?_,
    Mem.wf_store h.wf (store_block_pos h.wf hs) hs, h.twf⟩
  intro b₁ delta hk
  exact h.inv.not_image hj b₁ delta hk

/-! ## Free lists -/

/-- Correspondence between the source and target free lists: mapped entries
are freed in both memories (at the renamed block), unmapped entries (lifted
locals) only in the source. -/
inductive FreeListRel (j : MemInj) : List (Block × Int × Int) → List (Block × Int × Int) → Prop
  | nil : FreeListRel j [] []
  | mapped {b bt : Block} {lo hi : Int} {l tl : List (Block × Int × Int)} :
      j b = some (bt, 0) → FreeListRel j l tl →
      FreeListRel j ((b, lo, hi) :: l) ((bt, lo, hi) :: tl)
  | unmapped {b : Block} {lo hi : Int} {l tl : List (Block × Int × Int)} :
      j b = none → FreeListRel j l tl → FreeListRel j ((b, lo, hi) :: l) tl

theorem BiInject.freeList {j k : MemInj} {m tm m' : Mem} (h : BiInject j k m tm)
    {l tl : List (Block × Int × Int)} (hr : FreeListRel j l tl)
    (hf : Mem.freeList m l = some m') :
    ∃ tm', Mem.freeList tm tl = some tm' ∧ BiInject j k m' tm' := by
  induction hr generalizing m tm with
  | nil =>
      simp only [Mem.freeList, Option.some.injEq] at hf
      subst hf
      exact ⟨tm, rfl, h⟩
  | mapped hm _ ih =>
      simp only [Mem.freeList] at hf
      split at hf
      · contradiction
      · rename_i m₁ hf₁
        obtain ⟨tm₁, htf₁, h₁⟩ := h.free hm hf₁
        obtain ⟨tm', htf, h'⟩ := ih h₁ hf
        exact ⟨tm', by simp only [Mem.freeList, htf₁]; exact htf, h'⟩
  | unmapped hj _ ih =>
      simp only [Mem.freeList] at hf
      split at hf
      · contradiction
      · rename_i m₁ hf₁
        exact ih (h.free_left hj hf₁) hf

private theorem rangePerm_free_other {m m' : Mem} {b b' : Block} {lo hi rlo rhi : Int}
    {kd : PermKind} {p : Permission} (hne : b' ≠ b) (hf : Mem.free m b lo hi = some m') :
    Mem.rangePerm m' b' rlo rhi kd p = Mem.rangePerm m b' rlo rhi kd p := by
  cases b with
  | zero => rw [free_zero_eq hf]
  | succ n =>
      exact Mem.rangePerm_free_outside (Nat.succ_le_succ (Nat.zero_le n)) hf
        (fun _ _ _ => .inl hne)

/-- Reflection for free lists: if the target free list succeeds, so does the
source one, provided the source-only entries are freeable in the initial
source memory and the source list frees pairwise distinct blocks.  (Both
facts hold for the variable environment of a `Clight` function: blocks of
distinct variables are distinct, and lifted variables have no address taken,
so nothing can have changed their permissions.) -/
theorem BiInject.freeList_reflect {j k : MemInj} {m tm tm' : Mem} (h : BiInject j k m tm)
    {l tl : List (Block × Int × Int)} (hr : FreeListRel j l tl)
    (hnd : (l.map (·.1)).Nodup)
    (hlift : ∀ b lo hi, (b, lo, hi) ∈ l → j b = none →
      Mem.rangePerm m b lo hi .Cur .Freeable = true)
    (htf : Mem.freeList tm tl = some tm') :
    ∃ m', Mem.freeList m l = some m' ∧ BiInject j k m' tm' := by
  induction hr generalizing m tm with
  | nil =>
      simp only [Mem.freeList, Option.some.injEq] at htf
      subst htf
      exact ⟨m, rfl, h⟩
  | @mapped b bt lo hi l tl hm _ ih =>
      simp only [Mem.freeList] at htf
      split at htf
      · contradiction
      · rename_i tm₁ htf₁
        obtain ⟨m₁, hf₁, h₁⟩ := h.free_reflect hm htf₁
        simp only [List.map_cons, List.nodup_cons] at hnd
        have hlift₁ : ∀ b' lo' hi', (b', lo', hi') ∈ l → j b' = none →
            Mem.rangePerm m₁ b' lo' hi' .Cur .Freeable = true := by
          intro b' lo' hi' hmem hj'
          have hne : b' ≠ b := by
            intro he; subst he
            exact hnd.1 (List.mem_map.mpr ⟨(b', lo', hi'), hmem, rfl⟩)
          rw [rangePerm_free_other hne hf₁]
          exact hlift b' lo' hi' (List.mem_cons_of_mem _ hmem) hj'
        obtain ⟨m', hf, h'⟩ := ih h₁ hnd.2 hlift₁ htf
        exact ⟨m', by simp only [Mem.freeList, hf₁]; exact hf, h'⟩
  | @unmapped b lo hi l tl hj _ ih =>
      have hr₀ := hlift b lo hi List.mem_cons_self hj
      obtain ⟨m₁, hf₁⟩ : ∃ m₁, Mem.free m b lo hi = some m₁ :=
        ⟨_, by unfold Mem.free; rw [if_pos hr₀]⟩
      have h₁ := h.free_left hj hf₁
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hlift₁ : ∀ b' lo' hi', (b', lo', hi') ∈ l → j b' = none →
          Mem.rangePerm m₁ b' lo' hi' .Cur .Freeable = true := by
        intro b' lo' hi' hmem hj'
        have hne : b' ≠ b := by
          intro he; subst he
          exact hnd.1 (List.mem_map.mpr ⟨(b', lo', hi'), hmem, rfl⟩)
        rw [rangePerm_free_other hne hf₁]
        exact hlift b' lo' hi' (List.mem_cons_of_mem _ hmem) hj'
      obtain ⟨m', hf, h'⟩ := ih h₁ hnd.2 hlift₁ htf
      exact ⟨m', by simp only [Mem.freeList, hf₁]; exact hf, h'⟩

end MemBiInject
end SafeCompCert
