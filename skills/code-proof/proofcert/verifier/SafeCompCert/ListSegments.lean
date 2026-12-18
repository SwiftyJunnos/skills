/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
/-!
# Segments and sorted lists of integers (generic lists, core only)

The list layer of the big-step sort contracts (`docs/PLAN_BIGSTEP.md`, P8;
`SafeCsharpminorBigstepArray` for the memory layer):

* `Sorted l`: nondecreasing (`List.Pairwise (· ≤ ·)`, core); permutations
  are core `List.Perm`.  `eq_of_perm_of_sorted`: two sorted permutations of
  each other are equal; `sorted_of_adj`: sorted from adjacent pairs.
* Segments: `seg l lo hi = l[lo..hi)` (`seg_append`, `seg_split3`,
  `mem_seg`, …); `AgreeOut l l' lo hi` (same length, same elements outside
  `[lo, hi)`; `AgreeOut.seg_eq`, `AgreeOut.seg_perm` for nested segments,
  `AgreeOut.seg_perm_of_perm`, `agreeOut_set`); `seg_set_last`;
  `Sorted.seg_getElem`, `sorted_of_length_le_one`, `sorted_pivot`.
-/

namespace SafeCompCert.ListSegments

/-- Nondecreasing. -/
def Sorted (l : List Int) : Prop := l.Pairwise (· ≤ ·)

instance (l : List Int) : Decidable (Sorted l) := inferInstanceAs (Decidable (List.Pairwise _ l))

/-! ## Sorted lists -/

/-- Two sorted permutations of each other are equal. -/
theorem eq_of_perm_of_sorted : ∀ {l₁ l₂ : List Int}, l₁.Perm l₂ → Sorted l₁ → Sorted l₂ → l₁ = l₂
  | [], _, hp, _, _ => List.Perm.nil_eq hp
  | a :: t₁, l₂, hp, h₁, h₂ => by
    cases l₂ with
    | nil => exact absurd (List.Perm.nil_eq hp.symm) (by simp)
    | cons c t₂ =>
      have ha : a ∈ c :: t₂ := hp.subset (List.mem_cons_self ..)
      have hc : c ∈ a :: t₁ := hp.symm.subset (List.mem_cons_self ..)
      have hac : a = c := by
        rcases List.mem_cons.mp ha with h | h
        · exact h
        · rcases List.mem_cons.mp hc with h' | h'
          · exact h'.symm
          · exact Int.le_antisymm ((List.pairwise_cons.mp h₁).1 c h')
              ((List.pairwise_cons.mp h₂).1 a h)
      subst hac
      rw [eq_of_perm_of_sorted (List.Perm.cons_inv hp) (List.pairwise_cons.mp h₁).2
        (List.pairwise_cons.mp h₂).2]

/-- Sorted from adjacent pairs. -/
theorem sorted_of_adj : ∀ {l : List Int},
    (∀ (p : Nat) (h : p + 1 < l.length), l[p] ≤ l[p + 1]) → Sorted l
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    have ih : Sorted (b :: t) := sorted_of_adj (fun p hp => h (p + 1) (by simp at hp ⊢; omega))
    have hab : a ≤ b := h 0 (by simp)
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab
    · exact Int.le_trans hab (List.rel_of_pairwise_cons ih hx)

/-! ## Segments

`seg l lo hi` is `l[lo..hi)`; `AgreeOut l l' lo hi`: `l'` has the length of
`l` and the same elements outside `[lo, hi)`.  The contracts of the
recursive sorts (`Testing.BigstepSortsQuick`, `Testing.BigstepSortsMerge`)
are stated on the whole array with these: sorted segment, permutation of
the segment, the rest unchanged. -/

/-- The segment `l[lo..hi)` (definitionally core `List.extract l lo hi`). -/
def seg {α : Type} (l : List α) (lo hi : Nat) : List α := (l.drop lo).take (hi - lo)

theorem seg_eq_extract {α : Type} (l : List α) (lo hi : Nat) : seg l lo hi = l.extract lo hi :=
  rfl

theorem length_seg {α : Type} (l : List α) {lo hi : Nat} (h : hi ≤ l.length) :
    (seg l lo hi).length = hi - lo := by
  simp only [seg, List.length_take, List.length_drop]; omega

theorem getElem_seg {α : Type} {l : List α} {lo hi i : Nat} (h : i < (seg l lo hi).length) :
    (seg l lo hi)[i] =
      l[lo + i]'(by simp only [seg, List.length_take, List.length_drop] at h; omega) := by
  simp only [seg, List.getElem_take, List.getElem_drop]

theorem seg_self {α : Type} (l : List α) (lo : Nat) : seg l lo lo = [] := by
  simp [seg]

theorem seg_full {α : Type} (l : List α) : seg l 0 l.length = l := by
  simp [seg]

/-- Splitting a segment. -/
theorem seg_append {α : Type} (l : List α) {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    seg l lo hi = seg l lo mid ++ seg l mid hi := by
  simp only [seg]
  rw [show hi - lo = (mid - lo) + (hi - mid) by omega, List.take_add, List.drop_drop,
    show lo + (mid - lo) = mid by omega]

theorem seg_single {α : Type} {l : List α} {p : Nat} (h : p < l.length) :
    seg l p (p + 1) = [l[p]] := by
  simp only [seg, Nat.add_sub_cancel_left]
  rw [List.drop_eq_getElem_cons h]; rfl

/-- A segment, with the element at `p ∈ [lo, hi)` singled out. -/
theorem seg_split3 {α : Type} {l : List α} {lo p hi : Nat} (h1 : lo ≤ p) (h2 : p < hi)
    (h : p < l.length) : seg l lo hi = seg l lo p ++ l[p] :: seg l (p + 1) hi := by
  rw [seg_append l h1 (Nat.le_of_lt h2), seg_append l (Nat.le_succ p) h2, seg_single h]; rfl

theorem mem_seg {α : Type} {l : List α} {lo hi : Nat} {x : α} :
    x ∈ seg l lo hi ↔ ∃ (q : Nat) (h : q < l.length), lo ≤ q ∧ q < hi ∧ l[q] = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi', rfl⟩
    have : i < hi - lo ∧ lo + i < l.length := by
      simp only [seg, List.length_take, List.length_drop] at hi'; omega
    exact ⟨lo + i, this.2, by omega, by omega, (getElem_seg hi').symm⟩
  · rintro ⟨q, hq, h1, h2, rfl⟩
    have hi' : q - lo < (seg l lo hi).length := by
      simp only [seg, List.length_take, List.length_drop]; omega
    exact ⟨q - lo, hi', by rw [getElem_seg]; congr 1; omega⟩

theorem getElem_mem_seg {α : Type} {l : List α} {lo hi q : Nat} (h1 : lo ≤ q) (h2 : q < hi)
    (hq : q < l.length) : l[q] ∈ seg l lo hi :=
  mem_seg.mpr ⟨q, hq, h1, h2, rfl⟩

/-- `l'` has the length of `l` and agrees with it outside `[lo, hi)`. -/
def AgreeOut {α : Type} (l l' : List α) (lo hi : Nat) : Prop :=
  l'.length = l.length ∧
    ∀ (i : Nat) (h : i < l.length) (h' : i < l'.length), (i < lo ∨ hi ≤ i) → l'[i] = l[i]

theorem AgreeOut.refl {α : Type} (l : List α) (lo hi : Nat) : AgreeOut l l lo hi :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

theorem AgreeOut.trans {α : Type} {l₁ l₂ l₃ : List α} {lo hi : Nat} (h₁ : AgreeOut l₁ l₂ lo hi)
    (h₂ : AgreeOut l₂ l₃ lo hi) : AgreeOut l₁ l₃ lo hi :=
  ⟨h₂.1.trans h₁.1, fun i h h' hout => by
    rw [h₂.2 i (by rw [h₁.1]; exact h) h' hout, h₁.2 i h (by rw [h₁.1]; exact h) hout]⟩

theorem AgreeOut.mono {α : Type} {l l' : List α} {lo hi lo' hi' : Nat} (h : AgreeOut l l' lo hi)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : AgreeOut l l' lo' hi' :=
  ⟨h.1, fun i hi hi' hout => h.2 i hi hi' (by omega)⟩

/-- The segments outside the changed range are equal. -/
theorem AgreeOut.seg_eq {α : Type} {l l' : List α} {lo hi : Nat} (h : AgreeOut l l' lo hi)
    {a b : Nat} (hab : b ≤ lo ∨ hi ≤ a) : seg l' a b = seg l a b := by
  have hl : (seg l' a b).length = (seg l a b).length := by
    simp only [seg, List.length_take, List.length_drop, h.1]
  apply List.ext_getElem hl
  intro i h1 h2
  have : i < b - a ∧ a + i < l.length := by
    simp only [seg, List.length_take, List.length_drop] at h2; omega
  rw [getElem_seg, getElem_seg]
  exact h.2 _ this.2 (by rw [h.1]; exact this.2) (by omega)

/-- **Nested segments**: a permutation of `l[a..b)`, the rest unchanged, is a
    permutation of `l[lo..hi) ⊇ l[a..b)`. -/
theorem AgreeOut.seg_perm {α : Type} {l l' : List α} {a b lo hi : Nat} (h : AgreeOut l l' a b)
    (hp : (seg l' a b).Perm (seg l a b)) (h1 : lo ≤ a) (h2 : a ≤ b) (h3 : b ≤ hi) :
    (seg l' lo hi).Perm (seg l lo hi) := by
  rw [seg_append l' h1 (Nat.le_trans h2 h3), seg_append l' h2 h3,
    seg_append l h1 (Nat.le_trans h2 h3),
    seg_append l h2 h3, h.seg_eq (.inl (Nat.le_refl a)), h.seg_eq (.inr (Nat.le_refl b))]
  exact ((hp.append_right _).append_left _)

/-- A permutation of the whole list that agrees with it outside `[lo, hi)`
    permutes the segment `[lo, hi)`. -/
theorem AgreeOut.seg_perm_of_perm {α : Type} {l l' : List α} {lo hi : Nat}
    (h : AgreeOut l l' lo hi) (hp : l'.Perm l) (h1 : lo ≤ hi) (h2 : hi ≤ l.length) :
    (seg l' lo hi).Perm (seg l lo hi) := by
  have e : ∀ k : List α, k.length = l.length →
      k = seg k 0 lo ++ (seg k lo hi ++ seg k hi l.length) := fun k hk => by
    rw [← seg_append k h1 h2, ← seg_append k (Nat.zero_le lo) (Nat.le_trans h1 h2), ← hk,
      seg_full]
  have hp' : (seg l' 0 lo ++ (seg l' lo hi ++ seg l' hi l.length)).Perm
      (seg l 0 lo ++ (seg l lo hi ++ seg l hi l.length)) := by
    rw [← e l' h.1, ← e l rfl]; exact hp
  rw [h.seg_eq (.inl (Nat.le_refl lo)), h.seg_eq (.inr (Nat.le_refl hi))] at hp'
  exact (List.perm_append_right_iff _).mp ((List.perm_append_left_iff _).mp hp')

/-- Writing a cell of `[lo, hi)` keeps the rest. -/
theorem agreeOut_set {α : Type} (l : List α) {k lo hi : Nat} (x : α) (h1 : lo ≤ k) (h2 : k < hi) :
    AgreeOut l (l.set k x) lo hi :=
  ⟨List.length_set .., fun i _ _ hout => by rw [List.getElem_set_ne (by omega)]⟩

/-- Writing the cell just after a segment extends it. -/
theorem seg_set_last {α : Type} {l : List α} {lo k : Nat} (x : α) (h1 : lo ≤ k)
    (h2 : k < l.length) : seg (l.set k x) lo (k + 1) = seg l lo k ++ [x] := by
  rw [seg_append _ h1 (Nat.le_succ k), seg_single (by rw [List.length_set]; exact h2),
    (agreeOut_set l x (Nat.le_refl k) (Nat.lt_succ_self k)).seg_eq (.inl (Nat.le_refl k))]
  simp

/-- The elements of a sorted segment, by index. -/
theorem Sorted.seg_getElem {l : List Int} {lo hi : Nat} (h : Sorted (seg l lo hi)) {p q : Nat}
    (h1 : lo ≤ p) (h2 : p ≤ q) (h3 : q < hi) (hq : q < l.length) :
    l[p]'(Nat.lt_of_le_of_lt h2 hq) ≤ l[q] := by
  rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
  · exact Int.le_refl _
  · have hl : (seg l lo hi).length = min (hi - lo) (l.length - lo) := by
      simp only [seg, List.length_take, List.length_drop]
    have := List.pairwise_iff_getElem.mp h (p - lo) (q - lo) (by rw [hl]; omega)
      (by rw [hl]; omega) (by omega)
    rw [getElem_seg, getElem_seg] at this
    have e1 : lo + (p - lo) = p := by omega
    have e2 : lo + (q - lo) = q := by omega
    simp only [e1, e2] at this
    exact this

/-- A sorted list around a pivot. -/
theorem sorted_pivot {A C : List Int} {x : Int} (hA : Sorted A) (hC : Sorted C)
    (hAx : ∀ a ∈ A, a ≤ x) (hxC : ∀ c ∈ C, x ≤ c) : Sorted (A ++ x :: C) := by
  refine List.pairwise_append.mpr ⟨hA, List.pairwise_cons.mpr ⟨hxC, hC⟩, fun a ha c hc => ?_⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hAx a ha
  · exact Int.le_trans (hAx a ha) (hxC c hc)

/-- A list of length at most one is sorted. -/
theorem sorted_of_length_le_one {l : List Int} (h : l.length ≤ 1) : Sorted l :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij => absurd hij (by omega)

end SafeCompCert.ListSegments
