/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Memory.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Memory.v`, verbatim:

(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*          Sandrine Blazy, ENSIIE and INRIA Paris-Rocquencourt        *)
(*          with contributions from Andrew Appel, Rob Dockins,         *)
(*          and Gordon Stewart (Princeton University)                  *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the GNU Lesser General Public License as        *)
(*  published by the Free Software Foundation, either version 2.1 of   *)
(*  the License, or  (at your option) any later version.               *)
(*  This file is also distributed under the terms of the               *)
(*  INRIA Non-Commercial License Agreement.                            *)
(*                                                                     *)
(* *********************************************************************)

MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file was translated from Coq into Lean 4
and modified (adapted to Lean 4, with definitions and proofs added or changed for the port) for
the CompCert port of the development repository of this package; changes made
from 2026-09-26 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.MemoryAllocProof

/-! Preservation of full memory injections by mutating memory operations. -/

namespace CompCert
namespace Mem

private theorem pmap_get_set_same_inject {A : Type} {p : Positive} (hp : 1 ≤ p)
    (v : A) (m : PMap A) : PMap.get p (PMap.set p v m) = v := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_same hp]
  simp

private theorem pmap_get_set_ne_inject {A : Type} {p q : Positive} (hne : p ≠ q)
    (v : A) (m : PMap A) : PMap.get p (PMap.set q v m) = PMap.get p m := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_ne hne]

private theorem perm_alloc_new {m : Mem} {lo hi ofs : Int} {k : PermKind}
    {p : Permission} (hpos : 1 ≤ m.nextblock) (hlo : lo ≤ ofs) (hhi : ofs < hi) :
    Mem.perm (Mem.alloc m lo hi).1 m.nextblock ofs k p = true := by
  simp only [Mem.alloc, Mem.perm]
  rw [pmap_get_set_same_inject hpos]
  simp only [hlo, hhi, and_self, if_pos, permOrder', Permission.order]
  cases p <;> decide

private theorem perm_alloc_new_inv {m : Mem} {lo hi ofs : Int} {k : PermKind}
    {p : Permission} (hpos : 1 ≤ m.nextblock)
    (hp : Mem.perm (Mem.alloc m lo hi).1 m.nextblock ofs k p = true) :
    lo ≤ ofs ∧ ofs < hi := by
  simp only [Mem.alloc, Mem.perm] at hp
  rw [pmap_get_set_same_inject hpos] at hp
  split at hp
  · rename_i hr
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hr
  · simp [permOrder'] at hp

private theorem contents_alloc_new {m : Mem} {lo hi : Int} (hpos : 1 ≤ m.nextblock)
    (ofs : Int) :
    ZMap.get ofs (PMap.get m.nextblock (Mem.alloc m lo hi).1.memContents) =
      Memval.Undef := by
  simp only [Mem.alloc]
  rw [pmap_get_set_same_inject hpos]
  simp [ZMap.init, ZMap.get, PMap.init, PMap.get, PTree.empty, PTree.get]

private theorem mapped_source_ne_nextblock_inject {f : MemInj} {m₁ m₂ : Mem}
    (hinj : Mem.Inject f m₁ m₂) {b₁ b₂ : Block} {delta : Int}
    (hm : f b₁ = some (b₂, delta)) : b₁ ≠ m₁.nextblock := by
  intro heq
  subst b₁
  have hv := validBlock_inject_source hinj hm
  have hf := fresh_block_alloc m₁ 0 0
  simp only [alloc_result] at hf
  rw [hf] at hv
  contradiction

private theorem mapped_target_ne_nextblock_inject {f : MemInj} {m₁ m₂ : Mem}
    (hinj : Mem.Inject f m₁ m₂) {b₁ b₂ : Block} {delta : Int}
    (hm : f b₁ = some (b₂, delta)) : b₂ ≠ m₂.nextblock := by
  intro heq
  subst b₂
  have hv := validBlock_inject_target hinj hm
  have hf := fresh_block_alloc m₂ 0 0
  simp only [alloc_result] at hf
  rw [hf] at hv
  contradiction

/-- Extend an injection by mapping one fresh source block at displacement 0. -/
def allocInj (f : MemInj) (b₁ b₂ : Block) : MemInj := fun b =>
  if b = b₁ then some (b₂, 0) else f b

@[simp] theorem allocInj_new (f : MemInj) (b₁ b₂ : Block) :
    allocInj f b₁ b₂ b₁ = some (b₂, 0) := by
  simp [allocInj]

theorem allocInj_other (f : MemInj) {b b₁ b₂ : Block} (hne : b ≠ b₁) :
    allocInj f b₁ b₂ b = f b := by
  simp [allocInj, hne]

theorem allocInj_incr {f : MemInj} {b₁ b₂ : Block} (hfresh : f b₁ = none) :
    MemInj.Incr f (allocInj f b₁ b₂) := by
  intro b b' delta hm
  by_cases heq : b = b₁
  · subst b
    rw [hfresh] at hm
    contradiction
  · simpa [allocInj, heq] using hm

theorem allocInj_separated {f : MemInj} {m₁ m₂ : Mem} {b₁ b₂ : Block}
    (hfresh₁ : Mem.validBlock m₁ b₁ = false)
    (hfresh₂ : Mem.validBlock m₂ b₂ = false) :
    InjectSeparated f (allocInj f b₁ b₂) m₁ m₂ := by
  intro b b' delta hnone hm
  by_cases heq : b = b₁
  · subst b
    simp only [allocInj_new, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨hfresh₁, hfresh₂⟩
  · rw [allocInj_other f heq] at hm
    rw [hnone] at hm
    contradiction

/-- Allocating only in the target preserves all existing mappings. -/
theorem alloc_right_inject {f : MemInj} {m₁ m₂ : Mem}
    (hinj : Mem.Inject f m₁ m₂) (lo hi : Int) :
    Mem.Inject f m₁ (Mem.alloc m₂ lo hi).1 := by
  let hu := alloc_unchangedOn (fun _ _ => True) m₂ lo hi
  refine {
    core := ?_
    freeblocks := hinj.freeblocks
    mappedblocks := ?_
    noOverlap := hinj.noOverlap
    representable := hinj.representable
    permInv := ?_ }
  · refine {
      perm := ?_
      align := hinj.core.align
      memval := ?_ }
    · intro b₁ b₂ delta ofs k p hm hp
      have hv := validBlock_inject_target hinj hm
      exact perm_unchangedOn hu True.intro hv
        (hinj.core.perm b₁ b₂ delta ofs k p hm hp)
    · intro b₁ ofs b₂ delta hm hp
      have hv := validBlock_inject_target hinj hm
      have hp₂ := hinj.core.perm b₁ b₂ delta ofs .Cur .Readable hm hp
      rw [hu.contents b₂ (ofs + delta) True.intro hv hp₂]
      exact hinj.core.memval b₁ ofs b₂ delta hm hp
  · intro b b' delta hm
    exact validBlock_unchangedOn hu (hinj.mappedblocks b b' delta hm)
  · intro b₁ ofs b₂ delta k p hm hp
    have hv := validBlock_inject_target hinj hm
    exact hinj.permInv b₁ ofs b₂ delta k p hm
      (perm_unchangedOn_inv hu True.intro hv hp)

/-- Parallel allocations extend an injection by mapping the two fresh blocks
at displacement zero.  Positivity is explicit because it is a proof field of
CompCert memories but not of the executable Lean record. -/
theorem alloc_parallel_inject {f : MemInj} {m₁ m₂ : Mem}
    {lo₁ hi₁ lo₂ hi₂ : Int}
    (hpos₁ : 1 ≤ m₁.nextblock) (hpos₂ : 1 ≤ m₂.nextblock)
    (hinj : Mem.Inject f m₁ m₂) (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    let f' := allocInj f m₁.nextblock m₂.nextblock
    Mem.Inject f' (Mem.alloc m₁ lo₁ hi₁).1 (Mem.alloc m₂ lo₂ hi₂).1 ∧
      MemInj.Incr f f' ∧
      f' (Mem.alloc m₁ lo₁ hi₁).2 =
        some ((Mem.alloc m₂ lo₂ hi₂).2, 0) ∧
      (∀ b, b ≠ (Mem.alloc m₁ lo₁ hi₁).2 → f' b = f b) ∧
      InjectSeparated f f' m₁ m₂ := by
  dsimp only
  let f' := allocInj f m₁.nextblock m₂.nextblock
  have hfresh : f m₁.nextblock = none :=
    hinj.freeblocks m₁.nextblock (by simpa only [alloc_result] using
      (fresh_block_alloc m₁ lo₁ hi₁))
  have hincr : MemInj.Incr f f' := allocInj_incr hfresh
  have hsep : InjectSeparated f f' m₁ m₂ :=
    allocInj_separated
      (by simpa only [alloc_result] using (fresh_block_alloc m₁ lo₁ hi₁))
      (by simpa only [alloc_result] using (fresh_block_alloc m₂ lo₂ hi₂))
  refine ⟨?_, hincr, ?_, ?_, hsep⟩
  · refine {
      core := ?_
      freeblocks := ?_
      mappedblocks := ?_
      noOverlap := ?_
      representable := ?_
      permInv := ?_ }
    · refine {
        perm := ?_
        align := ?_
        memval := ?_ }
      · intro b₁ b₂ delta ofs k p hm hp
        by_cases hnew : b₁ = m₁.nextblock
        · subst b₁
          simp only [f', allocInj_new, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          rcases perm_alloc_new_inv hpos₁ hp with ⟨hofslo, hofshi⟩
          have hlo' : lo₂ ≤ ofs := by omega
          have hhi' : ofs < hi₂ := by omega
          simpa only [Int.add_zero] using
            (perm_alloc_new hpos₂ hlo' hhi')
        · rw [allocInj_other f hnew] at hm
          have htnew := mapped_target_ne_nextblock_inject hinj hm
          rw [perm_alloc_other m₁ lo₁ hi₁ hnew] at hp
          rw [perm_alloc_other m₂ lo₂ hi₂ htnew]
          exact hinj.core.perm b₁ b₂ delta ofs k p hm hp
      · intro b₁ b₂ delta chunk ofs p hm hr
        by_cases hnew : b₁ = m₁.nextblock
        · subst b₁
          simp only [f', allocInj_new, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          cases chunk <;> decide
        · rw [allocInj_other f hnew] at hm
          rw [rangePerm_alloc_other m₁ lo₁ hi₁ hnew] at hr
          exact hinj.core.align b₁ b₂ delta chunk ofs p hm hr
      · intro b₁ ofs b₂ delta hm hp
        by_cases hnew : b₁ = m₁.nextblock
        · subst b₁
          simp only [f', allocInj_new, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          rw [contents_alloc_new hpos₁, contents_alloc_new hpos₂]
          exact Memval.Inject.undef _
        · rw [allocInj_other f hnew] at hm
          have htnew := mapped_target_ne_nextblock_inject hinj hm
          rw [perm_alloc_other m₁ lo₁ hi₁ hnew] at hp
          rw [memContents_alloc_other m₁ lo₁ hi₁ hnew]
          rw [memContents_alloc_other m₂ lo₂ hi₂ htnew]
          exact Memval.inject_incr hincr (hinj.core.memval b₁ ofs b₂ delta hm hp)
    · intro b hv
      by_cases hnew : b = m₁.nextblock
      · subst b
        have hvalid := valid_new_block_alloc m₁ lo₁ hi₁
        simp only [alloc_result] at hvalid
        rw [hv] at hvalid
        contradiction
      · rw [allocInj_other f hnew]
        apply hinj.freeblocks b
        cases hold : Mem.validBlock m₁ b with
        | false => rfl
        | true =>
            have hvalid := validBlock_alloc_old m₁ lo₁ hi₁ hold
            rw [hv] at hvalid
            contradiction
    · intro b b' delta hm
      by_cases hnew : b = m₁.nextblock
      · subst b
        simp only [f', allocInj_new, Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simpa only [alloc_result] using valid_new_block_alloc m₂ lo₂ hi₂
      · rw [allocInj_other f hnew] at hm
        exact validBlock_alloc_old m₂ lo₂ hi₂
          (hinj.mappedblocks b b' delta hm)
    · intro b₁ b₁' delta₁ b₂ b₂' delta₂ ofs₁ ofs₂ hneq hm₁ hm₂ hp₁ hp₂
      by_cases hnew₁ : b₁ = m₁.nextblock
      · subst b₁
        simp only [f', allocInj_new, Option.some.injEq, Prod.mk.injEq] at hm₁
        rcases hm₁ with ⟨rfl, rfl⟩
        have hnew₂ : b₂ ≠ m₁.nextblock := Ne.symm hneq
        rw [allocInj_other f hnew₂] at hm₂
        exact Or.inl (Ne.symm (mapped_target_ne_nextblock_inject hinj hm₂))
      · rw [allocInj_other f hnew₁] at hm₁
        by_cases hnew₂ : b₂ = m₁.nextblock
        · subst b₂
          simp only [f', allocInj_new, Option.some.injEq, Prod.mk.injEq] at hm₂
          rcases hm₂ with ⟨rfl, rfl⟩
          exact Or.inl (mapped_target_ne_nextblock_inject hinj hm₁)
        · rw [allocInj_other f hnew₂] at hm₂
          rw [perm_alloc_other m₁ lo₁ hi₁ hnew₁] at hp₁
          rw [perm_alloc_other m₁ lo₁ hi₁ hnew₂] at hp₂
          exact hinj.noOverlap b₁ b₁' delta₁ b₂ b₂' delta₂ ofs₁ ofs₂
            hneq hm₁ hm₂ hp₁ hp₂
    · intro b b' delta ofs hm hp
      by_cases hnew : b = m₁.nextblock
      · subst b
        simp only [f', allocInj_new, Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simp only [Int.add_zero]
        refine ⟨Int.le_refl 0, ?_, ?_⟩
        · simp only [Ptrofs.unsigned, Wrd.unsigned]
          exact Int.ofNat_nonneg _
        simp only [Ptrofs.unsigned, Wrd.unsigned, Ptrofs.maxUnsigned,
          Wrd.maxUnsigned, Wrd.modulus, twoPowerNat]
        omega
      · rw [allocInj_other f hnew] at hm
        rcases hp with hp | hp
        · rw [perm_alloc_other m₁ lo₁ hi₁ hnew] at hp
          exact hinj.representable b b' delta ofs hm (Or.inl hp)
        · rw [perm_alloc_other m₁ lo₁ hi₁ hnew] at hp
          exact hinj.representable b b' delta ofs hm (Or.inr hp)
    · intro b₁ ofs b₂ delta k p hm hp
      by_cases hnew : b₁ = m₁.nextblock
      · subst b₁
        simp only [f', allocInj_new, Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simp only [Int.add_zero] at hp
        by_cases hr : lo₁ ≤ ofs ∧ ofs < hi₁
        · exact Or.inl (perm_alloc_new hpos₁ hr.1 hr.2)
        · right
          cases hsource : Mem.perm (Mem.alloc m₁ lo₁ hi₁).1
              m₁.nextblock ofs .Max .Nonempty with
          | false => rfl
          | true =>
              have := perm_alloc_new_inv hpos₁ hsource
              exact absurd this hr
      · rw [allocInj_other f hnew] at hm
        have htnew := mapped_target_ne_nextblock_inject hinj hm
        rw [perm_alloc_other m₂ lo₂ hi₂ htnew] at hp
        rcases hinj.permInv b₁ ofs b₂ delta k p hm hp with hold | hold
        · left
          rwa [perm_alloc_other m₁ lo₁ hi₁ hnew]
        · right
          rwa [perm_alloc_other m₁ lo₁ hi₁ hnew]
  · simpa only [alloc_result, f', allocInj_new]
  · intro b hne
    exact allocInj_other f (by simpa only [alloc_result] using hne)

private theorem rangePerm_free_inv_inject {m m' : Mem} {freed b : Block}
    {freeLo freeHi : Int} (hpos : 1 ≤ freed)
    (hf : Mem.free m freed freeLo freeHi = some m')
    (lo hi : Int) (k : PermKind) (p : Permission)
    (hr : Mem.rangePerm m' b lo hi k p = true) :
    Mem.rangePerm m b lo hi k p = true := by
  rw [Mem.rangePerm] at hr ⊢
  split at hr
  · rename_i hlt
    split
    · simp only [Bool.and_eq_true] at hr ⊢
      exact ⟨perm_free_inv hpos hf hr.1,
        rangePerm_free_inv_inject hpos hf (lo + 1) hi k p hr.2⟩
    · rename_i hn; omega
  · rename_i hn
    split
    · rename_i hlt; omega
    · rfl
termination_by (hi - lo).toNat
decreasing_by omega

/-- Freeing on the source side preserves an injection. -/
theorem free_left_inject {f : MemInj} {m₁ m₁' m₂ : Mem}
    {b : Block} {lo hi : Int} (hpos : 1 ≤ b)
    (hinj : Mem.Inject f m₁ m₂)
    (hf : Mem.free m₁ b lo hi = some m₁') :
    Mem.Inject f m₁' m₂ := by
  refine {
    core := ?_
    freeblocks := ?_
    mappedblocks := hinj.mappedblocks
    noOverlap := ?_
    representable := ?_
    permInv := ?_ }
  · refine {
      perm := ?_
      align := ?_
      memval := ?_ }
    · intro b₁ b₂ delta ofs k p hm hp
      exact hinj.core.perm b₁ b₂ delta ofs k p hm (perm_free_inv hpos hf hp)
    · intro b₁ b₂ delta chunk ofs p hm hr
      exact hinj.core.align b₁ b₂ delta chunk ofs p hm
        (rangePerm_free_inv_inject hpos hf ofs (ofs + chunk.size) .Max p hr)
    · intro b₁ ofs b₂ delta hm hp
      rw [memContents_free hf]
      exact hinj.core.memval b₁ ofs b₂ delta hm (perm_free_inv hpos hf hp)
  · intro b' hv
    apply hinj.freeblocks b'
    unfold Mem.validBlock at hv ⊢
    rwa [nextblock_free hf] at hv
  · intro b₁ b₁' delta₁ b₂ b₂' delta₂ ofs₁ ofs₂ hne hm₁ hm₂ hp₁ hp₂
    exact hinj.noOverlap b₁ b₁' delta₁ b₂ b₂' delta₂ ofs₁ ofs₂
      hne hm₁ hm₂ (perm_free_inv hpos hf hp₁) (perm_free_inv hpos hf hp₂)
  · intro b₁ b₂ delta ofs hm hp
    apply hinj.representable b₁ b₂ delta ofs hm
    rcases hp with hp | hp
    · exact Or.inl (perm_free_inv hpos hf hp)
    · exact Or.inr (perm_free_inv hpos hf hp)
  · intro b₁ ofs b₂ delta k p hm hp
    rcases hinj.permInv b₁ ofs b₂ delta k p hm hp with hold | hnold
    · by_cases heq : b₁ = b
      · subst b₁
        by_cases hlo : lo ≤ ofs
        · by_cases hhi : ofs < hi
          · right
            exact perm_free_removed hpos hf hlo hhi
          · left
            rwa [perm_free_outside hpos hf (Or.inr (Or.inr (by omega)))]
        · left
          rwa [perm_free_outside hpos hf (Or.inr (Or.inl (by omega)))]
      · left
        rwa [perm_free_outside hpos hf (Or.inl heq)]
    · right
      cases hpost : Mem.perm m₁' b₁ ofs .Max .Nonempty with
      | false => rfl
      | true =>
          have hold' := perm_free_inv hpos hf hpost
          rw [hnold] at hold'
          contradiction

/-- Iterated source-side frees preserve an injection.  Positivity of every
freed block is explicit because Lean's executable memory record erases the
corresponding CompCert invariant. -/
theorem freeList_left_inject {f : MemInj} {m₁ m₁' m₂ : Mem}
    {l : List (Block × Int × Int)}
    (hpos : ∀ b lo hi, (b, lo, hi) ∈ l → 1 ≤ b)
    (hinj : Mem.Inject f m₁ m₂)
    (hf : Mem.freeList m₁ l = some m₁') :
    Mem.Inject f m₁' m₂ := by
  induction l generalizing m₁ with
  | nil =>
      simp only [Mem.freeList, Option.some.injEq] at hf
      subst m₁'
      exact hinj
  | cons item tail ih =>
      rcases item with ⟨b, lo, hi⟩
      simp only [Mem.freeList] at hf
      cases hstep : Mem.free m₁ b lo hi with
      | none => simp [hstep] at hf
      | some mnext =>
          rw [hstep] at hf
          apply ih
          · intro b' lo' hi' hmem
            exact hpos b' lo' hi' (by simp [hmem])
          · exact free_left_inject (hpos b lo hi (by simp)) hinj hstep
          · exact hf

/-- Freeing a target range that is unreachable from permitted source bytes
preserves the injection. -/
theorem free_right_inject {f : MemInj} {m₁ m₂ m₂' : Mem}
    {freed : Block} {lo hi : Int} (hpos : 1 ≤ freed)
    (hinj : Mem.Inject f m₁ m₂)
    (hf : Mem.free m₂ freed lo hi = some m₂')
    (hout : ∀ b₁ delta ofs k p,
      f b₁ = some (freed, delta) →
      Mem.perm m₁ b₁ ofs k p = true →
      ¬ (lo ≤ ofs + delta ∧ ofs + delta < hi)) :
    Mem.Inject f m₁ m₂' := by
  refine {
    core := ?_
    freeblocks := hinj.freeblocks
    mappedblocks := ?_
    noOverlap := hinj.noOverlap
    representable := hinj.representable
    permInv := ?_ }
  · refine {
      perm := ?_
      align := hinj.core.align
      memval := ?_ }
    · intro b₁ b₂ delta ofs k p hm hp
      have hp₂ := hinj.core.perm b₁ b₂ delta ofs k p hm hp
      by_cases heq : b₂ = freed
      · subst b₂
        have hn := hout b₁ delta ofs k p hm hp
        have hsep : ofs + delta < lo ∨ hi ≤ ofs + delta := by omega
        rwa [perm_free_outside hpos hf (Or.inr hsep)]
      · rwa [perm_free_outside hpos hf (Or.inl heq)]
    · intro b₁ ofs b₂ delta hm hp
      rw [memContents_free hf]
      exact hinj.core.memval b₁ ofs b₂ delta hm hp
  · intro b b' delta hm
    have hv := hinj.mappedblocks b b' delta hm
    unfold Mem.validBlock at hv ⊢
    rwa [nextblock_free hf]
  · intro b₁ ofs b₂ delta k p hm hp
    exact hinj.permInv b₁ ofs b₂ delta k p hm (perm_free_inv hpos hf hp)

private theorem rangePerm_of_perm_imp_inject {m₁ m₂ : Mem} {b : Block}
    (lo hi : Int) (k : PermKind) (p : Permission)
    (himp : ∀ i, lo ≤ i → i < hi →
      Mem.perm m₁ b i k p = true → Mem.perm m₂ b i k p = true)
    (hr : Mem.rangePerm m₁ b lo hi k p = true) :
    Mem.rangePerm m₂ b lo hi k p = true := by
  rw [Mem.rangePerm] at hr ⊢
  split at hr
  · rename_i hlt
    split
    · simp only [Bool.and_eq_true] at hr ⊢
      exact ⟨himp lo (by omega) hlt hr.1,
        rangePerm_of_perm_imp_inject (lo + 1) hi k p
          (fun i hlo hhi hp => himp i (by omega) hhi hp) hr.2⟩
    · rename_i hn; omega
  · rename_i hn
    split
    · rename_i hlt; omega
    · rfl
termination_by (hi - lo).toNat
decreasing_by omega

theorem rangePerm_storebytes_eq {m m' : Mem} {stored : Block} {storedOfs : Int}
    {bytes : List Memval} (hs : Mem.storebytes m stored storedOfs bytes = some m')
    (b : Block) (lo hi : Int) (k : PermKind) (p : Permission) :
    Mem.rangePerm m' b lo hi k p = Mem.rangePerm m b lo hi k p := by
  cases hafter : Mem.rangePerm m' b lo hi k p <;>
    cases hbefore : Mem.rangePerm m b lo hi k p <;> try rfl
  · have h := rangePerm_of_perm_imp_inject (m₁ := m) (m₂ := m') lo hi k p
      (fun _ _ _ hp => by rwa [perm_storebytes hs]) hbefore
    simp [hafter] at h
  · have h := rangePerm_of_perm_imp_inject (m₁ := m') (m₂ := m) lo hi k p
      (fun _ _ _ hp => by rwa [perm_storebytes hs] at hp) hafter
    simp [hbefore] at h

private theorem memContents_storebytes_empty {m m' : Mem} {stored : Block}
    {ofs : Int} (hpos : 1 ≤ stored)
    (hs : Mem.storebytes m stored ofs [] = some m') (b : Block) :
    PMap.get b m'.memContents = PMap.get b m.memContents := by
  unfold Mem.storebytes at hs
  split at hs
  · cases hs
    simp only [Mem.setN]
    by_cases heq : b = stored
    · subst b
      rw [pmap_get_set_same_inject hpos]
    · rw [pmap_get_set_ne_inject heq]
  · contradiction

/-- Empty byte stores on both memories preserve any injection. -/
theorem storebytes_empty_inject {f : MemInj} {m₁ m₁' m₂ m₂' : Mem}
    {b₁ b₂ : Block} {ofs₁ ofs₂ : Int}
    (hpos₁ : 1 ≤ b₁) (hpos₂ : 1 ≤ b₂)
    (hinj : Mem.Inject f m₁ m₂)
    (hs₁ : Mem.storebytes m₁ b₁ ofs₁ [] = some m₁')
    (hs₂ : Mem.storebytes m₂ b₂ ofs₂ [] = some m₂') :
    Mem.Inject f m₁' m₂' := by
  refine {
    core := ?_
    freeblocks := ?_
    mappedblocks := ?_
    noOverlap := ?_
    representable := ?_
    permInv := ?_ }
  · refine {
      perm := ?_
      align := ?_
      memval := ?_ }
    · intro b b' delta ofs k p hm hp
      rw [perm_storebytes hs₁] at hp
      rw [perm_storebytes hs₂]
      exact hinj.core.perm b b' delta ofs k p hm hp
    · intro b b' delta chunk ofs p hm hr
      rw [rangePerm_storebytes_eq hs₁] at hr
      exact hinj.core.align b b' delta chunk ofs p hm hr
    · intro b ofs b' delta hm hp
      rw [perm_storebytes hs₁] at hp
      rw [memContents_storebytes_empty hpos₁ hs₁]
      rw [memContents_storebytes_empty hpos₂ hs₂]
      exact hinj.core.memval b ofs b' delta hm hp
  · intro b hv
    apply hinj.freeblocks b
    unfold Mem.validBlock at hv ⊢
    rwa [nextblock_storebytes hs₁] at hv
  · intro b b' delta hm
    have hv := hinj.mappedblocks b b' delta hm
    unfold Mem.validBlock at hv ⊢
    rwa [nextblock_storebytes hs₂]
  · intro b₁' b₁'' delta₁ b₂' b₂'' delta₂ ofs₁' ofs₂' hne hm₁ hm₂ hp₁ hp₂
    apply hinj.noOverlap b₁' b₁'' delta₁ b₂' b₂'' delta₂ ofs₁' ofs₂'
      hne hm₁ hm₂
    · rwa [perm_storebytes hs₁] at hp₁
    · rwa [perm_storebytes hs₁] at hp₂
  · intro b b' delta ofs hm hp
    apply hinj.representable b b' delta ofs hm
    rcases hp with hp | hp
    · left; rwa [perm_storebytes hs₁] at hp
    · right; rwa [perm_storebytes hs₁] at hp
  · intro b ofs b' delta k p hm hp
    rw [perm_storebytes hs₂] at hp
    rcases hinj.permInv b ofs b' delta k p hm hp with hold | hold
    · left; rwa [perm_storebytes hs₁]
    · right; rwa [perm_storebytes hs₁]

end Mem
end CompCert
