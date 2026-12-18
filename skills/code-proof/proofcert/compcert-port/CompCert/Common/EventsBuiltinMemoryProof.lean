/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Events.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Events.v`, verbatim:

(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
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
import CompCert.Common.EventsMemoryProof
import CompCert.Common.EventsBuiltinPureProof
import CompCert.Common.MemoryAlignmentProof
import CompCert.Common.MemoryInjectProof

/-!
# Concrete memory-backed external-call injection proofs

The allocation, deallocation, and byte-copy builtins are proved here, apart
from the symbol/volatile cases, so their comparatively large memory arguments
remain isolated.
-/

namespace CompCert

private theorem ptreeSetZeroBuiltin {A : Type} (v : A) (m : PTree A) :
    PTree.set 0 v m = m := by
  rw [PTree.set.eq_def]
  simp

private theorem injectSeparatedRefl (f : MemInj) (m tm : Mem) :
    Mem.InjectSeparated f f m tm := by
  intro b tb delta hn hm
  rw [hn] at hm
  contradiction

private theorem injectVptrofsEq {f : MemInj} {p : Ptrofs} {v : Val}
    (h : Val.Inject f (.Vptrofs p) v) : v = .Vptrofs p := by
  unfold Val.Vptrofs at h ⊢
  cases hp : Archi.ptr64 <;> simp [hp] at h ⊢
  · cases h
    rfl
  · cases h
    rfl

private theorem storeUnchangedBlock {P : Mem.LocPred} {chunk : MemoryChunk}
    {m m' : Mem} {stored : Block} {ofs : Int} {v : Val}
    (hs : Mem.store chunk m stored ofs v = some m')
    (hout : ∀ b i, P b i → Mem.validBlock m b = true → b ≠ stored) :
    Mem.UnchangedOn P m m' where
  nextblock := by rw [Mem.nextblock_store hs]; exact Nat.le_refl _
  perm := by intros; exact (Mem.perm_store hs).symm
  contents := by
    intro b i hP hb _
    rw [Mem.memContents_store_other hs (hout b i hP hb)]

theorem allocStoreUnchanged {P : Mem.LocPred} {m ma ms : Mem}
    {lo hi : Int} {b : Block} {chunk : MemoryChunk} {v : Val}
    (ha : Mem.alloc m lo hi = (ma, b))
    (hs : Mem.store chunk ma b lo v = some ms) :
    Mem.UnchangedOn P m ms := by
  have hma : ma = (Mem.alloc m lo hi).1 := congrArg Prod.fst ha.symm
  have hb : b = (Mem.alloc m lo hi).2 := congrArg Prod.snd ha.symm
  subst ma
  subst b
  let Q : Mem.LocPred := fun b _ => b ≠ (Mem.alloc m lo hi).2
  have hu : Mem.UnchangedOn Q m ms := Mem.unchangedOn_trans
    (Mem.alloc_unchangedOn Q m lo hi)
    (storeUnchangedBlock hs (fun _ _ hQ _ => hQ))
  apply Mem.unchangedOn_mono hu
  intro b i _ hb
  intro heq
  subst b
  have hf := Mem.fresh_block_alloc m lo hi
  rw [hb] at hf
  contradiction

private theorem storeExistsOfValidAccess {chunk : MemoryChunk} {m : Mem}
    {b : Block} {ofs : Int} {v : Val}
    (hva : Mem.validAccess m chunk b ofs .Writable = true) :
    ∃ m', Mem.store chunk m b ofs v = some m' := by
  unfold Mem.store
  rw [if_pos hva]
  exact ⟨_, rfl⟩

theorem extcallMallocSem_inject_wf : ExtcallInjectWf ExtcallMallocSem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f tm₁ vargs₂
    _ hcall hinj hargs hwf htwf
  cases hcall with
  | extcall_malloc_sem_intro sz m ma b ms halloc hstore =>
      cases hargs with
      | cons hsz htail =>
          cases htail
          rename_i tv
          have hvarg : tv = Val.Vptrofs sz := injectVptrofsEq hsz
          subst tv
          have hma : ma = (Mem.alloc m₁ (-MemoryChunk.Mptr.size)
              (Ptrofs.unsigned sz)).1 := congrArg Prod.fst halloc.symm
          have hb : b = (Mem.alloc m₁ (-MemoryChunk.Mptr.size)
              (Ptrofs.unsigned sz)).2 := congrArg Prod.snd halloc.symm
          subst ma
          subst b
          let tma := (Mem.alloc tm₁ (-MemoryChunk.Mptr.size)
            (Ptrofs.unsigned sz)).1
          let tb := (Mem.alloc tm₁ (-MemoryChunk.Mptr.size)
            (Ptrofs.unsigned sz)).2
          let f' := Mem.allocInj f
            (Mem.alloc m₁ (-MemoryChunk.Mptr.size) (Ptrofs.unsigned sz)).2 tb
          have hp := Mem.alloc_parallel_inject hwf.nextblockPos htwf.nextblockPos
            hinj (lo₁ := -MemoryChunk.Mptr.size) (hi₁ := Ptrofs.unsigned sz)
            (lo₂ := -MemoryChunk.Mptr.size) (hi₂ := Ptrofs.unsigned sz)
            (Int.le_refl _) (Int.le_refl _)
          change Mem.Inject f' (Mem.alloc m₁ (-MemoryChunk.Mptr.size)
              (Ptrofs.unsigned sz)).1 tma ∧ MemInj.Incr f f' ∧
            f' (Mem.alloc m₁ (-MemoryChunk.Mptr.size) (Ptrofs.unsigned sz)).2 =
              some (tb, 0) ∧ _ at hp
          rcases hp with ⟨hinj', hincr, hnew, hother, hsep⟩
          have hva : Mem.validAccess (Mem.alloc m₁ (-MemoryChunk.Mptr.size)
              (Ptrofs.unsigned sz)).1 MemoryChunk.Mptr
              (Mem.alloc m₁ (-MemoryChunk.Mptr.size) (Ptrofs.unsigned sz)).2
              (-MemoryChunk.Mptr.size) .Writable = true := by
            unfold Mem.store at hstore
            split at hstore
            · assumption
            · contradiction
          have hvaParts : Mem.rangePerm (Mem.alloc m₁
              (-MemoryChunk.Mptr.size) (Ptrofs.unsigned sz)).1
              (Mem.alloc m₁ (-MemoryChunk.Mptr.size) (Ptrofs.unsigned sz)).2
              (-MemoryChunk.Mptr.size)
              (-MemoryChunk.Mptr.size + MemoryChunk.Mptr.size)
              .Cur .Writable = true ∧
              zdivides MemoryChunk.Mptr.align (-MemoryChunk.Mptr.size) = true := by
            simpa only [Mem.validAccess, Bool.and_eq_true] using hva
          have hr := hvaParts.1
          have hmax := (Mem.wf_alloc m₁ hwf _ _).cur_range_implies_max hr
          have htva := Mem.validAccess_inject hinj' hnew hmax hva
          obtain ⟨tms, htstore⟩ :=
            storeExistsOfValidAccess (v := Val.Vptrofs sz) htva
          have hmem := Mem.store_mapped_inject_wf
            (Mem.wf_alloc m₁ hwf _ _) hwf.nextblockPos htwf.nextblockPos
            hinj' hstore htstore hnew (by
              unfold Val.Vptrofs
              cases Archi.ptr64 <;> constructor)
          refine ⟨f', .Vptr tb Ptrofs.zero, tms, ?_, ?_, hmem, ?_, ?_,
            hincr, hsep, Mem.wf_store_of_success (Mem.wf_alloc m₁ hwf _ _) hstore,
            Mem.wf_store_of_success (Mem.wf_alloc tm₁ htwf _ _) htstore⟩
          · exact .extcall_malloc_sem_intro sz tm₁ tma tb tms rfl htstore
          · exact .ptr _ _ _ _ 0 hnew (by
              simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr])
          · exact allocStoreUnchanged rfl hstore
          · exact allocStoreUnchanged rfl htstore

private theorem freeRangePermAt {m : Mem} {b : Block} {lo hi i : Int}
    {k : PermKind} {p : Permission}
    (hr : Mem.rangePerm m b lo hi k p = true) (hlo : lo ≤ i) (hhi : i < hi) :
    Mem.perm m b i k p = true := by
  rw [Mem.rangePerm] at hr
  split at hr
  · simp only [Bool.and_eq_true] at hr
    by_cases heq : i = lo
    · subst i
      exact hr.1
    · exact freeRangePermAt hr.2 (by omega) hhi
  · rename_i hn
    omega
termination_by (hi - lo).toNat
decreasing_by omega

private theorem permNonemptyOf {m : Mem} {b : Block} {ofs : Int}
    {k : PermKind} {p : Permission}
    (hp : Mem.perm m b ofs k p = true) :
    Mem.perm m b ofs k .Nonempty = true := by
  unfold Mem.perm permOrder' Permission.order Permission.rank at hp ⊢
  cases hacc : PMap.get b m.memAccess ofs k with
  | none => simp [hacc] at hp
  | some q => cases q <;> cases p <;> simp_all

private theorem permMaxNonemptyOf {m : Mem} (hwf : Mem.Wf m)
    {b : Block} {ofs : Int} {k : PermKind} {p : Permission}
    (hp : Mem.perm m b ofs k p = true) :
    Mem.perm m b ofs .Max .Nonempty = true := by
  cases k with
  | Max => exact permNonemptyOf hp
  | Cur => exact hwf.cur_perm_implies_max (permNonemptyOf hp)

theorem freeUnchangedOn {P : Mem.LocPred} {m m' : Mem}
    {b : Block} {lo hi : Int} (hpos : 1 ≤ b)
    (hf : Mem.free m b lo hi = some m')
    (hout : ∀ i, lo ≤ i → i < hi → ¬ P b i) :
    Mem.UnchangedOn P m m' where
  nextblock := by
    rw [Mem.nextblock_free hf]
    exact Nat.le_refl _
  perm := by
    intro b' ofs k p hP _
    apply Eq.symm
    apply Mem.perm_free_outside hpos hf
    by_cases hb : b' = b
    · subst b'
      by_cases hlo : lo ≤ ofs
      · by_cases hhi : ofs < hi
        · exact absurd hP (hout ofs hlo hhi)
        · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inl hb
  contents := by
    intro b' ofs _ _ _
    rw [Mem.memContents_free hf]

private theorem freeParallelInjectWf {f : MemInj} {m m' tm : Mem}
    {b tb : Block} {lo hi delta : Int}
    (hwf : Mem.Wf m) (htwf : Mem.Wf tm)
    (hinj : Mem.Inject f m tm)
    (hlohi : lo < hi)
    (hf : Mem.free m b lo hi = some m')
    (hm : f b = some (tb, delta)) :
    ∃ tm', Mem.free tm tb (lo + delta) (hi + delta) = some tm' ∧
      Mem.Inject f m' tm' := by
  have hr := Mem.free_rangePerm hf
  have htr := Mem.rangePerm_inject hinj hm lo hi .Cur .Freeable hr
  let tm' := Mem.uncheckedFree tm tb (lo + delta) (hi + delta)
  have htf : Mem.free tm tb (lo + delta) (hi + delta) = some tm' := by
    simp [Mem.free, htr, tm']
  have hbpos : 1 ≤ b := by
    exact hwf.block_pos_of_perm (freeRangePermAt hr (Int.le_refl lo) hlohi)
  have htbpos : 1 ≤ tb := by
    exact htwf.block_pos_of_perm
      (freeRangePermAt htr (Int.le_refl (lo + delta)) (by omega))
  have hleft : Mem.Inject f m' tm := Mem.free_left_inject hbpos hinj hf
  refine ⟨tm', htf, Mem.free_right_inject htbpos hleft htf ?_⟩
  intro b₁ delta₁ ofs k p hm₁ hp hinside
  have hpBefore : Mem.perm m b₁ ofs k p = true := Mem.perm_free_inv hbpos hf hp
  by_cases heq : b₁ = b
  · subst b₁
    rw [hm] at hm₁
    cases hm₁
    have hremoved := Mem.perm_free_removed (ofs := ofs) (k := k) (p := p)
      hbpos hf (by omega) (by omega)
    rw [hremoved] at hp
    contradiction
  · have hp₁ : Mem.perm m b₁ ofs .Max .Nonempty = true :=
      permMaxNonemptyOf hwf hpBefore
    have hp₂cur : Mem.perm m b (ofs + delta₁ - delta) .Cur .Freeable = true :=
      freeRangePermAt hr (by omega) (by omega)
    have hp₂ : Mem.perm m b (ofs + delta₁ - delta) .Max .Nonempty = true :=
      hwf.cur_perm_implies_max (permNonemptyOf hp₂cur)
    rcases hinj.noOverlap b₁ tb delta₁ b tb delta ofs
      (ofs + delta₁ - delta) heq hm₁ hm hp₁ hp₂ with hbad | hbad
    · exact hbad rfl
    · exact hbad (by omega)

private theorem injectSeparatedReflFree (f : MemInj) (m tm : Mem) :
    Mem.InjectSeparated f f m tm := by
  intro b tb delta hn hm
  rw [hn] at hm
  contradiction

private theorem injectVptrofsEqFree {f : MemInj} {p : Ptrofs} {v : Val}
    (h : Val.Inject f (.Vptrofs p) v) : v = .Vptrofs p := by
  unfold Val.Vptrofs at h ⊢
  cases hp : Archi.ptr64 <;> simp [hp] at h ⊢
  · cases h
    rfl
  · cases h
    rfl

private theorem injectVnullptrEqFree {f : MemInj} {v : Val}
    (h : Val.Inject f Val.Vnullptr v) : v = Val.Vnullptr := by
  unfold Val.Vnullptr at h ⊢
  cases hp : Archi.ptr64 <;> simp [hp] at h ⊢
  · cases h
    rfl
  · cases h
    rfl

theorem extcallFreeSem_inject_wf : ExtcallInjectWf ExtcallFreeSem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f tm₁ vargs₂
    _ hcall hinj hargs hwf htwf
  cases hcall with
  | extcall_free_sem_ptr b lo sz m m' hload hfree =>
      cases hargs with
      | cons hptr htail =>
          cases htail
          cases hptr with
          | ptr _ _ tb tlo delta hm hoff =>
              have hptrsize : 0 < MemoryChunk.Mptr.size := by
                unfold MemoryChunk.Mptr
                split <;> decide
              have hloadCur : Mem.rangePerm m₁ b
                  (Ptrofs.unsigned lo - MemoryChunk.Mptr.size)
                  (Ptrofs.unsigned lo - MemoryChunk.Mptr.size + MemoryChunk.Mptr.size)
                  .Cur .Readable = true := by
                unfold Mem.load at hload
                split at hload
                · rename_i hva
                  simp only [Mem.validAccess, Bool.and_eq_true] at hva
                  exact hva.1
                · contradiction
              have hloadMax := hwf.cur_range_implies_max hloadCur
              have hlast : Mem.perm m₁ b (Ptrofs.unsigned lo - 1)
                  .Max .Nonempty = true :=
                permNonemptyOf (freeRangePermAt hloadMax (by omega) (by omega))
              have haddr := Mem.address_inject hinj lo hm (Or.inr hlast)
              obtain ⟨tv, htload, htv⟩ := Mem.load_inject hinj hm hloadMax hload
              have htvEq : tv = Val.Vptrofs sz := injectVptrofsEqFree htv
              subst tv
              obtain ⟨tm₂, htfree, hinj'⟩ := freeParallelInjectWf hwf htwf hinj
                (by
                  simp only [Ptrofs.unsigned, Wrd.unsigned]
                  omega) hfree hm
              have hbpos : 1 ≤ b := by
                exact hwf.block_pos_of_perm
                  (freeRangePermAt hloadCur (Int.le_refl _) (by omega))
              have htr := Mem.rangePerm_inject hinj hm
                (Ptrofs.unsigned lo - MemoryChunk.Mptr.size)
                (Ptrofs.unsigned lo + Ptrofs.unsigned sz) .Cur .Freeable
                (Mem.free_rangePerm hfree)
              have htbpos : 1 ≤ tb := by
                exact htwf.block_pos_of_perm
                  (freeRangePermAt htr (Int.le_refl _) (by
                    simp only [Ptrofs.unsigned, Wrd.unsigned]
                    omega))
              have htload' : Mem.load MemoryChunk.Mptr tm₁ tb
                  (Ptrofs.unsigned tlo - MemoryChunk.Mptr.size) =
                  some (Val.Vptrofs sz) := by
                rw [hoff, haddr]
                have heq : Ptrofs.unsigned lo + delta - MemoryChunk.Mptr.size =
                    Ptrofs.unsigned lo - MemoryChunk.Mptr.size + delta := by omega
                rw [heq]
                exact htload
              have htfree' : Mem.free tm₁ tb
                  (Ptrofs.unsigned tlo - MemoryChunk.Mptr.size)
                  (Ptrofs.unsigned tlo + Ptrofs.unsigned sz) = some tm₂ := by
                rw [hoff, haddr]
                have hloeq : Ptrofs.unsigned lo + delta - MemoryChunk.Mptr.size =
                    Ptrofs.unsigned lo - MemoryChunk.Mptr.size + delta := by omega
                have hhieq : Ptrofs.unsigned lo + delta + Ptrofs.unsigned sz =
                    Ptrofs.unsigned lo + Ptrofs.unsigned sz + delta := by omega
                rw [hloeq, hhieq]
                exact htfree
              refine ⟨f, .Vundef, tm₂, ?_, .undef .Vundef, hinj', ?_, ?_,
                MemInj.incr_refl f, injectSeparatedReflFree f m₁ tm₁,
                Mem.wf_free hwf hbpos hfree, Mem.wf_free htwf htbpos htfree⟩
              · exact .extcall_free_sem_ptr tb tlo sz tm₁ tm₂ htload' htfree'
              · apply freeUnchangedOn hbpos hfree
                intro i _ _ hunmapped
                unfold Mem.LocUnmapped MemInj.Unmapped at hunmapped
                rw [hm] at hunmapped
                contradiction
              · apply freeUnchangedOn htbpos htfree
                intro i hloi hhii hout
                have hpcur : Mem.perm m₁ b (i - delta) .Cur .Freeable = true :=
                  freeRangePermAt (Mem.free_rangePerm hfree) (by omega) (by omega)
                have hpmax : Mem.perm m₁ b (i - delta) .Max .Nonempty = true :=
                  hwf.cur_perm_implies_max (permNonemptyOf hpcur)
                have hfalse := hout b delta hm
                rw [show i - delta = i - delta by rfl] at hfalse
                rw [hpmax] at hfalse
                contradiction
  | extcall_free_sem_null =>
      cases hargs with
      | cons hv htail =>
          cases htail
          have hvEq := injectVnullptrEqFree hv
          cases hvEq
          exact ⟨f, .Vundef, tm₁, .extcall_free_sem_null tm₁,
            .undef .Vundef, hinj, Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _,
            MemInj.incr_refl f, injectSeparatedReflFree f m₁ tm₁, hwf, htwf⟩

private theorem memcpyPtreeSetZero {A : Type} (v : A) (m : PTree A) :
    PTree.set 0 v m = m := by
  rw [PTree.set.eq_def]
  simp

private theorem memcpyPmapGetSetSame {A : Type} {p : Positive} (hp : 1 ≤ p)
    (v : A) (m : PMap A) : PMap.get p (PMap.set p v m) = v := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_same hp]
  simp

private theorem memcpyPmapGetSetNe {A : Type} {p q : Positive} (hne : p ≠ q)
    (v : A) (m : PMap A) : PMap.get p (PMap.set q v m) = PMap.get p m := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_ne hne]

private theorem memcpyRangePermAt {m : Mem} {b : Block} {lo hi i : Int}
    {k : PermKind} {p : Permission}
    (hr : Mem.rangePerm m b lo hi k p = true) (hlo : lo ≤ i) (hhi : i < hi) :
    Mem.perm m b i k p = true := by
  rw [Mem.rangePerm] at hr
  split at hr
  · simp only [Bool.and_eq_true] at hr
    by_cases heq : i = lo
    · subst i
      exact hr.1
    · exact memcpyRangePermAt hr.2 (by omega) hhi
  · rename_i hn
    omega
termination_by (hi - lo).toNat
decreasing_by omega

private theorem memcpyMemContentsEmpty {m m' : Mem} {stored : Block}
    {ofs : Int} (hs : Mem.storebytes m stored ofs [] = some m') (b : Block) :
    PMap.get b m'.memContents = PMap.get b m.memContents := by
  unfold Mem.storebytes at hs
  split at hs
  · cases hs
    simp only [Mem.setN]
    by_cases hz : stored = 0
    · subst stored
      simp only [PMap.set, memcpyPtreeSetZero]
    · have hpos : 1 ≤ stored := Nat.one_le_iff_ne_zero.mpr hz
      by_cases heq : b = stored
      · subst b
        rw [memcpyPmapGetSetSame hpos]
      · rw [memcpyPmapGetSetNe heq]
  · contradiction

private theorem storebytesEmptyInject {f : MemInj} {m₁ m₁' m₂ m₂' : Mem}
    {b₁ b₂ : Block} {ofs₁ ofs₂ : Int}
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
      rw [Mem.perm_storebytes hs₁] at hp
      rw [Mem.perm_storebytes hs₂]
      exact hinj.core.perm b b' delta ofs k p hm hp
    · intro b b' delta chunk ofs p hm hr
      rw [Mem.rangePerm_storebytes_eq hs₁] at hr
      exact hinj.core.align b b' delta chunk ofs p hm hr
    · intro b ofs b' delta hm hp
      rw [Mem.perm_storebytes hs₁] at hp
      rw [memcpyMemContentsEmpty hs₁]
      rw [memcpyMemContentsEmpty hs₂]
      exact hinj.core.memval b ofs b' delta hm hp
  · intro b hv
    apply hinj.freeblocks b
    unfold Mem.validBlock at hv ⊢
    rwa [Mem.nextblock_storebytes hs₁] at hv
  · intro b b' delta hm
    have hv := hinj.mappedblocks b b' delta hm
    unfold Mem.validBlock at hv ⊢
    rwa [Mem.nextblock_storebytes hs₂]
  · intro ba ba' da bb bb' db ia ib hne hma hmb hpa hpb
    apply hinj.noOverlap ba ba' da bb bb' db ia ib hne hma hmb
    · rwa [Mem.perm_storebytes hs₁] at hpa
    · rwa [Mem.perm_storebytes hs₁] at hpb
  · intro b b' delta ofs hm hp
    apply hinj.representable b b' delta ofs hm
    rcases hp with hp | hp
    · left; rwa [Mem.perm_storebytes hs₁] at hp
    · right; rwa [Mem.perm_storebytes hs₁] at hp
  · intro b ofs b' delta k p hm hp
    rw [Mem.perm_storebytes hs₂] at hp
    rcases hinj.permInv b ofs b' delta k p hm hp with hold | hold
    · left; rwa [Mem.perm_storebytes hs₁]
    · right; rwa [Mem.perm_storebytes hs₁]

theorem storebytesEmptyUnchangedOn (P : Mem.LocPred)
    {m m' : Mem} {b : Block} {ofs : Int}
    (hs : Mem.storebytes m b ofs [] = some m') : Mem.UnchangedOn P m m' where
  nextblock := by
    rw [Mem.nextblock_storebytes hs]
    exact Nat.le_refl _
  perm := by
    intro b' i k p _ _
    exact (Mem.perm_storebytes hs).symm
  contents := by
    intro b' i _ _ _
    rw [memcpyMemContentsEmpty hs]

theorem storebytesUnchangedOn {P : Mem.LocPred}
    {m m' : Mem} {stored : Block} {ofs : Int} {bytes : List Memval}
    (hpos : 1 ≤ stored) (hs : Mem.storebytes m stored ofs bytes = some m')
    (hout : ∀ i, ofs ≤ i → i < ofs + (bytes.length : Int) → ¬ P stored i) :
    Mem.UnchangedOn P m m' where
  nextblock := by
    rw [Mem.nextblock_storebytes hs]
    exact Nat.le_refl _
  perm := by
    intro b i k p _ _
    exact (Mem.perm_storebytes hs).symm
  contents := by
    intro b i hP _ _
    unfold Mem.storebytes at hs
    split at hs
    · cases hs
      simp only
      by_cases heq : b = stored
      · subst b
        rw [memcpyPmapGetSetSame hpos]
        apply Mem.get_setN_outside
        by_cases hlo : i < ofs
        · exact Or.inl hlo
        · right
          by_cases hhi : ofs + (bytes.length : Int) ≤ i
          · exact hhi
          · exact absurd hP (hout i (by omega) (by omega))
      · apply congrArg (ZMap.get i)
        exact memcpyPmapGetSetNe heq _ _
    · simp at hs

private theorem storebytesExists {m : Mem} {b : Block} {ofs : Int}
    {bytes : List Memval}
    (hr : Mem.rangePerm m b ofs (ofs + (bytes.length : Int)) .Cur .Writable = true) :
    ∃ m', Mem.storebytes m b ofs bytes = some m' := by
  unfold Mem.storebytes
  rw [if_pos hr]
  exact ⟨_, rfl⟩

private theorem memcpyInjectSeparatedRefl (f : MemInj) (m tm : Mem) :
    Mem.InjectSeparated f f m tm := by
  intro b tb delta hn hm
  rw [hn] at hm
  contradiction

theorem extcallMemcpySem_inject_wf (sz al : Int) :
    ExtcallInjectWf (ExtcallMemcpySem sz al) := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f tm₁ vargs₂
    _ hcall hinj hargs hwf htwf
  have hcallSrc := hcall
  cases hcall with
  | extcall_memcpy_sem_intro bdst odst bsrc osrc m bytes m' hal hsz hdiv
      hsrcAlign hdstAlign hdisj hload hstore =>
      cases hargs with
      | cons hdst htail =>
          cases htail with
          | cons hsrc hnil =>
              cases hnil
              cases hdst with
              | ptr _ _ tbdst todst ddst hmapDst hoffDst =>
                  cases hsrc with
                  | ptr _ _ tbsrc tosrc dsrc hmapSrc hoffSrc =>
                      have hlen := Mem.loadbytes_length hload
                      by_cases hz : sz = 0
                      · subst sz
                        have hbytes : bytes = [] := by
                          apply List.length_eq_zero_iff.mp
                          simpa using hlen
                        subst bytes
                        have htload : Mem.loadbytes tm₁ tbsrc
                            (Ptrofs.unsigned tosrc) 0 = some [] := by
                          unfold Mem.loadbytes
                          simp [Mem.rangePerm, Mem.getN]
                        have htRange : Mem.rangePerm tm₁ tbdst
                            (Ptrofs.unsigned todst)
                            (Ptrofs.unsigned todst + ([] : List Memval).length)
                            .Cur .Writable = true := by
                          rw [Mem.rangePerm]
                          simp
                        obtain ⟨tm₂, htstore⟩ := storebytesExists htRange
                        have hinj' := storebytesEmptyInject hinj hstore htstore
                        have hcall' : ExtcallMemcpySem 0 al ge₂
                            [.Vptr tbdst todst, .Vptr tbsrc tosrc] tm₁ E0 .Vundef tm₂ := by
                          apply ExtcallMemcpySem.extcall_memcpy_sem_intro
                            tbdst todst tbsrc tosrc tm₁ [] tm₂
                              hal (by omega) hdiv (by omega) (by omega) ?_ htload htstore
                          rcases Int.le_total (Ptrofs.unsigned tosrc)
                              (Ptrofs.unsigned todst) with h | h
                          · exact Or.inr (Or.inr (Or.inl (by omega)))
                          · exact Or.inr (Or.inr (Or.inr (by omega)))
                        have hwf₂ : Mem.Wf m₂ := by
                          exact extcallMemcpySem_preservesWf 0 al ge₁
                            [.Vptr bdst odst, .Vptr bsrc osrc] m₁ E0 .Vundef m₂
                            hcallSrc hwf
                        have htwf₂ : Mem.Wf tm₂ := by
                          exact extcallMemcpySem_preservesWf 0 al ge₂
                            [.Vptr tbdst todst, .Vptr tbsrc tosrc] tm₁ E0 .Vundef tm₂
                            hcall' htwf
                        exact ⟨f, .Vundef, tm₂, hcall', .undef .Vundef, hinj',
                          storebytesEmptyUnchangedOn _ hstore,
                          storebytesEmptyUnchangedOn _ htstore,
                          MemInj.incr_refl f, memcpyInjectSeparatedRefl f m₁ tm₁,
                          hwf₂, htwf₂⟩
                      · have hszPos : 0 < sz := by omega
                        have hlenZ : (bytes.length : Int) = sz := by
                          rw [hlen]
                          exact Int.toNat_of_nonneg hsz
                        have hsrcR : Mem.rangePerm m₁ bsrc (Ptrofs.unsigned osrc)
                            (Ptrofs.unsigned osrc + sz) .Cur .Nonempty = true := by
                          have hc : Mem.rangePerm m₁ bsrc (Ptrofs.unsigned osrc)
                              (Ptrofs.unsigned osrc + sz) .Cur .Readable = true := by
                            unfold Mem.loadbytes at hload
                            split at hload
                            · assumption
                            · contradiction
                          exact Mem.rangePermNonemptyOf hc
                        have hdstR : Mem.rangePerm m₁ bdst (Ptrofs.unsigned odst)
                            (Ptrofs.unsigned odst + sz) .Cur .Nonempty = true := by
                          have hr := Mem.rangePermNonemptyOf (Mem.storebytes_rangePerm hstore)
                          rwa [hlenZ] at hr
                        have hsrcMax := hwf.cur_range_implies_max hsrcR
                        have hdstMax := hwf.cur_range_implies_max hdstR
                        have haddrSrc := Mem.address_inject hinj osrc hmapSrc
                          (Or.inl (Mem.rangePerm_first (by omega) hsrcMax))
                        have haddrDst := Mem.address_inject hinj odst hmapDst
                          (Or.inl (Mem.rangePerm_first (by omega) hdstMax))
                        obtain ⟨tbytes, htload0, hbytes⟩ :=
                          Mem.loadbytes_inject hinj hmapSrc hload
                        have htload : Mem.loadbytes tm₁ tbsrc
                            (Ptrofs.unsigned tosrc) sz = some tbytes := by
                          rw [hoffSrc, haddrSrc]
                          exact htload0
                        have hbytesLen := Memval.injectList_length hbytes
                        have hwrite0 := Mem.rangePerm_inject hinj hmapDst
                          (Ptrofs.unsigned odst)
                          (Ptrofs.unsigned odst + (bytes.length : Int))
                          .Cur .Writable (Mem.storebytes_rangePerm hstore)
                        have hwrite : Mem.rangePerm tm₁ tbdst
                            (Ptrofs.unsigned odst + ddst)
                            (Ptrofs.unsigned odst + ddst + (tbytes.length : Int))
                            .Cur .Writable = true := by
                          rw [← hbytesLen]
                          have heq : Ptrofs.unsigned odst + ddst + (bytes.length : Int) =
                              Ptrofs.unsigned odst + (bytes.length : Int) + ddst := by omega
                          rw [heq]
                          exact hwrite0
                        obtain ⟨tm₂, htstore0⟩ := storebytesExists hwrite
                        have htstore : Mem.storebytes tm₁ tbdst
                            (Ptrofs.unsigned todst) tbytes = some tm₂ := by
                          rw [hoffDst, haddrDst]
                          exact htstore0
                        have hbdstPos : 1 ≤ bdst := hwf.block_pos_of_perm
                          (Mem.rangePerm_first (by omega) hdstR)
                        have htbdstPos : 1 ≤ tbdst := htwf.block_pos_of_perm
                          (Mem.rangePerm_first (by omega) hwrite)
                        have hinj' := Mem.storebytes_mapped_inject_wf hwf hbdstPos
                          htbdstPos hinj hstore htstore0 hmapDst hbytes
                        have htSrcAlign := Mem.alignedAreaInject hwf hinj hal hszPos
                          hdiv hsrcR (hsrcAlign hszPos) hmapSrc
                        have htDstAlign := Mem.alignedAreaInject hwf hinj hal hszPos
                          hdiv hdstR (hdstAlign hszPos) hmapDst
                        have htDisj0 := Mem.disjointOrEqualInject hinj hmapSrc hmapDst
                          hsrcMax hdstMax hszPos hdisj
                        have htDisj : tbsrc ≠ tbdst ∨
                            Ptrofs.unsigned tosrc = Ptrofs.unsigned todst ∨
                            Ptrofs.unsigned tosrc + sz ≤ Ptrofs.unsigned todst ∨
                            Ptrofs.unsigned todst + sz ≤ Ptrofs.unsigned tosrc := by
                          rw [hoffSrc, haddrSrc, hoffDst, haddrDst]
                          exact htDisj0
                        have hcall' : ExtcallMemcpySem sz al ge₂
                            [.Vptr tbdst todst, .Vptr tbsrc tosrc] tm₁ E0 .Vundef tm₂ := by
                          exact .extcall_memcpy_sem_intro tbdst todst tbsrc tosrc tm₁
                            tbytes tm₂ hal hsz hdiv
                            (fun _ => by rw [hoffSrc, haddrSrc]; exact htSrcAlign)
                            (fun _ => by rw [hoffDst, haddrDst]; exact htDstAlign)
                            htDisj htload htstore
                        refine ⟨f, .Vundef, tm₂, hcall', .undef .Vundef, hinj', ?_, ?_,
                          MemInj.incr_refl f, memcpyInjectSeparatedRefl f m₁ tm₁,
                          Mem.wf_storebytes hwf hbdstPos hstore,
                          Mem.wf_storebytes htwf htbdstPos htstore0⟩
                        · apply storebytesUnchangedOn hbdstPos hstore
                          intro i _ _ hunmapped
                          unfold Mem.LocUnmapped MemInj.Unmapped at hunmapped
                          rw [hmapDst] at hunmapped
                          contradiction
                        · apply storebytesUnchangedOn htbdstPos htstore0
                          intro i hloi hhii hout
                          have hpcur : Mem.perm m₁ bdst (i - ddst)
                              .Cur .Nonempty = true := memcpyRangePermAt hdstR (by
                                rw [← hbytesLen] at hhii
                                omega) (by
                                rw [← hbytesLen] at hhii
                                omega)
                          have hpmax := hwf.cur_perm_implies_max hpcur
                          have hfalse := hout bdst ddst hmapDst
                          rw [hpmax] at hfalse
                          contradiction

/-- Assemble the full builtin interface once the non-memory builtin and
volatile cases have been supplied.  The malloc/free/memcpy fields are the
concrete results of this module. -/
theorem builtinExternalInjectWfOfCore
    (knownBuiltin : ∀ bf, ExtcallInjectWf (KnownBuiltinSem bf))
    (volatileLoad : ∀ chunk, ExtcallInjectWf (VolatileLoadSem chunk))
    (volatileStore : ∀ chunk, ExtcallInjectWf (VolatileStoreSem chunk)) :
    BuiltinExternalInjectWf where
  knownBuiltin := knownBuiltin
  volatileLoad := volatileLoad
  volatileStore := volatileStore
  malloc := extcallMallocSem_inject_wf
  free := extcallFreeSem_inject_wf
  memcpy := extcallMemcpySem_inject_wf

/-- All CompCert-defined external calls satisfy the Wf-aware injection
property; no user-supplied builtin hypothesis remains. -/
theorem builtinExternalInjectWf : BuiltinExternalInjectWf :=
  builtinExternalInjectWfOfCore knownBuiltinSem_inject_wf
    volatileLoadSem_inject_wf volatileStoreSem_inject_wf

end CompCert
