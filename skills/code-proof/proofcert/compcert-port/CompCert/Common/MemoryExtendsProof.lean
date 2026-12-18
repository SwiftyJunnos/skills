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
from 2026-09-27 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.MemoryInjectWfProof
import CompCert.Common.ValuesLessdef

/-!
# Memory extension

CompCert's executable `Mem` record omits the proof fields of Rocq's `mkmem`.
Consequently `Extends` carries well-formedness of both memories explicitly.
The remaining fields are the identity-injection content relation and the two
directions of the permission discipline from `Memory.v`.
-/

namespace CompCert

namespace Val

theorem Lessdef.toInjectId {v tv : Val} (h : Lessdef v tv) :
    Inject MemInj.id v tv := by
  cases h with
  | refl v => exact inject_id_refl v
  | undef => exact .undef _

theorem Lessdef.ofInjectId {v tv : Val} (h : Inject MemInj.id v tv) :
    Lessdef v tv := by
  cases h with
  | int i => exact .refl _
  | long i => exact .refl _
  | float f => exact .refl _
  | single f => exact .refl _
  | undef => exact .undef _
  | ptr b₁ ofs₁ b₂ ofs₂ delta hm hoff =>
      simp only [MemInj.id, Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr] at hoff
      subst ofs₂
      exact .refl _

theorem LessdefList.toInjectListId {values targetValues : List Val}
    (h : LessdefList values targetValues) :
    InjectList MemInj.id values targetValues := by
  induction h with
  | nil => exact .nil
  | cons hhead _ ih => exact .cons hhead.toInjectId ih

theorem LessdefList.ofInjectListId {values targetValues : List Val}
    (h : InjectList MemInj.id values targetValues) :
    LessdefList values targetValues := by
  induction h with
  | nil => exact .nil
  | cons hhead _ ih => exact .cons (Lessdef.ofInjectId hhead) ih

end Val

namespace Memval

private theorem injectIdRefl (v : Memval) : Inject MemInj.id v v := by
  cases v with
  | Undef => exact .undef .Undef
  | Byte b => exact .byte b
  | Fragment v q n => exact .fragment q n (Val.inject_id_refl v)

end Memval

namespace Mem

private theorem pmapGetSetSame {A : Type} {p : Positive} (hp : 1 ≤ p)
    (v : A) (m : PMap A) : PMap.get p (PMap.set p v m) = v := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_same hp]
  simp

private theorem pmapGetSetNe {A : Type} {p q : Positive} (hne : p ≠ q)
    (v : A) (m : PMap A) : PMap.get p (PMap.set q v m) = PMap.get p m := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_ne hne]

private theorem zIndexPos (p : Int) : 1 ≤ zIndex p := by
  unfold zIndex
  split
  · exact Nat.le_refl 1
  · split
    · rename_i hp
      have hpcast : (p.toNat : Int) = p := Int.toNat_of_nonneg (by omega)
      have hn : 1 ≤ p.toNat := by omega
      exact show 1 ≤ 2 * p.toNat by omega
    · exact Nat.le_add_left 1 (2 * (-p).toNat)

private theorem zmapGetSetSame {A : Type} (p : Int) (v : A) (m : ZMap A) :
    ZMap.get p (ZMap.set p v m) = v := by
  simp only [ZMap.get, ZMap.set, PMap.get, PMap.set]
  rw [PTree.get_set_same (zIndexPos p)]
  simp

private theorem setNInjectInside {l₁ l₂ : List Memval}
    (hl : Memval.InjectList MemInj.id l₁ l₂) (p q : Int)
    (c₁ c₂ : ZMap Memval) (hlo : p ≤ q)
    (hhi : q < p + (l₁.length : Int)) :
    Memval.Inject MemInj.id
      (ZMap.get q (Mem.setN l₁ p c₁))
      (ZMap.get q (Mem.setN l₂ p c₂)) := by
  induction hl generalizing p q c₁ c₂ with
  | nil => simp at hhi
           omega
  | @cons mv₁ mv₂ tail₁ tail₂ hmv _ ih =>
      simp only [Mem.setN]
      by_cases heq : q = p
      · subst q
        rw [Mem.get_setN_outside tail₁ (p + 1) p]
        · rw [Mem.get_setN_outside tail₂ (p + 1) p]
          · rw [zmapGetSetSame, zmapGetSetSame]
            exact hmv
          · exact Or.inl (by omega)
        · exact Or.inl (by omega)
      · have hgt : p + 1 ≤ q := by omega
        have htail : q < p + 1 + (tail₁.length : Int) := by
          simp at hhi
          omega
        exact ih (p + 1) q (ZMap.set p mv₁ c₁) (ZMap.set p mv₂ c₂) hgt htail

/-- Memory extension, enriched with the erased `mkmem` invariants. -/
structure Extends (source target : Mem) : Prop where
  nextblock : source.nextblock = target.nextblock
  perm : ∀ b ofs k p,
    Mem.perm source b ofs k p = true → Mem.perm target b ofs k p = true
  contents : ∀ b ofs,
    Mem.perm source b ofs .Cur .Readable = true →
    Memval.Inject MemInj.id
      (ZMap.get ofs (PMap.get b source.memContents))
      (ZMap.get ofs (PMap.get b target.memContents))
  permInv : ∀ b ofs k p,
    Mem.perm target b ofs k p = true →
      Mem.perm source b ofs k p = true ∨
      Mem.perm source b ofs .Max .Nonempty = false
  sourceWf : Mem.Wf source
  targetWf : Mem.Wf target

namespace Extends

theorem refl (hwf : Mem.Wf m) : Extends m m where
  nextblock := rfl
  perm := by intros; assumption
  contents := by intro b ofs _; exact Memval.injectIdRefl _
  permInv := by intro b ofs k p hp; exact Or.inl hp
  sourceWf := hwf
  targetWf := hwf

end Extends

private theorem rangePermExtends (h : Extends m₁ m₂) {b : Block}
    (lo hi : Int) (k : PermKind) (p : Permission)
    (hr : Mem.rangePerm m₁ b lo hi k p = true) :
    Mem.rangePerm m₂ b lo hi k p = true := by
  rw [Mem.rangePerm] at hr ⊢
  split at hr
  · rename_i hlt
    split
    · simp only [Bool.and_eq_true] at hr ⊢
      exact ⟨h.perm b lo k p hr.1, rangePermExtends h (lo + 1) hi k p hr.2⟩
    · rename_i hn; omega
  · rename_i hn
    split
    · rename_i hlt; omega
    · rfl
termination_by (hi - lo).toNat
decreasing_by omega

private theorem getNExtends (h : Extends m₁ m₂) (n : Nat) (b : Block) (ofs : Int)
    (hperm : Mem.rangePerm m₁ b ofs (ofs + (n : Int)) .Cur .Readable = true) :
    Memval.InjectList MemInj.id
      (Mem.getN n ofs (PMap.get b m₁.memContents))
      (Mem.getN n ofs (PMap.get b m₂.memContents)) := by
  induction n generalizing ofs with
  | zero => exact .nil
  | succ n ih =>
      simp only [Mem.getN]
      rw [Mem.rangePerm] at hperm
      split at hperm
      · simp only [Bool.and_eq_true] at hperm
        have heq : (ofs + 1) + (n : Int) = ofs + ((n + 1 : Nat) : Int) := by omega
        exact .cons (h.contents b ofs hperm.1) (ih (ofs + 1) (by simpa [heq] using hperm.2))
      · rename_i hn
        omega

theorem loadExtends {chunk : MemoryChunk} {m₁ m₂ : Mem} {b : Block}
    {ofs : Int} {v₁ : Val} (h : Extends m₁ m₂)
    (hload : Mem.load chunk m₁ b ofs = some v₁) :
    ∃ v₂, Mem.load chunk m₂ b ofs = some v₂ ∧ Val.Lessdef v₁ v₂ := by
  unfold Mem.load at hload ⊢
  split at hload
  · rename_i hva
    cases hload
    have hvaParts :
        Mem.rangePerm m₁ b ofs (ofs + chunk.size) .Cur .Readable = true ∧
        zdivides chunk.align ofs = true := by
      simpa only [Mem.validAccess, Bool.and_eq_true] using hva
    have hva₂ : Mem.validAccess m₂ chunk b ofs .Readable = true := by
      simp only [Mem.validAccess, Bool.and_eq_true]
      exact ⟨rangePermExtends h ofs (ofs + chunk.size) .Cur .Readable hvaParts.1,
        hvaParts.2⟩
    rw [if_pos hva₂]
    refine ⟨_, rfl, Val.Lessdef.ofInjectId (Memval.decodeVal_inject ?_ chunk)⟩
    have hsize : ((sizeChunkNat chunk : Nat) : Int) = chunk.size := by
      cases chunk <;> rfl
    exact getNExtends h _ b ofs (by simpa [hsize] using hvaParts.1)
  · contradiction

theorem loadvExtends {chunk : MemoryChunk} {m₁ m₂ : Mem}
    {addr₁ addr₂ v₁ : Val} (h : Extends m₁ m₂)
    (hload : Mem.loadv chunk m₁ addr₁ = some v₁)
    (haddr : Val.Lessdef addr₁ addr₂) :
    ∃ v₂, Mem.loadv chunk m₂ addr₂ = some v₂ ∧ Val.Lessdef v₁ v₂ := by
  cases haddr with
  | undef => simp [Mem.loadv] at hload
  | refl =>
      cases addr₁ <;> try { simp [Mem.loadv] at hload }
      simpa only [Mem.loadv] using loadExtends h hload

theorem loadbytesExtends {m₁ m₂ : Mem} {b : Block} {ofs len : Int}
    {bytes₁ : List Memval} (h : Extends m₁ m₂)
    (hload : Mem.loadbytes m₁ b ofs len = some bytes₁) :
    ∃ bytes₂, Mem.loadbytes m₂ b ofs len = some bytes₂ ∧
      Memval.InjectList MemInj.id bytes₁ bytes₂ := by
  unfold Mem.loadbytes at hload ⊢
  split at hload
  · rename_i hr₁
    cases hload
    have hr₂ := rangePermExtends h ofs (ofs + len) .Cur .Readable hr₁
    rw [if_pos hr₂]
    by_cases hlenNonneg : 0 ≤ len
    · have hcast : ((len.toNat : Nat) : Int) = len := Int.toNat_of_nonneg hlenNonneg
      exact ⟨_, rfl, getNExtends h _ b ofs (by simpa [hcast] using hr₁)⟩
    · have hzero : len.toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
      refine ⟨[], by simp [hzero, Mem.getN], ?_⟩
      simpa [hzero, Mem.getN] using (Memval.InjectList.nil :
        Memval.InjectList MemInj.id [] [])
  · contradiction

theorem validPointerExtends {m₁ m₂ : Mem} {b : Block} {ofs : Int}
    (h : Extends m₁ m₂) (hp : Mem.validPointer m₁ b ofs = true) :
    Mem.validPointer m₂ b ofs = true :=
  h.perm b ofs .Cur .Nonempty hp

theorem storeExtends {chunk : MemoryChunk} {m₁ m₂ m₁' : Mem}
    {b : Block} {ofs : Int} {v₁ v₂ : Val}
    (h : Extends m₁ m₂) (hstore₁ : Mem.store chunk m₁ b ofs v₁ = some m₁')
    (hv : Val.Lessdef v₁ v₂) :
    ∃ m₂', Mem.store chunk m₂ b ofs v₂ = some m₂' ∧ Extends m₁' m₂' := by
  have hstore₁' := hstore₁
  unfold Mem.store at hstore₁
  split at hstore₁
  · rename_i hva₁
    have hvaParts₁ :
        Mem.rangePerm m₁ b ofs (ofs + chunk.size) .Cur .Writable = true ∧
        zdivides chunk.align ofs = true := by
      simpa only [Mem.validAccess, Bool.and_eq_true] using hva₁
    have hva₂ : Mem.validAccess m₂ chunk b ofs .Writable = true := by
      simp only [Mem.validAccess, Bool.and_eq_true]
      exact ⟨rangePermExtends h ofs (ofs + chunk.size) .Cur .Writable hvaParts₁.1,
        hvaParts₁.2⟩
    let m₂' : Mem :=
      ⟨PMap.set b
        (Mem.setN (encodeVal chunk v₂) ofs (PMap.get b m₂.memContents))
        m₂.memContents, m₂.memAccess, m₂.nextblock⟩
    have hstore₂ : Mem.store chunk m₂ b ofs v₂ = some m₂' := by
      unfold Mem.store
      rw [if_pos hva₂]
    cases hstore₁
    refine ⟨m₂', hstore₂, ?_⟩
    have hsize : 0 < chunk.size := by cases chunk <;> decide
    have hfirst := Mem.rangePerm_first
      (show ofs < ofs + chunk.size by omega) hvaParts₁.1
    have hbpos : 1 ≤ b := h.sourceWf.block_pos_of_perm hfirst
    refine {
      nextblock := h.nextblock
      perm := ?_
      contents := ?_
      permInv := ?_
      sourceWf := Mem.wf_store h.sourceWf hbpos hstore₁'
      targetWf := Mem.wf_store h.targetWf hbpos hstore₂ }
    · intro block offset kind permission hp
      exact h.perm block offset kind permission hp
    · intro block offset hp
      by_cases hblock : block = b
      · subst block
        simp only
        rw [pmapGetSetSame hbpos, pmapGetSetSame hbpos]
        have henc := Memval.encodeVal_inject chunk hv.toInjectId
        have hlen := Memval.injectList_length henc
        by_cases hin : ofs ≤ offset ∧ offset < ofs + ((encodeVal chunk v₁).length : Int)
        · exact setNInjectInside henc ofs offset _ _ hin.1 hin.2
        · have hout₁ : offset < ofs ∨
              ofs + ((encodeVal chunk v₁).length : Int) ≤ offset := by omega
          have hout₂ : offset < ofs ∨
              ofs + ((encodeVal chunk v₂).length : Int) ≤ offset := by
            rw [← hlen]
            exact hout₁
          rw [Mem.get_setN_outside _ _ _ _ hout₁,
            Mem.get_setN_outside _ _ _ _ hout₂]
          exact h.contents b offset hp
      · simp only
        rw [pmapGetSetNe hblock, pmapGetSetNe hblock]
        exact h.contents block offset hp
    · intro block offset kind permission hp
      exact h.permInv block offset kind permission hp
  · simp_all

private theorem storebytesExtendsPos {m₁ m₂ m₁' : Mem} {b : Block} {ofs : Int}
    {bytes₁ bytes₂ : List Memval} (hpos : 1 ≤ b) (h : Extends m₁ m₂)
    (hstore₁ : Mem.storebytes m₁ b ofs bytes₁ = some m₁')
    (hbytes : Memval.InjectList MemInj.id bytes₁ bytes₂) :
    ∃ m₂', Mem.storebytes m₂ b ofs bytes₂ = some m₂' ∧ Extends m₁' m₂' := by
  have hstore₁' := hstore₁
  unfold Mem.storebytes at hstore₁
  split at hstore₁
  · rename_i hr₁
    have hlen := Memval.injectList_length hbytes
    have hr₂ : Mem.rangePerm m₂ b ofs (ofs + (bytes₂.length : Int))
        .Cur .Writable = true := by
      rw [← hlen]
      exact rangePermExtends h ofs (ofs + (bytes₁.length : Int)) .Cur .Writable hr₁
    let m₂' : Mem :=
      ⟨PMap.set b (Mem.setN bytes₂ ofs (PMap.get b m₂.memContents))
        m₂.memContents, m₂.memAccess, m₂.nextblock⟩
    have hstore₂ : Mem.storebytes m₂ b ofs bytes₂ = some m₂' := by
      unfold Mem.storebytes
      rw [if_pos hr₂]
    cases hstore₁
    refine ⟨m₂', hstore₂, ?_⟩
    refine {
      nextblock := h.nextblock
      perm := by intro block offset kind permission hp; exact h.perm block offset kind permission hp
      contents := ?_
      permInv := by intro block offset kind permission hp; exact h.permInv block offset kind permission hp
      sourceWf := Mem.wf_storebytes h.sourceWf hpos hstore₁'
      targetWf := Mem.wf_storebytes h.targetWf hpos hstore₂ }
    intro block offset hp
    by_cases hblock : block = b
    · subst block
      simp only
      rw [pmapGetSetSame hpos, pmapGetSetSame hpos]
      by_cases hin : ofs ≤ offset ∧ offset < ofs + (bytes₁.length : Int)
      · exact setNInjectInside hbytes ofs offset _ _ hin.1 hin.2
      · have hout₁ : offset < ofs ∨ ofs + (bytes₁.length : Int) ≤ offset := by omega
        have hout₂ : offset < ofs ∨ ofs + (bytes₂.length : Int) ≤ offset := by
          rw [← hlen]
          exact hout₁
        rw [Mem.get_setN_outside _ _ _ _ hout₁,
          Mem.get_setN_outside _ _ _ _ hout₂]
        exact h.contents b offset hp
    · simp only
      rw [pmapGetSetNe hblock, pmapGetSetNe hblock]
      exact h.contents block offset hp
  · simp_all

private theorem ptreeSetZero {A : Type} (v : A) (m : PTree A) :
    PTree.set 0 v m = m := by
  rw [PTree.set.eq_def]
  simp

private theorem pmapSetZero {A : Type} (v : A) (m : PMap A) :
    PMap.set 0 v m = m := by
  cases m with
  | mk default tree =>
      simp only [PMap.set]
      rw [ptreeSetZero]

theorem storebytesExtends {m₁ m₂ m₁' : Mem} {b : Block} {ofs : Int}
    {bytes₁ bytes₂ : List Memval} (h : Extends m₁ m₂)
    (hstore₁ : Mem.storebytes m₁ b ofs bytes₁ = some m₁')
    (hbytes : Memval.InjectList MemInj.id bytes₁ bytes₂) :
    ∃ m₂', Mem.storebytes m₂ b ofs bytes₂ = some m₂' ∧ Extends m₁' m₂' := by
  cases b with
  | zero =>
      have hlen := Memval.injectList_length hbytes
      have hr₁ : Mem.rangePerm m₁ 0 ofs (ofs + (bytes₁.length : Int))
          .Cur .Writable = true := Mem.storebytes_rangePerm hstore₁
      have hr₂ : Mem.rangePerm m₂ 0 ofs (ofs + (bytes₂.length : Int))
          .Cur .Writable = true := by
        rw [← hlen]
        exact rangePermExtends h ofs (ofs + (bytes₁.length : Int)) .Cur .Writable hr₁
      have hs₁ : m₁' = m₁ := by
        unfold Mem.storebytes at hstore₁
        rw [if_pos hr₁] at hstore₁
        simp only [pmapSetZero] at hstore₁
        exact Option.some.inj hstore₁ |>.symm
      subst m₁'
      have hs₂ : Mem.storebytes m₂ 0 ofs bytes₂ = some m₂ := by
        unfold Mem.storebytes
        rw [if_pos hr₂]
        simp only [pmapSetZero]
      exact ⟨m₂, hs₂, h⟩
  | succ b =>
      exact storebytesExtendsPos (Nat.succ_le_succ (Nat.zero_le b)) h hstore₁ hbytes

theorem storevExtends {chunk : MemoryChunk} {m₁ m₂ m₁' : Mem}
    {addr₁ addr₂ v₁ v₂ : Val}
    (h : Extends m₁ m₂) (hstore : Mem.storev chunk m₁ addr₁ v₁ = some m₁')
    (haddr : Val.Lessdef addr₁ addr₂) (hv : Val.Lessdef v₁ v₂) :
    ∃ m₂', Mem.storev chunk m₂ addr₂ v₂ = some m₂' ∧ Extends m₁' m₂' := by
  cases haddr with
  | undef => simp [Mem.storev] at hstore
  | refl =>
      cases addr₁ <;> try { simp [Mem.storev] at hstore }
      simpa only [Mem.storev] using storeExtends h hstore hv

private theorem permAllocNew (hwf : Mem.Wf m) {lo hi ofs : Int}
    {k : PermKind} {p : Permission} (hlo : lo ≤ ofs) (hhi : ofs < hi) :
    Mem.perm (Mem.alloc m lo hi).1 m.nextblock ofs k p = true := by
  simp only [Mem.alloc, Mem.perm]
  rw [pmapGetSetSame hwf.nextblockPos]
  simp only [hlo, hhi, and_self, if_pos, permOrder', Permission.order]
  cases p <;> decide

private theorem permAllocNewInv (hwf : Mem.Wf m) {lo hi ofs : Int}
    {k : PermKind} {p : Permission}
    (hp : Mem.perm (Mem.alloc m lo hi).1 m.nextblock ofs k p = true) :
    lo ≤ ofs ∧ ofs < hi := by
  simp only [Mem.alloc, Mem.perm] at hp
  rw [pmapGetSetSame hwf.nextblockPos] at hp
  split at hp
  · rename_i hr
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hr
  · simp [permOrder'] at hp

private theorem contentsAllocNew (hwf : Mem.Wf m) (lo hi ofs : Int) :
    ZMap.get ofs (PMap.get m.nextblock (Mem.alloc m lo hi).1.memContents) = .Undef := by
  simp only [Mem.alloc]
  rw [pmapGetSetSame hwf.nextblockPos]
  simp [ZMap.init, ZMap.get, PMap.init, PMap.get, PTree.empty, PTree.get]

theorem allocExtends {m₁ m₂ m₁' : Mem} {lo₁ hi₁ lo₂ hi₂ : Int}
    {b : Block} (h : Extends m₁ m₂)
    (halloc₁ : Mem.alloc m₁ lo₁ hi₁ = (m₁', b))
    (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    ∃ m₂', Mem.alloc m₂ lo₂ hi₂ = (m₂', b) ∧ Extends m₁' m₂' := by
  have hb : b = m₁.nextblock := by
    have := congrArg Prod.snd halloc₁
    simpa only [Mem.alloc] using this.symm
  subst b
  have hm₁' : m₁' = (Mem.alloc m₁ lo₁ hi₁).1 := by
    have := congrArg Prod.fst halloc₁
    exact this.symm
  subst m₁'
  let m₂' := (Mem.alloc m₂ lo₂ hi₂).1
  refine ⟨m₂', ?_, ?_⟩
  · change Mem.alloc m₂ lo₂ hi₂ = (m₂', m₁.nextblock)
    simp only [m₂', Mem.alloc]
    rw [h.nextblock]
  · refine {
      nextblock := by simp [m₂', h.nextblock]
      perm := ?_
      contents := ?_
      permInv := ?_
      sourceWf := Mem.wf_alloc m₁ h.sourceWf lo₁ hi₁
      targetWf := Mem.wf_alloc m₂ h.targetWf lo₂ hi₂ }
    · intro block offset kind permission hp
      by_cases hnew : block = m₁.nextblock
      · subst block
        have hr := permAllocNewInv h.sourceWf hp
        rw [h.nextblock]
        exact permAllocNew h.targetWf (by omega) (by omega)
      · have hpOld : Mem.perm m₁ block offset kind permission = true := by
          rwa [Mem.perm_alloc_other m₁ lo₁ hi₁ hnew] at hp
        have htOld := h.perm block offset kind permission hpOld
        have hnew₂ : block ≠ m₂.nextblock := by
          intro heq
          apply hnew
          exact heq.trans h.nextblock.symm
        rw [Mem.perm_alloc_other m₂ lo₂ hi₂ hnew₂]
        exact htOld
    · intro block offset hp
      by_cases hnew : block = m₁.nextblock
      · subst block
        rw [contentsAllocNew h.sourceWf]
        have ht := contentsAllocNew h.targetWf lo₂ hi₂ offset
        rw [← h.nextblock] at ht
        rw [ht]
        exact .undef .Undef
      · have hnew₂ : block ≠ m₂.nextblock := by
          intro heq
          apply hnew
          exact heq.trans h.nextblock.symm
        rw [Mem.memContents_alloc_other m₁ lo₁ hi₁ hnew,
          Mem.memContents_alloc_other m₂ lo₂ hi₂ hnew₂]
        have hpOld : Mem.perm m₁ block offset .Cur .Readable = true := by
          rwa [Mem.perm_alloc_other m₁ lo₁ hi₁ hnew] at hp
        exact h.contents block offset hpOld
    · intro block offset kind permission hp
      by_cases hnew : block = m₁.nextblock
      · subst block
        rw [h.nextblock] at hp
        have hr₂ := permAllocNewInv h.targetWf hp
        by_cases hr₁ : lo₁ ≤ offset ∧ offset < hi₁
        · exact Or.inl (permAllocNew h.sourceWf hr₁.1 hr₁.2)
        · right
          simp only [Mem.alloc, Mem.perm]
          rw [pmapGetSetSame h.sourceWf.nextblockPos]
          simp [hr₁, permOrder']
      · have hnew₂ : block ≠ m₂.nextblock := by
          intro heq
          apply hnew
          exact heq.trans h.nextblock.symm
        have hpOld : Mem.perm m₂ block offset kind permission = true := by
          rwa [Mem.perm_alloc_other m₂ lo₂ hi₂ hnew₂] at hp
        rcases h.permInv block offset kind permission hpOld with hs | hs
        · left
          rwa [Mem.perm_alloc_other m₁ lo₁ hi₁ hnew]
        · right
          rwa [Mem.perm_alloc_other m₁ lo₁ hi₁ hnew]

theorem freeParallelExtends {m₁ m₂ m₁' : Mem} {b : Block} {lo hi : Int}
    (hpos : 1 ≤ b) (h : Extends m₁ m₂)
    (hfree₁ : Mem.free m₁ b lo hi = some m₁') :
    ∃ m₂', Mem.free m₂ b lo hi = some m₂' ∧ Extends m₁' m₂' := by
  have hr₁ := Mem.free_rangePerm hfree₁
  have hr₂ := rangePermExtends h lo hi .Cur .Freeable hr₁
  let m₂' := Mem.uncheckedFree m₂ b lo hi
  have hfree₂ : Mem.free m₂ b lo hi = some m₂' := by
    unfold Mem.free
    rw [if_pos hr₂]
  refine ⟨m₂', hfree₂, ?_⟩
  refine {
    nextblock := by rw [Mem.nextblock_free hfree₁, Mem.nextblock_free hfree₂]; exact h.nextblock
    perm := ?_
    contents := ?_
    permInv := ?_
    sourceWf := Mem.wf_free h.sourceWf hpos hfree₁
    targetWf := Mem.wf_free h.targetWf hpos hfree₂ }
  · intro block offset kind permission hp
    have hpOld := Mem.perm_free_inv hpos hfree₁ hp
    have htOld := h.perm block offset kind permission hpOld
    have hout : block ≠ b ∨ offset < lo ∨ hi ≤ offset := by
      apply Classical.byContradiction
      intro hn
      simp only [not_or] at hn
      have heq : block = b := Classical.not_not.mp hn.1
      subst block
      have hlo : lo ≤ offset := by omega
      have hhi : offset < hi := by omega
      have hz := Mem.perm_free_removed (k := kind) (p := permission)
        hpos hfree₁ hlo hhi
      rw [hz] at hp
      contradiction
    rwa [Mem.perm_free_outside hpos hfree₂ hout]
  · intro block offset hp
    rw [Mem.memContents_free hfree₁, Mem.memContents_free hfree₂]
    exact h.contents block offset (Mem.perm_free_inv hpos hfree₁ hp)
  · intro block offset kind permission hp
    have htOld := Mem.perm_free_inv hpos hfree₂ hp
    rcases h.permInv block offset kind permission htOld with hs | hs
    · have hout : block ≠ b ∨ offset < lo ∨ hi ≤ offset := by
        apply Classical.byContradiction
        intro hn
        simp only [not_or] at hn
        have heq : block = b := Classical.not_not.mp hn.1
        subst block
        have hlo : lo ≤ offset := by omega
        have hhi : offset < hi := by omega
        have hz := Mem.perm_free_removed (k := kind) (p := permission)
          hpos hfree₂ hlo hhi
        rw [hz] at hp
        contradiction
      left
      rwa [Mem.perm_free_outside hpos hfree₁ hout]
    · right
      cases hpNew : Mem.perm m₁' block offset .Max .Nonempty
      · rfl
      · have hpOld := Mem.perm_free_inv hpos hfree₁ hpNew
        rw [hs] at hpOld
        contradiction

end Mem
end CompCert
