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
import CompCert.Common.MemoryStoreProof

/-! Remaining elementary allocation, free, and byte-store properties. -/

namespace CompCert
namespace Mem

private theorem zIndex_pos_alloc (p : Int) : 1 ≤ zIndex p := by
  unfold zIndex
  split
  · exact Nat.le_refl 1
  · split
    · rename_i hp
      have hpcast : (p.toNat : Int) = p := Int.toNat_of_nonneg (by omega)
      have hn : 1 ≤ p.toNat := by omega
      exact show 1 ≤ 2 * p.toNat by omega
    · exact Nat.le_add_left 1 (2 * (-p).toNat)

private theorem pmap_get_set_same_alloc {A : Type} {p : Positive} (hp : 1 ≤ p)
    (v : A) (m : PMap A) : PMap.get p (PMap.set p v m) = v := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_same hp]
  simp

private theorem pmap_get_set_ne_alloc {A : Type} {p q : Positive} (h : p ≠ q)
    (v : A) (m : PMap A) : PMap.get p (PMap.set q v m) = PMap.get p m := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_ne h]

private theorem perm_writable_readable_alloc {m : Mem} {b : Block} {ofs : Int}
    {k : PermKind} (hp : Mem.perm m b ofs k .Writable = true) :
    Mem.perm m b ofs k .Readable = true := by
  unfold Mem.perm permOrder' Permission.order Permission.rank at hp ⊢
  cases hacc : PMap.get b m.memAccess ofs k with
  | none => simp [hacc] at hp
  | some p => cases p <;> simp [hacc] at hp ⊢

private theorem rangePerm_writable_readable_alloc {m : Mem} {b : Block}
    (lo hi : Int) (k : PermKind)
    (hr : Mem.rangePerm m b lo hi k .Writable = true) :
    Mem.rangePerm m b lo hi k .Readable = true := by
  rw [Mem.rangePerm] at hr ⊢
  split at hr
  · rename_i hlt
    split
    · simp only [Bool.and_eq_true] at hr ⊢
      exact ⟨perm_writable_readable_alloc hr.1,
        rangePerm_writable_readable_alloc (lo + 1) hi k hr.2⟩
    · rename_i hn; omega
  · rename_i hn
    split
    · rename_i hlt; omega
    · rfl
termination_by (hi - lo).toNat
decreasing_by omega

theorem validBlock_alloc_old (m : Mem) (lo hi : Int) {b : Block}
    (hb : Mem.validBlock m b = true) : Mem.validBlock (Mem.alloc m lo hi).1 b = true := by
  exact validBlock_unchangedOn (alloc_unchangedOn (fun _ _ => True) m lo hi) hb

theorem load_alloc_other (m : Mem) (lo hi : Int)
    {chunk : MemoryChunk} {b : Block} {ofs : Int} {v : Val}
    (hb : Mem.validBlock m b = true) (hl : Mem.load chunk m b ofs = some v) :
    Mem.load chunk (Mem.alloc m lo hi).1 b ofs = some v := by
  apply load_unchangedOn (alloc_unchangedOn (fun _ _ => True) m lo hi) hb (v := v)
  · intros; exact True.intro
  · exact hl

theorem loadbytes_alloc_other (m : Mem) (lo hi : Int)
    {b : Block} {ofs n : Int} {bytes : List Memval}
    (hb : Mem.validBlock m b = true) (hl : Mem.loadbytes m b ofs n = some bytes) :
    Mem.loadbytes (Mem.alloc m lo hi).1 b ofs n = some bytes := by
  apply loadbytes_unchangedOn (alloc_unchangedOn (fun _ _ => True) m lo hi) hb
  · intros; exact True.intro
  · exact hl

theorem storebytes_rangePerm {m m' : Mem} {b : Block} {ofs : Int}
    {bytes : List Memval} (hs : Mem.storebytes m b ofs bytes = some m') :
    Mem.rangePerm m b ofs (ofs + (bytes.length : Int)) .Cur .Writable = true := by
  unfold Mem.storebytes at hs
  split at hs
  · assumption
  · contradiction

theorem store_to_storebytes {m m' : Mem} {b : Block} {ofs : Int}
    {chunk : MemoryChunk} {v : Val}
    (hs : Mem.store chunk m b ofs v = some m') :
    Mem.storebytes m b ofs (encodeVal chunk v) = some m' := by
  unfold Mem.store at hs
  unfold Mem.storebytes
  split at hs
  · rename_i hva
    simp only [Mem.validAccess, Bool.and_eq_true] at hva
    have hlen : (((encodeVal chunk v).length : Nat) : Int) = chunk.size := by
      rw [encodeVal_length]
      cases chunk <;> rfl
    rw [hlen, if_pos hva.1]
    exact hs
  · contradiction

theorem storebytes_to_store {m m' : Mem} {b : Block} {ofs : Int}
    {chunk : MemoryChunk} {v : Val}
    (hs : Mem.storebytes m b ofs (encodeVal chunk v) = some m')
    (halign : zdivides chunk.align ofs = true) :
    Mem.store chunk m b ofs v = some m' := by
  unfold Mem.storebytes at hs
  unfold Mem.store
  split at hs
  · rename_i hr
    have hlen : (((encodeVal chunk v).length : Nat) : Int) = chunk.size := by
      rw [encodeVal_length]
      cases chunk <;> rfl
    rw [hlen] at hr
    have hva : Mem.validAccess m chunk b ofs .Writable = true := by
      simp [Mem.validAccess, hr, halign]
    rw [if_pos hva]
    exact hs
  · contradiction

private theorem rangePerm_storebytes_forward {m m' : Mem} {storedBlock : Block}
    {storedOfs : Int} {bytes : List Memval}
    (hs : Mem.storebytes m storedBlock storedOfs bytes = some m')
    (b : Block) (lo hi : Int) (k : PermKind) (p : Permission)
    (hr : Mem.rangePerm m b lo hi k p = true) :
    Mem.rangePerm m' b lo hi k p = true := by
  rw [Mem.rangePerm] at hr ⊢
  split at hr
  · rename_i hlt
    split
    · simp only [Bool.and_eq_true] at hr ⊢
      refine ⟨?_, rangePerm_storebytes_forward hs b (lo + 1) hi k p hr.2⟩
      rw [perm_storebytes hs]
      exact hr.1
    · rename_i hn; omega
  · rename_i hn
    split
    · rename_i hlt; omega
    · rfl
termination_by (hi - lo).toNat
decreasing_by omega

private theorem rangePerm_of_perm_imp_alloc {m₁ m₂ : Mem} {b : Block}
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
        rangePerm_of_perm_imp_alloc (lo + 1) hi k p
          (fun i hlo hhi hp => himp i (by omega) hhi hp) hr.2⟩
    · rename_i hn; omega
  · rename_i hn
    split
    · rename_i hlt; omega
    · rfl
termination_by (hi - lo).toNat
decreasing_by omega

private theorem rangePerm_eq_of_pointwise_alloc {m₁ m₂ : Mem} {b : Block}
    (lo hi : Int) (k : PermKind) (p : Permission)
    (heq : ∀ i, lo ≤ i → i < hi →
      Mem.perm m₁ b i k p = Mem.perm m₂ b i k p) :
    Mem.rangePerm m₁ b lo hi k p = Mem.rangePerm m₂ b lo hi k p := by
  cases h₁ : Mem.rangePerm m₁ b lo hi k p <;>
    cases h₂ : Mem.rangePerm m₂ b lo hi k p <;> try rfl
  · have h := rangePerm_of_perm_imp_alloc (m₁ := m₂) (m₂ := m₁)
      lo hi k p (fun i hlo hhi hp => by rw [heq i hlo hhi]; exact hp) h₂
    simp [h₁] at h
  · have h := rangePerm_of_perm_imp_alloc (m₁ := m₁) (m₂ := m₂)
      lo hi k p (fun i hlo hhi hp => by rw [← heq i hlo hhi]; exact hp) h₁
    simp [h₂] at h

theorem perm_alloc_other (m : Mem) (lo hi : Int) {b : Block} {ofs : Int}
    {k : PermKind} {p : Permission} (hne : b ≠ m.nextblock) :
    Mem.perm (Mem.alloc m lo hi).1 b ofs k p = Mem.perm m b ofs k p := by
  simp only [Mem.alloc, Mem.perm]
  rw [pmap_get_set_ne_alloc hne]

theorem memContents_alloc_other (m : Mem) (lo hi : Int) {b : Block}
    (hne : b ≠ m.nextblock) :
    PMap.get b (Mem.alloc m lo hi).1.memContents = PMap.get b m.memContents := by
  simp only [Mem.alloc]
  rw [pmap_get_set_ne_alloc hne]

theorem rangePerm_alloc_other (m : Mem) (lo hi : Int) {b : Block}
    {rlo rhi : Int} {k : PermKind} {p : Permission}
    (hne : b ≠ m.nextblock) :
    Mem.rangePerm (Mem.alloc m lo hi).1 b rlo rhi k p =
      Mem.rangePerm m b rlo rhi k p := by
  apply rangePerm_eq_of_pointwise_alloc
  intro i _ _
  exact perm_alloc_other m lo hi hne

theorem rangePerm_free_outside {m m' : Mem} {freed b : Block}
    {lo hi rlo rhi : Int} {k : PermKind} {p : Permission}
    (hpos : 1 ≤ freed) (hf : Mem.free m freed lo hi = some m')
    (hout : ∀ i, rlo ≤ i → i < rhi →
      b ≠ freed ∨ i < lo ∨ hi ≤ i) :
    Mem.rangePerm m' b rlo rhi k p = Mem.rangePerm m b rlo rhi k p := by
  apply rangePerm_eq_of_pointwise_alloc
  intro i hlo hhi
  exact perm_free_outside hpos hf (hout i hlo hhi)

private theorem mapped_ne_nextblock {f : MemInj} {m₁ m₂ : Mem}
    (hinj : Mem.Inject f m₁ m₂) {b₁ b₂ : Block} {delta : Int}
    (hm : f b₁ = some (b₂, delta)) : b₁ ≠ m₁.nextblock := by
  have hv := validBlock_inject_source hinj hm
  intro heq
  subst b₁
  have hf := fresh_block_alloc m₁ 0 0
  simp only [alloc_result] at hf
  rw [hf] at hv
  contradiction

/-- Allocating an unmapped source block preserves a memory injection.  The
existing injection itself is a valid witness because injections cannot map a
source block that was fresh before the allocation. -/
theorem alloc_left_unmapped_inject {f : MemInj} {m₁ m₂ : Mem}
    (hinj : Mem.Inject f m₁ m₂) (lo hi : Int) :
    ∃ f', Mem.Inject f' (Mem.alloc m₁ lo hi).1 m₂ ∧
      MemInj.Incr f f' ∧
      f' (Mem.alloc m₁ lo hi).2 = none ∧
      ∀ b, b ≠ (Mem.alloc m₁ lo hi).2 → f' b = f b := by
  have hfresh : f m₁.nextblock = none :=
    hinj.freeblocks m₁.nextblock (fresh_block_alloc m₁ lo hi)
  refine ⟨f, ?_, MemInj.incr_refl f, ?_, ?_⟩
  · refine {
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
        have hne := mapped_ne_nextblock hinj hm
        rw [perm_alloc_other m₁ lo hi hne] at hp
        exact hinj.core.perm b₁ b₂ delta ofs k p hm hp
      · intro b₁ b₂ delta chunk ofs p hm hr
        have hne := mapped_ne_nextblock hinj hm
        rw [rangePerm_alloc_other m₁ lo hi hne] at hr
        exact hinj.core.align b₁ b₂ delta chunk ofs p hm hr
      · intro b₁ ofs b₂ delta hm hp
        have hne := mapped_ne_nextblock hinj hm
        rw [perm_alloc_other m₁ lo hi hne] at hp
        rw [memContents_alloc_other m₁ lo hi hne]
        exact hinj.core.memval b₁ ofs b₂ delta hm hp
    · intro b hv
      by_cases hnew : b = m₁.nextblock
      · subst b
        exact hfresh
      · apply hinj.freeblocks b
        cases hold : Mem.validBlock m₁ b with
        | false => rfl
        | true =>
            have hvalid := validBlock_alloc_old m₁ lo hi hold
            rw [hv] at hvalid
            contradiction
    · intro b₁ b₁' delta₁ b₂ b₂' delta₂ ofs₁ ofs₂ hne hm₁ hm₂ hp₁ hp₂
      have hnew₁ := mapped_ne_nextblock hinj hm₁
      have hnew₂ := mapped_ne_nextblock hinj hm₂
      rw [perm_alloc_other m₁ lo hi hnew₁] at hp₁
      rw [perm_alloc_other m₁ lo hi hnew₂] at hp₂
      exact hinj.noOverlap b₁ b₁' delta₁ b₂ b₂' delta₂ ofs₁ ofs₂
        hne hm₁ hm₂ hp₁ hp₂
    · intro b b' delta ofs hm hp
      have hnew := mapped_ne_nextblock hinj hm
      rcases hp with hp | hp
      · rw [perm_alloc_other m₁ lo hi hnew] at hp
        exact hinj.representable b b' delta ofs hm (Or.inl hp)
      · rw [perm_alloc_other m₁ lo hi hnew] at hp
        exact hinj.representable b b' delta ofs hm (Or.inr hp)
    · intro b₁ ofs b₂ delta k p hm hp
      have hnew := mapped_ne_nextblock hinj hm
      have hold := hinj.permInv b₁ ofs b₂ delta k p hm hp
      rcases hold with hold | hold
      · left
        rwa [perm_alloc_other m₁ lo hi hnew]
      · right
        rwa [perm_alloc_other m₁ lo hi hnew]
  · simpa only [alloc_result] using hfresh
  · intro b _
    rfl

theorem loadbytes_storebytes_same {m m' : Mem} {b : Block} {ofs : Int}
    {bytes : List Memval} (hpos : 1 ≤ b)
    (hs : Mem.storebytes m b ofs bytes = some m') :
    Mem.loadbytes m' b ofs bytes.length = some bytes := by
  have hrW := storebytes_rangePerm hs
  have hrR := rangePerm_writable_readable_alloc ofs (ofs + (bytes.length : Int)) .Cur hrW
  have hrR' := rangePerm_storebytes_forward hs b ofs (ofs + (bytes.length : Int))
    .Cur .Readable hrR
  unfold Mem.loadbytes
  rw [if_pos hrR']
  congr 2
  unfold Mem.storebytes at hs
  split at hs
  · cases hs
    simp only
    rw [pmap_get_set_same_alloc hpos]
    exact getN_setN_same bytes ofs (PMap.get b m.memContents)
  · contradiction

theorem load_storebytes_other_block {m m' : Mem} {stored b : Block}
    {storeOfs : Int} {bytes : List Memval} {chunk : MemoryChunk}
    {loadOfs : Int} {v : Val}
    (hs : Mem.storebytes m stored storeOfs bytes = some m')
    (hl : Mem.load chunk m b loadOfs = some v) (hne : b ≠ stored) :
    Mem.load chunk m' b loadOfs = some v := by
  unfold Mem.load at hl ⊢
  split at hl
  · rename_i hva
    have hva' : Mem.validAccess m' chunk b loadOfs .Readable = true := by
      simp only [Mem.validAccess, Bool.and_eq_true] at hva ⊢
      exact ⟨rangePerm_storebytes_forward hs b loadOfs
        (loadOfs + chunk.size) .Cur .Readable hva.1, hva.2⟩
    rw [if_pos hva']
    cases hl
    congr 2
    unfold Mem.storebytes at hs
    split at hs
    · cases hs
      simp only
      rw [pmap_get_set_ne_alloc hne]
    · contradiction
  · contradiction

end Mem
end CompCert
