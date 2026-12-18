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
import CompCert.Common.MemoryProof
import CompCert.Common.MemdataProof

/-!
# Store, allocation, and deallocation lemmas

Kept separate from `MemoryProof.lean` so its injection/unchanged-memory core
remains a stable dependency for the semantic developments.
-/

namespace CompCert
namespace Mem

private theorem zIndex_pos_store (p : Int) : 1 ≤ zIndex p := by
  unfold zIndex
  split
  · exact Nat.le_refl 1
  · rename_i hp0
    split
    · rename_i hp
      have hpcast : (p.toNat : Int) = p := Int.toNat_of_nonneg (by omega)
      have hn : 1 ≤ p.toNat := by omega
      have hmul : 1 ≤ 2 * p.toNat := by omega
      exact hmul
    · exact Nat.le_add_left 1 (2 * (-p).toNat)

private theorem pmap_get_set_same_store {A : Type} {p : Positive} (hp : 1 ≤ p)
    (v : A) (m : PMap A) : PMap.get p (PMap.set p v m) = v := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_same hp]
  simp

private theorem pmap_get_set_ne_store {A : Type} {p q : Positive} (h : p ≠ q)
    (v : A) (m : PMap A) : PMap.get p (PMap.set q v m) = PMap.get p m := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_ne h]

private theorem rangePerm_of_perm_imp {m₁ m₂ : Mem} {b : Block}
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
        rangePerm_of_perm_imp (lo + 1) hi k p
          (fun i hlo hhi hp => himp i (by omega) hhi hp) hr.2⟩
    · rename_i hn
      omega
  · rename_i hn
    split
    · rename_i hlt
      omega
    · rfl
termination_by (hi - lo).toNat
decreasing_by omega

private theorem rangePerm_eq_of_perm_eq {m₁ m₂ : Mem} {b : Block}
    (lo hi : Int) (k : PermKind) (p : Permission)
    (heq : ∀ i, lo ≤ i → i < hi →
      Mem.perm m₁ b i k p = Mem.perm m₂ b i k p) :
    Mem.rangePerm m₁ b lo hi k p = Mem.rangePerm m₂ b lo hi k p := by
  cases h₁ : Mem.rangePerm m₁ b lo hi k p <;>
    cases h₂ : Mem.rangePerm m₂ b lo hi k p <;> try rfl
  · have := rangePerm_of_perm_imp (m₁ := m₂) (m₂ := m₁) lo hi k p
      (fun i hlo hhi hp => by rw [heq i hlo hhi]; exact hp) h₂
    simp [h₁] at this
  · have := rangePerm_of_perm_imp (m₁ := m₁) (m₂ := m₂) lo hi k p
      (fun i hlo hhi hp => by rw [← heq i hlo hhi]; exact hp) h₁
    simp [h₂] at this

private theorem perm_writable_readable {m : Mem} {b : Block} {ofs : Int} {k : PermKind}
    (hp : Mem.perm m b ofs k .Writable = true) :
    Mem.perm m b ofs k .Readable = true := by
  unfold Mem.perm permOrder' Permission.order Permission.rank at hp ⊢
  cases hacc : PMap.get b m.memAccess ofs k with
  | none => simp [hacc] at hp
  | some p => cases p <;> simp [hacc] at hp ⊢

private theorem rangePerm_writable_readable {m : Mem} {b : Block}
    (lo hi : Int) (k : PermKind)
    (hr : Mem.rangePerm m b lo hi k .Writable = true) :
    Mem.rangePerm m b lo hi k .Readable = true := by
  rw [Mem.rangePerm] at hr ⊢
  split at hr
  · rename_i hlt
    split
    · simp only [Bool.and_eq_true] at hr ⊢
      exact ⟨perm_writable_readable hr.1,
        rangePerm_writable_readable (lo + 1) hi k hr.2⟩
    · rename_i hn
      omega
  · rename_i hn
    split
    · rename_i hlt
      omega
    · rfl
termination_by (hi - lo).toNat
decreasing_by omega

/-- The structural heart of `load_store_same`: this version deliberately
states the exact byte-level result and does not hide the `Memdata` decoding
lemma. -/
theorem load_store_same_raw {chunk : MemoryChunk} {m m' : Mem} {b : Block}
    {ofs : Int} {v : Val} (hpos : 1 ≤ b)
    (hs : Mem.store chunk m b ofs v = some m') :
    Mem.load chunk m' b ofs = some (decodeVal chunk (encodeVal chunk v)) := by
  have hvaW : Mem.validAccess m chunk b ofs .Writable = true := by
    unfold Mem.store at hs
    split at hs
    · assumption
    · contradiction
  have hvaR : Mem.validAccess m chunk b ofs .Readable = true := by
    simp only [Mem.validAccess, Bool.and_eq_true] at hvaW ⊢
    exact ⟨rangePerm_writable_readable ofs (ofs + chunk.size) .Cur hvaW.1, hvaW.2⟩
  unfold Mem.load
  have hvaR' : Mem.validAccess m' chunk b ofs .Readable = true := by
    unfold Mem.validAccess at hvaR ⊢
    rw [rangePerm_store hs]
    exact hvaR
  rw [if_pos hvaR']
  congr 2
  unfold Mem.store at hs
  split at hs
  · cases hs
    simp only
    rw [pmap_get_set_same_store hpos]
    rw [← encodeVal_length chunk v]
    exact getN_setN_same (encodeVal chunk v) ofs (PMap.get b m.memContents)
  · contradiction

/-- Standard presentation, parameterized by the remaining `Memdata` fact. -/
theorem load_store_same_of_decode {chunk : MemoryChunk} {m m' : Mem} {b : Block}
    {ofs : Int} {v : Val} (hpos : 1 ≤ b)
    (hs : Mem.store chunk m b ofs v = some m')
    (hdecode : decodeVal chunk (encodeVal chunk v) = Val.loadResult chunk v) :
    Mem.load chunk m' b ofs = some (Val.loadResult chunk v) := by
  rw [← hdecode]
  exact load_store_same_raw hpos hs

theorem load_store_same {chunk : MemoryChunk} {m m' : Mem} {b : Block}
    {ofs : Int} {v : Val} (hpos : 1 ≤ b)
    (hs : Mem.store chunk m b ofs v = some m') :
    Mem.load chunk m' b ofs = some (Val.loadResult chunk v) :=
  load_store_same_of_decode hpos hs (decodeVal_encodeVal chunk v)

/-- Address-valued wrapper for a store followed by a load at the same address. -/
theorem loadv_storev_same_of_decode {chunk : MemoryChunk} {m m' : Mem}
    {b : Block} {ofs : Ptrofs} {v : Val} (hpos : 1 ≤ b)
    (hs : Mem.storev chunk m (.Vptr b ofs) v = some m')
    (hdecode : decodeVal chunk (encodeVal chunk v) = Val.loadResult chunk v) :
    Mem.loadv chunk m' (.Vptr b ofs) = some (Val.loadResult chunk v) := by
  exact load_store_same_of_decode hpos hs hdecode

theorem loadv_storev_same {chunk : MemoryChunk} {m m' : Mem}
    {b : Block} {ofs : Ptrofs} {v : Val} (hpos : 1 ≤ b)
    (hs : Mem.storev chunk m (.Vptr b ofs) v = some m') :
    Mem.loadv chunk m' (.Vptr b ofs) = some (Val.loadResult chunk v) :=
  load_store_same hpos hs

/-- Address-valued wrapper for non-overlapping accesses. -/
theorem loadv_storev_other {storeChunk loadChunk : MemoryChunk} {m m' : Mem}
    {storeBlock loadBlock : Block} {storeOfs loadOfs : Ptrofs}
    {stored loaded : Val} (hpos : 1 ≤ storeBlock)
    (hs : Mem.storev storeChunk m (.Vptr storeBlock storeOfs) stored = some m')
    (hl : Mem.loadv loadChunk m (.Vptr loadBlock loadOfs) = some loaded)
    (hsep : loadBlock ≠ storeBlock ∨
      Ptrofs.unsigned loadOfs + loadChunk.size ≤ Ptrofs.unsigned storeOfs ∨
      Ptrofs.unsigned storeOfs + storeChunk.size ≤ Ptrofs.unsigned loadOfs) :
    Mem.loadv loadChunk m' (.Vptr loadBlock loadOfs) = some loaded := by
  exact load_store_other hpos hs hl hsep

theorem free_result {m m' : Mem} {b : Block} {lo hi : Int}
    (hf : Mem.free m b lo hi = some m') : m' = Mem.uncheckedFree m b lo hi := by
  unfold Mem.free at hf
  split at hf
  · exact Option.some.inj hf |>.symm
  · contradiction

theorem memContents_free {m m' : Mem} {b : Block} {lo hi : Int}
    (hf : Mem.free m b lo hi = some m') : m'.memContents = m.memContents := by
  rw [free_result hf]
  rfl

theorem free_rangePerm {m m' : Mem} {b : Block} {lo hi : Int}
    (hf : Mem.free m b lo hi = some m') :
    Mem.rangePerm m b lo hi .Cur .Freeable = true := by
  unfold Mem.free at hf
  split at hf
  · assumption
  · contradiction

theorem perm_free_outside {m m' : Mem} {freed b : Block} {lo hi ofs : Int}
    {k : PermKind} {p : Permission} (hpos : 1 ≤ freed)
    (hf : Mem.free m freed lo hi = some m')
    (hout : b ≠ freed ∨ ofs < lo ∨ hi ≤ ofs) :
    Mem.perm m' b ofs k p = Mem.perm m b ofs k p := by
  rw [free_result hf]
  unfold Mem.uncheckedFree Mem.perm
  simp only
  by_cases hne : b ≠ freed
  · rw [pmap_get_set_ne_store hne]
  · have heq : b = freed := Classical.not_not.mp hne
    subst b
    rw [pmap_get_set_same_store hpos]
    rcases hout with hbad | hout
    · exact absurd rfl hbad
    · rcases hout with h | h
      · simp [show ¬ lo ≤ ofs by omega]
      · by_cases hlo : lo ≤ ofs
        · simp [hlo, show ¬ ofs < hi by omega]
        · simp [hlo]

theorem perm_free_removed {m m' : Mem} {b : Block} {lo hi ofs : Int}
    {k : PermKind} {p : Permission} (hpos : 1 ≤ b)
    (hf : Mem.free m b lo hi = some m') (hlo : lo ≤ ofs) (hhi : ofs < hi) :
    Mem.perm m' b ofs k p = false := by
  rw [free_result hf]
  unfold Mem.uncheckedFree Mem.perm
  simp only
  rw [pmap_get_set_same_store hpos]
  simp [hlo, hhi, permOrder']

theorem perm_free_inv {m m' : Mem} {freed b : Block} {lo hi ofs : Int}
    {k : PermKind} {p : Permission} (hpos : 1 ≤ freed)
    (hf : Mem.free m freed lo hi = some m')
    (hp : Mem.perm m' b ofs k p = true) : Mem.perm m b ofs k p = true := by
  by_cases hb : b = freed
  · subst b
    by_cases hlo : lo ≤ ofs
    · by_cases hhi : ofs < hi
      · rw [perm_free_removed hpos hf hlo hhi] at hp
        contradiction
      · rwa [perm_free_outside hpos hf (Or.inr (Or.inr (by omega)))] at hp
    · rwa [perm_free_outside hpos hf (Or.inr (Or.inl (by omega)))] at hp
  · rwa [perm_free_outside hpos hf (Or.inl hb)] at hp

theorem load_free {m m' : Mem} {freed b : Block} {lo hi ofs : Int}
    {chunk : MemoryChunk} (hpos : 1 ≤ freed)
    (hf : Mem.free m freed lo hi = some m')
    (hout : ∀ i, ofs ≤ i → i < ofs + chunk.size →
      b ≠ freed ∨ i < lo ∨ hi ≤ i) :
    Mem.load chunk m' b ofs = Mem.load chunk m b ofs := by
  unfold Mem.load
  have hr := rangePerm_eq_of_perm_eq (m₁ := m') (m₂ := m) ofs
    (ofs + chunk.size) .Cur .Readable
    (fun i hlo hhi => perm_free_outside hpos hf (hout i hlo hhi))
  have hva : Mem.validAccess m' chunk b ofs .Readable =
      Mem.validAccess m chunk b ofs .Readable := by
    unfold Mem.validAccess
    rw [hr]
  rw [hva]
  split
  · rw [memContents_free hf]
  · rfl

end Mem
end CompCert
