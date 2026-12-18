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
import CompCert.Common.MemoryInjectProof

/-! Store-facing memory injection lemmas, isolated from the allocation layer. -/

namespace CompCert

namespace Memval

private theorem injBytes_inject (f : MemInj) (bytes : List CompCert.Byte) :
    InjectList f (injBytes bytes) (injBytes bytes) := by
  induction bytes with
  | nil => exact .nil
  | cons b bytes ih => exact .cons (.byte b) ih

private theorem replicate_undef_inject (f : MemInj) (n : Nat) :
    InjectList f (List.replicate n .Undef) (List.replicate n .Undef) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons (.undef .Undef) ih

private theorem replicate_undef_inject_any (f : MemInj) (values : List Memval) :
    InjectList f (List.replicate values.length .Undef) values := by
  induction values with
  | nil => exact .nil
  | cons value values ih => exact .cons (.undef value) ih

private theorem replicate_chunk_inject_encode (f : MemInj) (chunk : MemoryChunk)
    (v : Val) :
    InjectList f (List.replicate (sizeChunkNat chunk) .Undef) (encodeVal chunk v) := by
  have h := replicate_undef_inject_any f (encodeVal chunk v)
  rw [Mem.encodeVal_length] at h
  exact h

private theorem injValueRec_inject {f : MemInj} {v₁ v₂ : Val}
    (hv : Val.Inject f v₁ v₂) (n : Nat) (q : Quantity) :
    InjectList f (injValueRec n v₁ q) (injValueRec n v₂ q) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons (.fragment q n hv) ih

private theorem injValue_inject {f : MemInj} {v₁ v₂ : Val}
    (hv : Val.Inject f v₁ v₂) (q : Quantity) :
    InjectList f (injValue q v₁) (injValue q v₂) :=
  injValueRec_inject hv q.sizeNat q

theorem encodeVal_inject {f : MemInj} {v₁ v₂ : Val} (chunk : MemoryChunk)
    (hv : Val.Inject f v₁ v₂) :
    InjectList f (encodeVal chunk v₁) (encodeVal chunk v₂) := by
  cases hv with
  | int i =>
      cases chunk <;> simp only [encodeVal] <;>
        first | exact injBytes_inject f _ | exact replicate_undef_inject f _ |
          exact injValue_inject (.int i) _
  | long i =>
      cases chunk <;> simp only [encodeVal] <;>
        first | exact injBytes_inject f _ | exact replicate_undef_inject f _ |
          exact injValue_inject (.long i) _
  | float x =>
      cases chunk <;> simp only [encodeVal] <;>
        first | exact injBytes_inject f _ | exact replicate_undef_inject f _ |
          exact injValue_inject (.float x) _
  | single x =>
      cases chunk <;> simp only [encodeVal] <;>
        first | exact injBytes_inject f _ | exact replicate_undef_inject f _ |
          exact injValue_inject (.single x) _
  | ptr b₁ ofs₁ b₂ ofs₂ delta hm ho =>
      cases chunk <;> simp only [encodeVal]
      all_goals first
        | split <;>
            first | exact replicate_undef_inject f _ |
              exact injValue_inject (.ptr b₁ ofs₁ b₂ ofs₂ delta hm ho) _
        | exact replicate_undef_inject f _
        | exact injValue_inject (.ptr b₁ ofs₁ b₂ ofs₂ delta hm ho) _
  | undef =>
      cases chunk with
      | Many32 =>
          simpa only [encodeVal] using (injValue_inject (f := f) (.undef v₂) .Q32)
      | Many64 =>
          simpa only [encodeVal] using (injValue_inject (f := f) (.undef v₂) .Q64)
      | Mbool | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned |
        Mint32 | Mint64 | Mfloat32 | Mfloat64 =>
          exact replicate_chunk_inject_encode f _ v₂

theorem injectList_length {f : MemInj} {l₁ l₂ : List Memval}
    (h : InjectList f l₁ l₂) : l₁.length = l₂.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

end Memval

namespace Mem

private theorem zIndex_pos_storeinj (p : Int) : 1 ≤ zIndex p := by
  unfold zIndex
  split
  · exact Nat.le_refl 1
  · split
    · rename_i hp
      have hpcast : (p.toNat : Int) = p := Int.toNat_of_nonneg (by omega)
      have hn : 1 ≤ p.toNat := by omega
      exact show 1 ≤ 2 * p.toNat by omega
    · exact Nat.le_add_left 1 (2 * (-p).toNat)

private theorem zmap_get_set_same_storeinj {A : Type} (p : Int) (v : A) (m : ZMap A) :
    ZMap.get p (ZMap.set p v m) = v := by
  simp only [ZMap.get, ZMap.set, PMap.get, PMap.set]
  rw [PTree.get_set_same]
  · simp
  · exact zIndex_pos_storeinj p

private theorem setN_inject_inside {f : MemInj} {l₁ l₂ : List Memval}
    (hl : Memval.InjectList f l₁ l₂) (p q delta : Int)
    (c₁ c₂ : ZMap Memval) (hlo : p ≤ q)
    (hhi : q < p + (l₁.length : Int)) :
    Memval.Inject f
      (ZMap.get q (Mem.setN l₁ p c₁))
      (ZMap.get (q + delta) (Mem.setN l₂ (p + delta) c₂)) := by
  induction hl generalizing p q c₁ c₂ with
  | nil =>
      simp at hhi
      omega
  | @cons mv₁ mv₂ tail₁ tail₂ hmv _ ih =>
      simp only [Mem.setN]
      by_cases heq : q = p
      · subst q
        rw [get_setN_outside tail₁ (p + 1) p]
        · rw [zmap_get_set_same_storeinj]
          have hout₂ : p + delta < p + delta + 1 := by omega
          rw [get_setN_outside tail₂ (p + delta + 1) (p + delta)
            (ZMap.set (p + delta) mv₂ c₂) (Or.inl hout₂)]
          rw [zmap_get_set_same_storeinj]
          exact hmv
        · exact Or.inl (by omega)
      · have hgt : p + 1 ≤ q := by omega
        have htail : q < p + 1 + (tail₁.length : Int) := by
          simp at hhi
          omega
        simpa only [Int.add_assoc, Int.add_comm, Int.add_left_comm] using
          ih (p + 1) q (ZMap.set p mv₁ c₁)
            (ZMap.set (p + delta) mv₂ c₂) hgt htail

private theorem pmap_get_set_same_storeinj {A : Type} {p : Positive} (hpos : 1 ≤ p)
    (v : A) (m : PMap A) : PMap.get p (PMap.set p v m) = v := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_same hpos]
  simp

private theorem pmap_get_set_ne_storeinj {A : Type} {p q : Positive} (hne : p ≠ q)
    (v : A) (m : PMap A) : PMap.get p (PMap.set q v m) = PMap.get p m := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_ne hne]

private theorem memContents_storebytes_same_storeinj {m m' : Mem} {b : Block}
    {ofs : Int} {bytes : List Memval} (hpos : 1 ≤ b)
    (hs : Mem.storebytes m b ofs bytes = some m') :
    PMap.get b m'.memContents = Mem.setN bytes ofs (PMap.get b m.memContents) := by
  unfold Mem.storebytes at hs
  split at hs
  · cases hs
    simp only
    rw [pmap_get_set_same_storeinj hpos]
  · contradiction

private theorem memContents_storebytes_other_storeinj {m m' : Mem} {stored b : Block}
    {ofs : Int} {bytes : List Memval}
    (hs : Mem.storebytes m stored ofs bytes = some m') (hne : b ≠ stored) :
    PMap.get b m'.memContents = PMap.get b m.memContents := by
  unfold Mem.storebytes at hs
  split at hs
  · cases hs
    simp only
    rw [pmap_get_set_ne_storeinj hne]
  · contradiction

private theorem perm_of_range_storeinj {m : Mem} {b : Block} {lo hi i : Int}
    {k : PermKind} {p : Permission}
    (hr : Mem.rangePerm m b lo hi k p = true) (hlo : lo ≤ i) (hhi : i < hi) :
    Mem.perm m b i k p = true := by
  rw [Mem.rangePerm] at hr
  split at hr
  · simp only [Bool.and_eq_true] at hr
    by_cases heq : i = lo
    · subst i; exact hr.1
    · exact perm_of_range_storeinj hr.2 (by omega) hhi
  · rename_i hn; omega
termination_by (hi - lo).toNat
decreasing_by omega

/-- `load_inject` with the maximal-permission premise made explicit. -/
theorem load_inject {f : MemInj} {m₁ m₂ : Mem}
    (hinj : Mem.Inject f m₁ m₂) {chunk : MemoryChunk} {b₁ b₂ : Block}
    {delta ofs : Int} {v₁ : Val} (hm : f b₁ = some (b₂, delta))
    (hmax : Mem.rangePerm m₁ b₁ ofs (ofs + chunk.size) .Max .Readable = true)
    (hl : Mem.load chunk m₁ b₁ ofs = some v₁) :
    ∃ v₂, Mem.load chunk m₂ b₂ (ofs + delta) = some v₂ ∧
      Val.Inject f v₁ v₂ :=
  load_inject_of_max hinj hm hmax hl

/-- `loadv_inject` with the erased maximal-permission invariant explicit. -/
theorem loadv_inject {f : MemInj} {m₁ m₂ : Mem}
    (hinj : Mem.Inject f m₁ m₂) {chunk : MemoryChunk} {a₁ a₂ v₁ : Val}
    (ha : Val.Inject f a₁ a₂)
    (hmax : ∀ b ofs, a₁ = .Vptr b ofs →
      Mem.rangePerm m₁ b (Ptrofs.unsigned ofs)
        (Ptrofs.unsigned ofs + chunk.size) .Max .Readable = true)
    (hl : Mem.loadv chunk m₁ a₁ = some v₁) :
    ∃ v₂, Mem.loadv chunk m₂ a₂ = some v₂ ∧ Val.Inject f v₁ v₂ :=
  loadv_inject_of_max hinj ha hmax hl

/-- Paired byte stores preserve injection.  `hcurMax` and `hstoreMax` expose
the two permission-coherence facts carried by CompCert's `mem` record but
erased from the executable Lean memory structure. -/
theorem storebytes_mapped_inject {f : MemInj}
    {m₁ n₁ m₂ n₂ : Mem} {b₁ b₂ : Block} {ofs delta : Int}
    {bytes₁ bytes₂ : List Memval}
    (hpos₁ : 1 ≤ b₁) (hpos₂ : 1 ≤ b₂)
    (hinj : Mem.Inject f m₁ m₂)
    (hs₁ : Mem.storebytes m₁ b₁ ofs bytes₁ = some n₁)
    (hs₂ : Mem.storebytes m₂ b₂ (ofs + delta) bytes₂ = some n₂)
    (hmapped : f b₁ = some (b₂, delta))
    (hbytes : Memval.InjectList f bytes₁ bytes₂)
    (hcurMax : ∀ b i, Mem.perm m₁ b i .Cur .Readable = true →
      Mem.perm m₁ b i .Max .Nonempty = true)
    (hstoreMax : Mem.rangePerm m₁ b₁ ofs
      (ofs + (bytes₁.length : Int)) .Max .Nonempty = true) :
    Mem.Inject f n₁ n₂ := by
  have hlen := Memval.injectList_length hbytes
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
    · intro b b' d i k p hm hp
      rw [perm_storebytes hs₁] at hp
      rw [perm_storebytes hs₂]
      exact hinj.core.perm b b' d i k p hm hp
    · intro b b' d chunk i p hm hr
      rw [rangePerm_storebytes_eq hs₁] at hr
      exact hinj.core.align b b' d chunk i p hm hr
    · intro b i b' d hm hp
      rw [perm_storebytes hs₁] at hp
      by_cases hsame : b = b₁
      · subst b
        rw [hmapped] at hm
        cases hm
        rw [memContents_storebytes_same_storeinj hpos₁ hs₁]
        rw [memContents_storebytes_same_storeinj hpos₂ hs₂]
        by_cases hin : ofs ≤ i ∧ i < ofs + (bytes₁.length : Int)
        · exact setN_inject_inside hbytes ofs i delta _ _ hin.1 hin.2
        · have hout₁ : i < ofs ∨ ofs + (bytes₁.length : Int) ≤ i := by omega
          have hout₂ : i + delta < ofs + delta ∨
              ofs + delta + (bytes₂.length : Int) ≤ i + delta := by
            rw [← hlen]
            omega
          rw [get_setN_outside bytes₁ ofs i _ hout₁]
          rw [get_setN_outside bytes₂ (ofs + delta) (i + delta) _ hout₂]
          exact hinj.core.memval b₁ i b₂ delta hmapped hp
      · rw [memContents_storebytes_other_storeinj hs₁ hsame]
        by_cases htgt : b' = b₂
        · subst b'
          have hout : i + d < ofs + delta ∨
              ofs + delta + (bytes₂.length : Int) ≤ i + d := by
            apply Classical.byContradiction
            intro hn
            have hin : ofs + delta ≤ i + d ∧
                i + d < ofs + delta + (bytes₂.length : Int) := by omega
            let j := i + d - delta
            have hjlo : ofs ≤ j := by dsimp [j]; omega
            have hjhi : j < ofs + (bytes₁.length : Int) := by
              dsimp [j]
              rw [hlen]
              omega
            have hjp := perm_of_range_storeinj hstoreMax hjlo hjhi
            have hqp := hcurMax b i hp
            have hov := hinj.noOverlap b b₂ d b₁ b₂ delta i j hsame hm hmapped hqp hjp
            rcases hov with hblocks | hoff
            · exact hblocks rfl
            · apply hoff
              dsimp [j]
              omega
          rw [memContents_storebytes_same_storeinj hpos₂ hs₂]
          rw [get_setN_outside bytes₂ (ofs + delta) (i + d) _ hout]
          exact hinj.core.memval b i b₂ d hm hp
        · rw [memContents_storebytes_other_storeinj hs₂ htgt]
          exact hinj.core.memval b i b' d hm hp
  · intro b hv
    apply hinj.freeblocks b
    unfold Mem.validBlock at hv ⊢
    rwa [nextblock_storebytes hs₁] at hv
  · intro b b' d hm
    have hv := hinj.mappedblocks b b' d hm
    unfold Mem.validBlock at hv ⊢
    rwa [nextblock_storebytes hs₂]
  · intro ba ba' da bb bb' db ia ib hne hma hmb hpa hpb
    apply hinj.noOverlap ba ba' da bb bb' db ia ib hne hma hmb
    · rwa [perm_storebytes hs₁] at hpa
    · rwa [perm_storebytes hs₁] at hpb
  · intro b b' d i hm hp
    apply hinj.representable b b' d i hm
    rcases hp with hp | hp
    · left; rwa [perm_storebytes hs₁] at hp
    · right; rwa [perm_storebytes hs₁] at hp
  · intro b i b' d k p hm hp
    rw [perm_storebytes hs₂] at hp
    rcases hinj.permInv b i b' d k p hm hp with hold | hold
    · left; rwa [perm_storebytes hs₁]
    · right; rwa [perm_storebytes hs₁]

end Mem
end CompCert
