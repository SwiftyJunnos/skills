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
import CompCert.Common.MemoryInjectStoreProof

/-! The proof invariants erased from CompCert's executable memory record. -/

namespace CompCert
namespace Mem

def OptionPermOrder (maxPerm curPerm : Option Permission) : Prop :=
  match maxPerm, curPerm with
  | some pmax, some pcur => Permission.order pmax pcur = true
  | _, none => True
  | none, some _ => False

/-- Well-formed executable memories satisfy the three proof fields of
CompCert's `mkmem`.  `nextblockPos` records the positivity implicit in Coq's
`positive` block type and explicit in its Lean `Nat` representation. -/
structure Wf (m : Mem) : Prop where
  /-- `PMap` admits the non-CompCert key `0`; actual memories retain the
  permissionless default installed by `Mem.empty`. -/
  accessDefault : m.memAccess.default = fun _ _ => none
  accessMax : ∀ b ofs,
    OptionPermOrder (PMap.get b m.memAccess ofs .Max)
      (PMap.get b m.memAccess ofs .Cur)
  nextblockNoAccess : ∀ b ofs k,
    Mem.validBlock m b = false → PMap.get b m.memAccess ofs k = none
  contentsDefault : ∀ b, (PMap.get b m.memContents).default = .Undef
  nextblockPos : 1 ≤ m.nextblock

private theorem pmap_get_init_wf {A : Type} (p : Positive) (v : A) :
    PMap.get p (PMap.init v) = v := by
  simp [PMap.get, PMap.init, PTree.get, PTree.empty]

theorem wf_empty : Wf Mem.empty := by
  refine {
    accessDefault := rfl
    accessMax := ?_
    nextblockNoAccess := ?_
    contentsDefault := ?_
    nextblockPos := Nat.le_refl 1 }
  · intro b ofs
    simp [Mem.empty, pmap_get_init_wf, OptionPermOrder]
  · intro b ofs k _
    simp [Mem.empty, pmap_get_init_wf]
  · intro b
    change (PMap.get b (PMap.init (ZMap.init Memval.Undef))).default = Memval.Undef
    rw [pmap_get_init_wf]
    rfl

theorem Wf.cur_perm_implies_max {m : Mem} (hwf : Wf m) {b : Block} {ofs : Int}
    {p : Permission} (hp : Mem.perm m b ofs .Cur p = true) :
    Mem.perm m b ofs .Max p = true := by
  unfold Mem.perm permOrder' at hp ⊢
  cases hcur : PMap.get b m.memAccess ofs .Cur with
  | none => simp [hcur] at hp
  | some pcur =>
      cases hmax : PMap.get b m.memAccess ofs .Max with
      | none =>
          have h := hwf.accessMax b ofs
          simp [OptionPermOrder, hcur, hmax] at h
      | some pmax =>
          have horder := hwf.accessMax b ofs
          simp only [OptionPermOrder, hcur, hmax] at horder
          simp only [hcur] at hp
          simp only [hmax]
          unfold Permission.order Permission.rank at hp horder ⊢
          cases pmax <;> cases pcur <;> cases p <;> simp_all

/-- A successful access cannot mention the artificial `Nat` key zero. -/
theorem Wf.block_pos_of_perm {m : Mem} (hwf : Wf m) {b : Block} {ofs : Int}
    {k : PermKind} {p : Permission} (hp : Mem.perm m b ofs k p = true) :
    1 ≤ b := by
  cases b with
  | zero =>
      unfold Mem.perm PMap.get at hp
      rw [PTree.get_zero] at hp
      simp [hwf.accessDefault, permOrder'] at hp
  | succ b => exact Nat.succ_le_succ (Nat.zero_le b)

theorem Wf.cur_range_implies_max {m : Mem} (hwf : Wf m) {b : Block}
    {lo hi : Int} {p : Permission}
    (hr : Mem.rangePerm m b lo hi .Cur p = true) :
    Mem.rangePerm m b lo hi .Max p = true := by
  rw [Mem.rangePerm] at hr ⊢
  split at hr
  · rename_i hlt
    split
    · simp only [Bool.and_eq_true] at hr ⊢
      exact ⟨hwf.cur_perm_implies_max hr.1, hwf.cur_range_implies_max hr.2⟩
    · rename_i hn; omega
  · rename_i hn
    split
    · rename_i hlt; omega
    · rfl
termination_by (hi - lo).toNat
decreasing_by omega

theorem Wf.readable_max_nonempty {m : Mem} (hwf : Wf m) {b : Block} {ofs : Int}
    (hp : Mem.perm m b ofs .Cur .Readable = true) :
    Mem.perm m b ofs .Max .Nonempty = true := by
  have hm := hwf.cur_perm_implies_max hp
  unfold Mem.perm permOrder' Permission.order Permission.rank at hm ⊢
  cases hacc : PMap.get b m.memAccess ofs .Max with
  | none => simp [hacc] at hm
  | some p => cases p <;> simp [hacc] at hm ⊢

theorem Wf.writable_range_max_nonempty {m : Mem} (hwf : Wf m)
    {b : Block} {lo hi : Int}
    (hr : Mem.rangePerm m b lo hi .Cur .Writable = true) :
    Mem.rangePerm m b lo hi .Max .Nonempty = true := by
  rw [Mem.rangePerm] at hr ⊢
  split at hr
  · rename_i hlt
    split
    · simp only [Bool.and_eq_true] at hr ⊢
      refine ⟨?_, Wf.writable_range_max_nonempty hwf hr.2⟩
      have hm := hwf.cur_perm_implies_max hr.1
      unfold Mem.perm permOrder' Permission.order Permission.rank at hm ⊢
      cases hacc : PMap.get b m.memAccess lo .Max with
      | none => simp [hacc] at hm
      | some p => cases p <;> simp [hacc] at hm ⊢
    · rename_i hn; omega
  · rename_i hn
    split
    · rename_i hlt; omega
    · rfl
termination_by (hi - lo).toNat
decreasing_by omega

private theorem pmap_get_set_same_wf {A : Type} {p : Positive} (hpos : 1 ≤ p)
    (v : A) (m : PMap A) : PMap.get p (PMap.set p v m) = v := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_same hpos]
  simp

private theorem pmap_get_set_ne_wf {A : Type} {p q : Positive} (hne : p ≠ q)
    (v : A) (m : PMap A) : PMap.get p (PMap.set q v m) = PMap.get p m := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_ne hne]

private theorem setN_default_wf (values : List Memval) (ofs : Int) (c : ZMap Memval) :
    (Mem.setN values ofs c).default = c.default := by
  induction values generalizing ofs c with
  | nil => rfl
  | cons value values ih =>
      exact ih (ofs + 1) (ZMap.set ofs value c)

theorem wf_alloc (m : Mem) (hwf : Wf m) (lo hi : Int) :
    Wf (Mem.alloc m lo hi).1 := by
  refine {
    accessDefault := hwf.accessDefault
    accessMax := ?_
    nextblockNoAccess := ?_
    contentsDefault := ?_
    nextblockPos := by
      simp only [nextblock_alloc]
      exact Nat.le_trans hwf.nextblockPos (Nat.le_succ _) }
  · intro b ofs
    by_cases heq : b = m.nextblock
    · subst b
      simp only [Mem.alloc]
      rw [pmap_get_set_same_wf hwf.nextblockPos]
      by_cases hlo : lo ≤ ofs
      · by_cases hhi : ofs < hi
        · simp [hlo, hhi, OptionPermOrder, Permission.order]
        · simp [hlo, hhi, OptionPermOrder]
      · simp [hlo, OptionPermOrder]
    · simp only [Mem.alloc]
      rw [pmap_get_set_ne_wf heq]
      exact hwf.accessMax b ofs
  · intro b ofs k hv
    have hne : b ≠ m.nextblock := by
      intro heq
      subst b
      have hvalid := valid_new_block_alloc m lo hi
      simp only [alloc_result] at hvalid
      rw [hv] at hvalid
      contradiction
    simp only [Mem.alloc]
    rw [pmap_get_set_ne_wf hne]
    apply hwf.nextblockNoAccess b ofs k
    cases hold : Mem.validBlock m b with
    | false => rfl
    | true =>
        have hvalid := validBlock_alloc_old m lo hi hold
        rw [hv] at hvalid
        contradiction
  · intro b
    by_cases heq : b = m.nextblock
    · subst b
      simp only [Mem.alloc]
      rw [pmap_get_set_same_wf hwf.nextblockPos]
      rfl
    · simp only [Mem.alloc]
      rw [pmap_get_set_ne_wf heq]
      exact hwf.contentsDefault b

theorem wf_store {m m' : Mem} (hwf : Wf m) {chunk : MemoryChunk}
    {b : Block} {ofs : Int} {v : Val} (hpos : 1 ≤ b)
    (hs : Mem.store chunk m b ofs v = some m') : Wf m' := by
  unfold Mem.store at hs
  split at hs
  · cases hs
    refine {
      accessDefault := hwf.accessDefault
      accessMax := hwf.accessMax
      nextblockNoAccess := hwf.nextblockNoAccess
      contentsDefault := ?_
      nextblockPos := hwf.nextblockPos }
    intro b'
    by_cases heq : b' = b
    · subst b'
      rw [pmap_get_set_same_wf hpos, setN_default_wf]
      exact hwf.contentsDefault b
    · rw [pmap_get_set_ne_wf heq]
      exact hwf.contentsDefault b'
  · contradiction

theorem wf_storev {m m' : Mem} (hwf : Wf m) {chunk : MemoryChunk}
    {addr v : Val}
    (hpos : ∀ b ofs, addr = .Vptr b ofs → 1 ≤ b)
    (hs : Mem.storev chunk m addr v = some m') : Wf m' := by
  cases addr with
  | Vptr b ofs =>
      exact wf_store hwf (hpos b ofs rfl) hs
  | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ =>
      simp [Mem.storev] at hs

/-- A successful store through a concrete pointer cannot target the
artificial block `0` admitted by Lean's `Nat` representation of blocks. -/
theorem storevBlockPositive {m m' : Mem} (hwf : Wf m) {chunk : MemoryChunk}
    {b : Block} {ofs : Ptrofs} {v : Val}
    (hs : Mem.storev chunk m (.Vptr b ofs) v = some m') : 0 < b := by
  simp only [Mem.storev] at hs
  unfold Mem.store at hs
  split at hs
  next hva =>
    simp only [Mem.validAccess, Bool.and_eq_true] at hva
    have hr : Mem.rangePerm m b (Ptrofs.unsigned ofs)
        (Ptrofs.unsigned ofs + chunk.size) .Cur .Writable = true :=
      hva.1
    have hsize : 0 < chunk.size := by cases chunk <;> decide
    have hb := hwf.block_pos_of_perm (rangePerm_first (by omega) hr)
    exact hb
  next => contradiction

/-- A nonempty successful byte store cannot target block `0` in a
well-formed memory. -/
theorem storebytesBlockPositive {m m' : Mem} (hwf : Wf m) {b : Block}
    {ofs : Int} {bytes : List Memval} (hne : bytes ≠ [])
    (hs : Mem.storebytes m b ofs bytes = some m') : 0 < b := by
  unfold Mem.storebytes at hs
  split at hs
  next hr =>
    have hlen : 0 < bytes.length := List.length_pos_iff.2 hne
    have hlenI : 0 < (bytes.length : Int) := by exact_mod_cast hlen
    have hp := rangePerm_first (by omega) hr
    exact hwf.block_pos_of_perm hp
  next => contradiction

theorem wf_storebytes {m m' : Mem} (hwf : Wf m) {b : Block}
    {ofs : Int} {bytes : List Memval} (hpos : 1 ≤ b)
    (hs : Mem.storebytes m b ofs bytes = some m') : Wf m' := by
  unfold Mem.storebytes at hs
  split at hs
  · cases hs
    refine {
      accessDefault := hwf.accessDefault
      accessMax := hwf.accessMax
      nextblockNoAccess := hwf.nextblockNoAccess
      contentsDefault := ?_
      nextblockPos := hwf.nextblockPos }
    intro b'
    by_cases heq : b' = b
    · subst b'
      rw [pmap_get_set_same_wf hpos, setN_default_wf]
      exact hwf.contentsDefault b
    · rw [pmap_get_set_ne_wf heq]
      exact hwf.contentsDefault b'
  · contradiction

theorem wf_free {m m' : Mem} (hwf : Wf m) {b : Block}
    {lo hi : Int} (hpos : 1 ≤ b)
    (hf : Mem.free m b lo hi = some m') : Wf m' := by
  rw [free_result hf]
  refine {
    accessDefault := hwf.accessDefault
    accessMax := ?_
    nextblockNoAccess := ?_
    contentsDefault := hwf.contentsDefault
    nextblockPos := hwf.nextblockPos }
  · intro b' ofs
    unfold Mem.uncheckedFree
    by_cases heq : b' = b
    · subst b'
      simp only
      rw [pmap_get_set_same_wf hpos]
      by_cases hlo : lo ≤ ofs
      · by_cases hhi : ofs < hi
        · simp [hlo, hhi, OptionPermOrder]
        · simp [hlo, hhi]
          exact hwf.accessMax b ofs
      · simp [hlo]
        exact hwf.accessMax b ofs
    · simp only
      rw [pmap_get_set_ne_wf heq]
      exact hwf.accessMax b' ofs
  · intro b' ofs k hv
    unfold Mem.uncheckedFree
    by_cases heq : b' = b
    · subst b'
      simp only
      rw [pmap_get_set_same_wf hpos]
      by_cases hlo : lo ≤ ofs
      · by_cases hhi : ofs < hi
        · simp [hlo, hhi]
        · simp [hlo, hhi]
          exact hwf.nextblockNoAccess b ofs k hv
      · simp [hlo]
        exact hwf.nextblockNoAccess b ofs k hv
    · simp only
      rw [pmap_get_set_ne_wf heq]
      exact hwf.nextblockNoAccess b' ofs k hv

end Mem
end CompCert
