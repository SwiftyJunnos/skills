/-
SPDX-License-Identifier: LGPL-2.1-or-later
Copyright (c) 2026 Meta Platforms, Inc. and affiliates (translation and modifications).
This file is part of the verifier of this package. It translates into Lean 4 statements and proofs of
`common/Memory.v` of CompCert 3.17, over the Lean 4 port of CompCert 3.17 in compcert-port/ of this package.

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

MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file was written for the verifier of
the development repository of this package by translating statements and proofs of the files above from
Coq into Lean 4 and modifying them (adapted to Lean 4 and to the Lean port of CompCert of this package,
with definitions and proofs added or changed for the verifier); changes made
from 2026-11-05 to 2026-12-10 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.Memory
import CompCert.Lib.MapsProof

/-!
# `Mem.loadbytes`: length, split, loads, writes to other blocks

Facts about `Mem.loadbytes` used by the Csem-direct WP (`WP/Bytes`, `WP/StructCopy`, `WP/Bytes2`,
...), the libc frame lemmas (`Libc/Realloc`) and the miniz/cJSON memory layers.

Track `csd-intmerge`, part B1 (2026-11-05). Licence: these are the statements of CompCert 3.17's
`common/Memory.v` (LGPL part of CompCert): `getN_length`, `getN_concat`, `loadbytes_length`,
`load_loadbytes`, `loadbytes_load`, `loadbytes_split`, and the other-block cases of
`loadbytes_store_other` / `loadbytes_storebytes_other`, proved here over the port's executable memory
model (`Common/Memory.lean`: `Mem.loadbytes`, `Mem.load`, `Mem.getN`, `Mem.store`, `Mem.storebytes`,
the recursive `Mem.rangePerm`) and `PTree.get_set_ne` (`Lib/MapsProof.lean`). They replace the uses
of the port module `Common/MemoryMemcpyProof`. The import keeps the environment that module
gave its importers (`Common/MemoryInjectProof`).

The names differ from the port's (`loadbytesLength`, ...) so that both can be in one environment
(check modules import both stacks); they are used as `Mem.<name>` inside `SafeCompCert.CsemDirect`.
-/

namespace SafeCompCert.CsemDirect.Mem

open CompCert

/-! ## Permissions over a range, pointwise -/

/-- `Mem.rangePerm` holds exactly when the permission holds at every offset of the range (the
definition of `range_perm` in `Memory.v`). -/
theorem rangePerm_true_iff {m : Mem} {b : Block} {lo hi : Int} {k : PermKind} {p : Permission} :
    Mem.rangePerm m b lo hi k p = true ↔ ∀ i, lo ≤ i ∧ i < hi → Mem.perm m b i k p = true := by
  suffices key : ∀ (n : Nat) (a : Int), (hi - a).toNat = n →
      (Mem.rangePerm m b a hi k p = true ↔ ∀ i, a ≤ i ∧ i < hi → Mem.perm m b i k p = true) from
    key _ lo rfl
  intro n
  induction n with
  | zero =>
      intro a hn
      rw [Mem.rangePerm, dif_neg (by omega)]
      exact ⟨fun _ i hi => absurd hn (by omega), fun _ => rfl⟩
  | succ n ih =>
      intro a hn
      rw [Mem.rangePerm, dif_pos (by omega), Bool.and_eq_true, ih (a + 1) (by omega)]
      constructor
      · intro h i hi
        if ha : i = a then
          rw [ha]; exact h.1
        else
          exact h.2 i ⟨by omega, hi.2⟩
      · intro h
        exact ⟨h a ⟨Int.le_refl a, by omega⟩, fun i hi => h i ⟨by omega, hi.2⟩⟩

/-- A permission over a range holds over every range inside it. -/
theorem rangePerm_of_le {m : Mem} {b : Block} {k : PermKind} {p : Permission} {lo lo' hi hi' : Int}
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    Mem.rangePerm m b lo hi k p = true → Mem.rangePerm m b lo' hi' k p = true := fun h =>
  rangePerm_true_iff.2 fun i hx =>
    rangePerm_true_iff.1 h i ⟨Int.le_trans hlo hx.1, Int.lt_of_lt_of_le hx.2 hhi⟩

/-! ## `getN` -/

/-- `Memory.v`'s `getN_length`. -/
theorem getN_len (c : ZMap Memval) : ∀ (n : Nat) (p : Int), (Mem.getN n p c).length = n
  | 0, _ => rfl
  | n + 1, p => by
      show (ZMap.get p c :: Mem.getN n (p + 1) c).length = n + 1
      rw [List.length_cons, getN_len c n (p + 1)]

/-- `Memory.v`'s `getN_concat`: reading `n₁ + n₂` cells is reading `n₁`, then `n₂` after them. -/
theorem getN_split (c : ZMap Memval) : ∀ (n₁ n₂ : Nat) (p : Int),
    Mem.getN (n₁ + n₂) p c = Mem.getN n₁ p c ++ Mem.getN n₂ (p + (n₁ : Int)) c
  | 0, n₂, p => by
      rw [Nat.zero_add, Int.ofNat_zero, Int.add_zero]
      rfl
  | n₁ + 1, n₂, p => by
      have hp : p + 1 + (n₁ : Int) = p + ((n₁ + 1 : Nat) : Int) := by omega
      have hn : n₁ + 1 + n₂ = (n₁ + n₂) + 1 := by omega
      rw [hn]
      show ZMap.get p c :: Mem.getN (n₁ + n₂) (p + 1) c =
        (ZMap.get p c :: Mem.getN n₁ (p + 1) c) ++ Mem.getN n₂ (p + ((n₁ + 1 : Nat) : Int)) c
      rw [getN_split c n₁ n₂ (p + 1), hp, List.cons_append]

/-! ## `loadbytes` and `load` -/

/-- `Memory.v`'s `loadbytes_length`. -/
theorem loadbytes_len {m : Mem} {b : Block} {ofs n : Int} {bytes : List Memval}
    (h : Mem.loadbytes m b ofs n = some bytes) : bytes.length = n.toNat := by
  unfold Mem.loadbytes at h
  split at h
  · cases h
    exact getN_len _ _ _
  · cases h

/-- `Memory.v`'s `load_loadbytes`: a successful load reads its bytes with `loadbytes`. -/
theorem loadbytes_of_load {chunk : MemoryChunk} {m : Mem} {b : Block} {ofs : Int} {v : Val}
    (h : Mem.load chunk m b ofs = some v) :
    ∃ bytes, Mem.loadbytes m b ofs chunk.size = some bytes ∧ v = decodeVal chunk bytes := by
  unfold Mem.load at h
  split at h
  · rename_i hva
    cases h
    simp only [Mem.validAccess, Bool.and_eq_true] at hva
    refine ⟨Mem.getN chunk.size.toNat ofs (PMap.get b m.memContents), ?_, rfl⟩
    unfold Mem.loadbytes
    rw [if_pos hva.1]
  · cases h

/-- `Memory.v`'s `loadbytes_load`: readable bytes at an aligned offset give the load. -/
theorem load_of_loadbytes_aligned {chunk : MemoryChunk} {m : Mem} {b : Block} {ofs : Int}
    {bytes : List Memval} (h : Mem.loadbytes m b ofs chunk.size = some bytes)
    (hal : zdivides chunk.align ofs = true) :
    Mem.load chunk m b ofs = some (decodeVal chunk bytes) := by
  unfold Mem.loadbytes at h
  split at h
  · rename_i hr
    cases h
    unfold Mem.load
    have hva : Mem.validAccess m chunk b ofs .Readable = true := by
      simp only [Mem.validAccess, hr, hal, Bool.and_self]
    rw [if_pos hva]
    rfl
  · cases h

/-- `Memory.v`'s `loadbytes_split`. -/
theorem loadbytes_split_at {m : Mem} {b : Block} {ofs n₁ n₂ : Int} {bytes : List Memval}
    (h : Mem.loadbytes m b ofs (n₁ + n₂) = some bytes) (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) :
    ∃ bytes₁ bytes₂, Mem.loadbytes m b ofs n₁ = some bytes₁ ∧
      Mem.loadbytes m b (ofs + n₁) n₂ = some bytes₂ ∧ bytes = bytes₁ ++ bytes₂ := by
  unfold Mem.loadbytes at h
  split at h
  · rename_i hr
    cases h
    rw [rangePerm_true_iff] at hr
    have r₁ : Mem.rangePerm m b ofs (ofs + n₁) .Cur .Readable = true :=
      rangePerm_true_iff.2 fun i hi => hr i ⟨hi.1, by omega⟩
    have r₂ : Mem.rangePerm m b (ofs + n₁) (ofs + n₁ + n₂) .Cur .Readable = true :=
      rangePerm_true_iff.2 fun i hi => hr i ⟨by omega, by omega⟩
    unfold Mem.loadbytes
    rw [if_pos r₁, if_pos r₂]
    refine ⟨_, _, rfl, rfl, ?_⟩
    have hn : (n₁ + n₂).toNat = n₁.toNat + n₂.toNat := by omega
    have ho : ofs + ((n₁.toNat : Nat) : Int) = ofs + n₁ := by omega
    rw [hn, getN_split, ho]
  · cases h

/-! ## Writes to another block -/

/-- Reading a block of a memory whose permissions are those of `m` and whose contents of that
block are those of `m` gives what `m` gives. -/
theorem loadbytes_congr_block {m m' : Mem} {b : Block} (ha : m'.memAccess = m.memAccess)
    (hc : PMap.get b m'.memContents = PMap.get b m.memContents) (ofs n : Int) :
    Mem.loadbytes m' b ofs n = Mem.loadbytes m b ofs n := by
  have hr : Mem.rangePerm m' b ofs (ofs + n) .Cur .Readable =
      Mem.rangePerm m b ofs (ofs + n) .Cur .Readable := by
    apply Bool.eq_iff_iff.2
    rw [rangePerm_true_iff, rangePerm_true_iff]
    simp only [Mem.perm, ha]
  unfold Mem.loadbytes
  rw [hr, hc]

/-- Updating the entry `q` of a `PMap` leaves the entry `b ≠ q` alone. -/
theorem pmap_get_set_other {A : Type} {b q : Positive} (hne : b ≠ q) (x : A) (pm : PMap A) :
    PMap.get b (PMap.set q x pm) = PMap.get b pm := by
  show (PTree.get b (PTree.set q x pm.tree)).getD pm.default = (PTree.get b pm.tree).getD pm.default
  rw [PTree.get_set_ne hne]

/-- A successful `Mem.store` into block `b'` keeps the permissions, and the contents of every
other block. -/
theorem store_keeps_other {chunk : MemoryChunk} {m m' : Mem} {b' : Block} {o : Int} {v : Val}
    (hs : Mem.store chunk m b' o v = some m') :
    m'.memAccess = m.memAccess ∧
      ∀ b, b ≠ b' → PMap.get b m'.memContents = PMap.get b m.memContents := by
  unfold Mem.store at hs
  split at hs
  · cases hs
    exact ⟨rfl, fun b hb => pmap_get_set_other hb _ _⟩
  · cases hs

/-- The same for `Mem.storebytes`. -/
theorem storebytes_keeps_other {m m' : Mem} {b' : Block} {o : Int} {l : List Memval}
    (hs : Mem.storebytes m b' o l = some m') :
    m'.memAccess = m.memAccess ∧
      ∀ b, b ≠ b' → PMap.get b m'.memContents = PMap.get b m.memContents := by
  unfold Mem.storebytes at hs
  split at hs
  · cases hs
    exact ⟨rfl, fun b hb => pmap_get_set_other hb _ _⟩
  · cases hs

/-- `Memory.v`'s `loadbytes_store_other`, case of another block. -/
theorem loadbytes_store_ne {chunk : MemoryChunk} {m m' : Mem} {b b' : Block} {o : Int} {v : Val}
    (hs : Mem.store chunk m b' o v = some m') (hb : b ≠ b') (lo n : Int) :
    Mem.loadbytes m' b lo n = Mem.loadbytes m b lo n :=
  loadbytes_congr_block (store_keeps_other hs).1 ((store_keeps_other hs).2 b hb) lo n

/-- `Memory.v`'s `loadbytes_storebytes_other`, case of another block. -/
theorem loadbytes_storebytes_ne {m m' : Mem} {b b' : Block} {o : Int} {l : List Memval}
    (hs : Mem.storebytes m b' o l = some m') (hb : b ≠ b') (lo n : Int) :
    Mem.loadbytes m' b lo n = Mem.loadbytes m b lo n :=
  loadbytes_congr_block (storebytes_keeps_other hs).1 ((storebytes_keeps_other hs).2 b hb) lo n

end SafeCompCert.CsemDirect.Mem
