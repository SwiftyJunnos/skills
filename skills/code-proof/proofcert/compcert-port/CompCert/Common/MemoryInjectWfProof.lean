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
import CompCert.Common.MemoryWf

/-! Memory-injection preservation specialized to well-formed memories. -/

namespace CompCert
namespace Mem

theorem storebytes_mapped_inject_wf {f : MemInj}
    {m₁ n₁ m₂ n₂ : Mem} {b₁ b₂ : Block} {ofs delta : Int}
    {bytes₁ bytes₂ : List Memval}
    (hwf₁ : Mem.Wf m₁) (hpos₁ : 1 ≤ b₁) (hpos₂ : 1 ≤ b₂)
    (hinj : Mem.Inject f m₁ m₂)
    (hs₁ : Mem.storebytes m₁ b₁ ofs bytes₁ = some n₁)
    (hs₂ : Mem.storebytes m₂ b₂ (ofs + delta) bytes₂ = some n₂)
    (hmapped : f b₁ = some (b₂, delta))
    (hbytes : Memval.InjectList f bytes₁ bytes₂) :
    Mem.Inject f n₁ n₂ := by
  apply storebytes_mapped_inject hpos₁ hpos₂ hinj hs₁ hs₂ hmapped hbytes
  · intro b i hp
    exact hwf₁.readable_max_nonempty hp
  · exact hwf₁.writable_range_max_nonempty (storebytes_rangePerm hs₁)

theorem store_mapped_inject_wf {f : MemInj} {chunk : MemoryChunk}
    {m₁ n₁ m₂ n₂ : Mem} {b₁ b₂ : Block} {ofs delta : Int}
    {v₁ v₂ : Val} (hwf₁ : Mem.Wf m₁)
    (hpos₁ : 1 ≤ b₁) (hpos₂ : 1 ≤ b₂)
    (hinj : Mem.Inject f m₁ m₂)
    (hs₁ : Mem.store chunk m₁ b₁ ofs v₁ = some n₁)
    (hs₂ : Mem.store chunk m₂ b₂ (ofs + delta) v₂ = some n₂)
    (hmapped : f b₁ = some (b₂, delta))
    (hv : Val.Inject f v₁ v₂) : Mem.Inject f n₁ n₂ := by
  apply storebytes_mapped_inject_wf hwf₁ hpos₁ hpos₂ hinj
    (store_to_storebytes hs₁) (store_to_storebytes hs₂) hmapped
  exact Memval.encodeVal_inject chunk hv

private theorem writable_readable_wf {m : Mem} {b : Block} {ofs : Int}
    (hp : Mem.perm m b ofs .Cur .Writable = true) :
    Mem.perm m b ofs .Cur .Readable = true := by
  unfold Mem.perm permOrder' Permission.order Permission.rank at hp ⊢
  cases hacc : PMap.get b m.memAccess ofs .Cur with
  | none => simp [hacc] at hp
  | some p => cases p <;> simp [hacc] at hp ⊢

theorem storev_mapped_inject_wf {f : MemInj} {chunk : MemoryChunk}
    {m₁ n₁ m₂ n₂ : Mem} {a₁ a₂ v₁ v₂ : Val}
    (hwf₁ : Mem.Wf m₁)
    (hpos₁ : ∀ b ofs, a₁ = .Vptr b ofs → 1 ≤ b)
    (hpos₂ : ∀ b ofs, a₂ = .Vptr b ofs → 1 ≤ b)
    (hinj : Mem.Inject f m₁ m₂)
    (hs₁ : Mem.storev chunk m₁ a₁ v₁ = some n₁)
    (hs₂ : Mem.storev chunk m₂ a₂ v₂ = some n₂)
    (ha : Val.Inject f a₁ a₂) (hv : Val.Inject f v₁ v₂) :
    Mem.Inject f n₁ n₂ := by
  cases ha with
  | int i => simp [Mem.storev] at hs₁
  | long i => simp [Mem.storev] at hs₁
  | float x => simp [Mem.storev] at hs₁
  | single x => simp [Mem.storev] at hs₁
  | undef v => simp [Mem.storev] at hs₁
  | ptr b₁ ptrOfs₁ b₂ ptrOfs₂ delta hmapped hoff =>
      simp only [Mem.storev] at hs₁ hs₂
      have hva : Mem.validAccess m₁ chunk b₁ (Ptrofs.unsigned ptrOfs₁)
          .Writable = true := by
        unfold Mem.store at hs₁
        split at hs₁
        · assumption
        · contradiction
      have hsize : 0 < chunk.size := by cases chunk <;> decide
      have hvaParts : Mem.rangePerm m₁ b₁ (Ptrofs.unsigned ptrOfs₁)
          (Ptrofs.unsigned ptrOfs₁ + chunk.size) .Cur .Writable = true ∧
          zdivides chunk.align (Ptrofs.unsigned ptrOfs₁) = true := by
        simpa only [Mem.validAccess, Bool.and_eq_true] using hva
      have hfirst := rangePerm_first
        (show Ptrofs.unsigned ptrOfs₁ < Ptrofs.unsigned ptrOfs₁ + chunk.size by omega)
        (show Mem.rangePerm m₁ b₁ (Ptrofs.unsigned ptrOfs₁)
          (Ptrofs.unsigned ptrOfs₁ + chunk.size) .Cur .Writable = true by
            exact hvaParts.1)
      have hmax := hwf₁.readable_max_nonempty (writable_readable_wf hfirst)
      have haddr := address_inject hinj ptrOfs₁ hmapped (Or.inl hmax)
      rw [hoff, haddr] at hs₂
      exact store_mapped_inject_wf hwf₁
        (hpos₁ b₁ ptrOfs₁ rfl)
        (hpos₂ b₂ ptrOfs₂ rfl) hinj hs₁ hs₂ hmapped hv

end Mem
end CompCert
