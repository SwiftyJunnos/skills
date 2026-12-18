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
from 2026-10-27 to 2026-10-27 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.MemoryWf

/-!
# Empty byte stores and stores at block `0`

CompCert's `SimplLocalsproof.assign_loc_inject` treats a zero-size block copy
separately (`destruct (zeq (sizeof tge ty) 0)`): both sides load and store the
empty byte list, and `Mem.storebytes_empty_inject` keeps the injection.  The
port's `Mem.storebytes_empty_inject` and `Mem.wf_storebytes` ask for positive
blocks, because the port's `Block` is `Nat` while Coq's is `positive`.  An
empty store, and any store at the non-block `0` (`PTree.set 0` is a no-op),
changes no contents, so the versions below need no positivity.
-/

namespace CompCert
namespace Mem

theorem _root_.CompCert.PTree.set_zero {A : Type} (v : A) (t : PTree A) : PTree.set 0 v t = t := by
  unfold PTree.set
  simp

/-- A store at the non-block `0` changes nothing. -/
theorem storebytes_zero {m m' : Mem} {ofs : Int} {bytes : List Memval}
    (hs : storebytes m 0 ofs bytes = some m') : m' = m := by
  unfold storebytes at hs
  split at hs
  · injection hs with hs
    subst m'
    simp only [PMap.set, PTree.set_zero]
  · contradiction

theorem wf_storebytes_any {m m' : Mem} (hwf : Mem.Wf m) {b : Block} {ofs : Int}
    {bytes : List Memval} (hs : storebytes m b ofs bytes = some m') : Mem.Wf m' := by
  by_cases hb : b = 0
  · subst b
    rw [storebytes_zero hs]
    exact hwf
  · exact wf_storebytes hwf (Nat.pos_of_ne_zero hb) hs

theorem memContents_storebytes_nil {m m' : Mem} {stored : Block} {ofs : Int}
    (hs : storebytes m stored ofs [] = some m') (b : Block) :
    PMap.get b m'.memContents = PMap.get b m.memContents := by
  by_cases h0 : stored = 0
  · subst stored
    rw [storebytes_zero hs]
  · unfold storebytes at hs
    split at hs
    · cases hs
      simp only [setN]
      by_cases heq : b = stored
      · subst b
        simp only [PMap.get, PMap.set]
        rw [PTree.get_set_same (Nat.pos_of_ne_zero h0)]
        simp
      · simp only [PMap.get, PMap.set]
        rw [PTree.get_set_ne heq]
    · contradiction

/-- Empty byte stores on both memories preserve any injection (no block
    positivity needed). -/
theorem storebytes_empty_inject_any {f : MemInj} {m₁ m₁' m₂ m₂' : Mem}
    {b₁ b₂ : Block} {ofs₁ ofs₂ : Int}
    (hinj : Mem.Inject f m₁ m₂)
    (hs₁ : storebytes m₁ b₁ ofs₁ [] = some m₁')
    (hs₂ : storebytes m₂ b₂ ofs₂ [] = some m₂') :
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
      rw [memContents_storebytes_nil hs₁]
      rw [memContents_storebytes_nil hs₂]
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
