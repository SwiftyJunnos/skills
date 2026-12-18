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
from 2026-09-28 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.MemoryProof

/-! Reading an unchanged region backwards, from the after-memory. -/

namespace CompCert.Mem

private theorem getNUnchangedOn {P : LocPred} {m m' : Mem}
    (hu : UnchangedOn P m m') {b : Block} (hb : Mem.validBlock m b = true) :
    ∀ (n : Nat) (ofs : Int),
      (∀ i, ofs ≤ i → i < ofs + (n : Int) → P b i) →
      Mem.rangePerm m b ofs (ofs + (n : Int)) .Cur .Readable = true →
      Mem.getN n ofs (PMap.get b m'.memContents) =
        Mem.getN n ofs (PMap.get b m.memContents) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
      intro ofs hP hr
      rw [Mem.rangePerm] at hr
      split at hr
      · simp only [Bool.and_eq_true] at hr
        simp only [Mem.getN]
        congr 1
        · exact hu.contents b ofs (hP ofs (by omega) (by omega)) hb hr.1
        · apply ih (ofs + 1)
          · intro i hlo hhi
            apply hP i <;> omega
          · have heq : ofs + 1 + (n : Int) = ofs + ((n + 1 : Nat) : Int) := by
              omega
            rw [heq]
            exact hr.2
      · omega

theorem loadbytesUnchangedOnInv {P : LocPred} {m m' : Mem}
    (hu : UnchangedOn P m m') {b : Block} {ofs n : Int}
    {bytes : List Memval} (hb : Mem.validBlock m b = true)
    (hP : ∀ i, ofs ≤ i → i < ofs + n → P b i)
    (hl : Mem.loadbytes m' b ofs n = some bytes) :
    Mem.loadbytes m b ofs n = some bytes := by
  unfold Mem.loadbytes at hl
  split at hl
  · rename_i hr'
    have hrEq := rangePerm_unchangedOn hu hb ofs (ofs + n) .Cur .Readable hP
    have hr : Mem.rangePerm m b ofs (ofs + n) .Cur .Readable = true := by
      rw [hrEq]
      exact hr'
    unfold Mem.loadbytes
    rw [if_pos hr]
    cases hl
    congr 1
    symm
    by_cases hn : 0 ≤ n
    · apply getNUnchangedOn hu hb
      · intro i hlo hhi
        have hnat : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg hn
        apply hP i hlo
        simpa [hnat] using hhi
      · have hnat : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg hn
        simpa [hnat] using hr
    · have hz : n.toNat = 0 := by omega
      simp [hz, Mem.getN]
  · contradiction

end CompCert.Mem
