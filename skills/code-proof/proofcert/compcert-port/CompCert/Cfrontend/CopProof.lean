/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`cfrontend/Cop.v`, `lib/Integers.v` of CompCert 3.17.

Original notice of CompCert 3.17 `cfrontend/Cop.v`, verbatim:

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

Original notice of CompCert 3.17 `lib/Integers.v`, verbatim:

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
from 2026-09-26 to 2026-11-11 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Cfrontend.Cop
import CompCert.Common.ValuesArithmeticRettypeProof

/-!
# Proofs about C operator semantics

Proof-only facts from `cfrontend/Cop.v` and `lib/Integers.v` that are needed by
the correctness proof for `SimplExpr`.  They live outside `Cop.lean` so that
the executable definitions remain lightweight.
-/

namespace CompCert

/-- A successful cast has a result independent of the memory used to validate
pointer-to-boolean casts.  Memory can affect success, but not the returned
value once the cast succeeds. -/
theorem semCast_deterministic {v : Val} {ty ty' : CType} {m₁ m₂ : Mem}
    {v₁ v₂ : Val}
    (h₁ : semCast v ty ty' m₁ = some v₁)
    (h₂ : semCast v ty ty' m₂ = some v₂) :
    v₁ = v₂ := by
  cases hc : classifyCast ty ty' <;> cases v <;>
    simp_all [semCast]
  all_goals
    obtain ⟨a, ha, rfl⟩ := h₁
    obtain ⟨b, hb, rfl⟩ := h₂
    rw [ha] at hb
    cases hb
    rfl

private theorem unsigned_repr_eq {w : Nat} {z : Int}
    (hw : 0 < w) (hz0 : 0 ≤ z) (hzlt : z < (2 : Int) ^ (w - 1)) :
    Wrd.unsigned (Wrd.repr w z) = z := by
  let x := Wrd.repr w z
  have hxint : x.toInt = z :=
    BitVec.toInt_ofInt_eq_self hw (by omega) hzlt
  have hxnonneg : 0 ≤ x.toInt := by rw [hxint]; exact hz0
  have hxbound : 2 * x.toNat < 2 ^ w := BitVec.toInt_pos_iff.mp hxnonneg
  have hxu : x.toInt = x.toNat := BitVec.toInt_eq_toNat_of_lt hxbound
  change (↑x.toNat : Int) = z
  omega

private theorem zeroExt_idem_8 (i : I32) :
    Wrd.zeroExt 8 (Wrd.zeroExt 8 i) = Wrd.zeroExt 8 i := by
  let z := (Wrd.unsigned i).fmod 256
  have hz0 : 0 ≤ z := Int.fmod_nonneg_of_pos _ (by decide)
  have hzmod : z < 256 := Int.fmod_lt_of_pos _ (by decide)
  have hz32 : z < (2 : Int) ^ (32 - 1) := by omega
  simp only [Wrd.zeroExt, show ¬(8 : Int) ≤ 0 by decide, ↓reduceIte,
    twoPowerNat]
  change Wrd.repr 32 ((Wrd.unsigned (Wrd.repr 32 z)).fmod 256) = Wrd.repr 32 z
  rw [unsigned_repr_eq (by decide) hz0 hz32, Int.fmod_eq_of_lt hz0 hzmod]

private theorem zeroExt_idem_16 (i : I32) :
    Wrd.zeroExt 16 (Wrd.zeroExt 16 i) = Wrd.zeroExt 16 i := by
  let z := (Wrd.unsigned i).fmod 65536
  have hz0 : 0 ≤ z := Int.fmod_nonneg_of_pos _ (by decide)
  have hzmod : z < 65536 := Int.fmod_lt_of_pos _ (by decide)
  have hz32 : z < (2 : Int) ^ (32 - 1) := by omega
  simp only [Wrd.zeroExt, show ¬(16 : Int) ≤ 0 by decide, ↓reduceIte,
    twoPowerNat]
  change Wrd.repr 32 ((Wrd.unsigned (Wrd.repr 32 z)).fmod 65536) = Wrd.repr 32 z
  rw [unsigned_repr_eq (by decide) hz0 hz32, Int.fmod_eq_of_lt hz0 hzmod]

private theorem signExt_eq_bmod_8 (i : I32) :
    Wrd.signExt 8 i = Wrd.repr 32 ((Wrd.unsigned i).bmod (2 ^ 8)) := by
  have hf : (Wrd.unsigned i).fmod 256 = Wrd.unsigned i % 256 :=
    Int.fmod_eq_emod_of_nonneg _ (by decide)
  simp only [Wrd.signExt, show ¬(8 : Int) ≤ 0 by decide, ↓reduceIte,
    twoPowerNat]
  change Wrd.repr 32
      (if (Wrd.unsigned i).fmod 256 ≥ zdiv 256 2 then
        (Wrd.unsigned i).fmod 256 - 256 else (Wrd.unsigned i).fmod 256) = _
  rw [hf]
  simp [zdiv, Int.bmod_def]
  split <;> split <;> congr 1 <;> omega

private theorem signExt_eq_native_8 (i : I32) :
    Wrd.signExt 8 i = (i.setWidth 8).signExtend 32 := by
  rw [signExt_eq_bmod_8]
  apply BitVec.eq_of_toInt_eq
  have hlo := Int.le_bmod (x := (Wrd.unsigned i)) (m := 2 ^ 8) (by decide)
  have hhi := Int.bmod_lt (x := (Wrd.unsigned i)) (m := 2 ^ 8) (by decide)
  change (BitVec.ofInt 32 ((Wrd.unsigned i).bmod (2 ^ 8))).toInt = _
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  simp [Wrd.unsigned]

private theorem signExt_idem_8 (i : I32) :
    Wrd.signExt 8 (Wrd.signExt 8 i) = Wrd.signExt 8 i := by
  exact Val.signExtIdem8 i

private theorem signExt_eq_bmod_16 (i : I32) :
    Wrd.signExt 16 i = Wrd.repr 32 ((Wrd.unsigned i).bmod (2 ^ 16)) := by
  have hf : (Wrd.unsigned i).fmod 65536 = Wrd.unsigned i % 65536 :=
    Int.fmod_eq_emod_of_nonneg _ (by decide)
  simp only [Wrd.signExt, show ¬(16 : Int) ≤ 0 by decide, ↓reduceIte,
    twoPowerNat]
  change Wrd.repr 32
      (if (Wrd.unsigned i).fmod 65536 ≥ zdiv 65536 2 then
        (Wrd.unsigned i).fmod 65536 - 65536 else (Wrd.unsigned i).fmod 65536) = _
  rw [hf]
  simp [zdiv, Int.bmod_def]
  split <;> split <;> congr 1 <;> omega

private theorem signExt_eq_native_16 (i : I32) :
    Wrd.signExt 16 i = (i.setWidth 16).signExtend 32 := by
  rw [signExt_eq_bmod_16]
  apply BitVec.eq_of_toInt_eq
  have hlo := Int.le_bmod (x := (Wrd.unsigned i)) (m := 2 ^ 16) (by decide)
  have hhi := Int.bmod_lt (x := (Wrd.unsigned i)) (m := 2 ^ 16) (by decide)
  change (BitVec.ofInt 32 ((Wrd.unsigned i).bmod (2 ^ 16))).toInt = _
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  simp [Wrd.unsigned]

private theorem signExt_idem_16 (i : I32) :
    Wrd.signExt 16 (Wrd.signExt 16 i) = Wrd.signExt 16 i := by
  exact Val.signExtIdem16 i

/-- Integer-to-integer casts are idempotent. -/
@[simp] theorem castIntInt_idempotent (sz : Intsize) (sg : Signedness) (i : I32) :
    castIntInt sz sg (castIntInt sz sg i) = castIntInt sz sg i := by
  cases sz <;> cases sg <;>
    simp only [castIntInt, signExt_idem_8, signExt_idem_16,
      zeroExt_idem_8, zeroExt_idem_16]
  all_goals split <;> simp_all

set_option maxHeartbeats 1000000 in
/-- Casting a value that was just successfully cast to `ty'` to `ty'` again
does not change it. -/
theorem cast_idempotent {v : Val} {ty ty' : CType} {m : Mem} {v' : Val}
    (h : semCast v ty ty' m = some v') :
    semCast v' ty' ty' m = some v' := by
  cases ty' <;> (try cases ‹Intsize›) <;> (try cases ‹Floatsize›)
  all_goals
    cases ty <;> (try cases ‹Floatsize›) <;>
      simp only [semCast, classifyCast, Archi.ptr64, ite_true, ite_false, reduceCtorEq,
        beq_iff_eq, Bool.not_true, Bool.false_eq_true] at h ⊢ <;>
      (try split at h) <;> (try split at h) <;>
      first
        | (obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp h)
        | (cases h)
  all_goals first | rfl | simp only [castIntInt_idempotent] | decide

end CompCert
