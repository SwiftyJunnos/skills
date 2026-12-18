/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Values.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Values.v`, verbatim:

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
from 2026-09-27 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.Values

/-!
# Strict result typing for long-valued arithmetic

These small facts isolate the `Val.hasRettype` obligations used by the
well-typedness proof for CompCert's known 64-bit builtins.  They deliberately
live outside `EventsBuiltinWellTypedProof` so that the builtin proof can stay a
case analysis over the table rather than duplicating value-level reasoning.
-/

namespace CompCert
namespace Val

private theorem unsignedReprEq {w : Nat} {z : Int}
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

/-- Zero extension to 8 bits is idempotent. -/
theorem zeroExtIdem8 (i : I32) :
    Wrd.zeroExt 8 (Wrd.zeroExt 8 i) = Wrd.zeroExt 8 i := by
  let z := (Wrd.unsigned i).fmod 256
  have hz0 : 0 ≤ z := Int.fmod_nonneg_of_pos _ (by decide)
  have hzmod : z < 256 := Int.fmod_lt_of_pos _ (by decide)
  have hz32 : z < (2 : Int) ^ (32 - 1) := by omega
  simp only [Wrd.zeroExt, show ¬(8 : Int) ≤ 0 by decide, ↓reduceIte,
    twoPowerNat]
  change Wrd.repr 32 ((Wrd.unsigned (Wrd.repr 32 z)).fmod 256) = Wrd.repr 32 z
  rw [unsignedReprEq (by decide) hz0 hz32, Int.fmod_eq_of_lt hz0 hzmod]

/-- Zero extension to 16 bits is idempotent. -/
theorem zeroExtIdem16 (i : I32) :
    Wrd.zeroExt 16 (Wrd.zeroExt 16 i) = Wrd.zeroExt 16 i := by
  let z := (Wrd.unsigned i).fmod 65536
  have hz0 : 0 ≤ z := Int.fmod_nonneg_of_pos _ (by decide)
  have hzmod : z < 65536 := Int.fmod_lt_of_pos _ (by decide)
  have hz32 : z < (2 : Int) ^ (32 - 1) := by omega
  simp only [Wrd.zeroExt, show ¬(16 : Int) ≤ 0 by decide, ↓reduceIte,
    twoPowerNat]
  change Wrd.repr 32 ((Wrd.unsigned (Wrd.repr 32 z)).fmod 65536) = Wrd.repr 32 z
  rw [unsignedReprEq (by decide) hz0 hz32, Int.fmod_eq_of_lt hz0 hzmod]

private theorem signExtEqBmod8 (i : I32) :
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

private theorem signExtEqNative8 (i : I32) :
    Wrd.signExt 8 i = (i.setWidth 8).signExtend 32 := by
  rw [signExtEqBmod8]
  apply BitVec.eq_of_toInt_eq
  have hlo := Int.le_bmod (x := Wrd.unsigned i) (m := 2 ^ 8) (by decide)
  have hhi := Int.bmod_lt (x := Wrd.unsigned i) (m := 2 ^ 8) (by decide)
  change (BitVec.ofInt 32 ((Wrd.unsigned i).bmod (2 ^ 8))).toInt = _
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  simp [Wrd.unsigned]

/-- Signed extension to 8 bits is idempotent. -/
theorem signExtIdem8 (i : I32) :
    Wrd.signExt 8 (Wrd.signExt 8 i) = Wrd.signExt 8 i := by
  rw [signExtEqNative8, signExtEqNative8]
  ext index hindex
  by_cases hi : index < 8
  · simp [BitVec.getElem_signExtend, BitVec.getLsbD_signExtend, hi] <;> omega
  · simp [BitVec.getElem_signExtend, BitVec.msb_setWidth, hi]

private theorem signExtEqBmod16 (i : I32) :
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

private theorem signExtEqNative16 (i : I32) :
    Wrd.signExt 16 i = (i.setWidth 16).signExtend 32 := by
  rw [signExtEqBmod16]
  apply BitVec.eq_of_toInt_eq
  have hlo := Int.le_bmod (x := Wrd.unsigned i) (m := 2 ^ 16) (by decide)
  have hhi := Int.bmod_lt (x := Wrd.unsigned i) (m := 2 ^ 16) (by decide)
  change (BitVec.ofInt 32 ((Wrd.unsigned i).bmod (2 ^ 16))).toInt = _
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  simp [Wrd.unsigned]

/-- Signed extension to 16 bits is idempotent. -/
theorem signExtIdem16 (i : I32) :
    Wrd.signExt 16 (Wrd.signExt 16 i) = Wrd.signExt 16 i := by
  rw [signExtEqNative16, signExtEqNative16]
  ext index hindex
  by_cases hi : index < 16
  · simp [BitVec.getElem_signExtend, BitVec.getLsbD_signExtend, hi] <;> omega
  · simp [BitVec.getElem_signExtend, BitVec.msb_setWidth, hi]

private theorem optionalLongHasRettype (o : Option I64) (f : I64 → I64) :
    hasRettype (match o with | some n => .Vlong (f n) | none => .Vundef)
      .Xlong = true := by
  cases o <;> rfl

theorem sublHasRettypeLong (v w : Val) :
    hasRettype (subl v w) .Xlong = true := by
  cases v <;> cases w <;>
    simp only [subl, Archi.ptr64, if_true, Bool.not_true]
  all_goals try rfl
  rename_i b₁ ofs₁ b₂ ofs₂
  change hasRettype
    (if b₁ == b₂ then .Vlong (Ptrofs.toInt64 (Ptrofs.sub ofs₁ ofs₂)) else .Vundef)
    .Xlong = true
  by_cases h : b₁ = b₂ <;> simp [h, hasRettype, hasXTypeCommon]

theorem divlsHasRettypeLong {v w result : Val}
    (h : divls v w = some result) : hasRettype result .Xlong = true := by
  cases v <;> cases w <;>
    simp [divls] at h
  rcases h with ⟨_, rfl⟩
  rfl

theorem divluHasRettypeLong {v w result : Val}
    (h : divlu v w = some result) : hasRettype result .Xlong = true := by
  cases v <;> cases w <;>
    simp [divlu] at h
  rcases h with ⟨_, rfl⟩
  rfl

theorem modlsHasRettypeLong {v w result : Val}
    (h : modls v w = some result) : hasRettype result .Xlong = true := by
  cases v <;> cases w <;>
    simp [modls] at h
  rcases h with ⟨_, rfl⟩
  rfl

theorem modluHasRettypeLong {v w result : Val}
    (h : modlu v w = some result) : hasRettype result .Xlong = true := by
  cases v <;> cases w <;>
    simp [modlu] at h
  rcases h with ⟨_, rfl⟩
  rfl

theorem shllHasRettypeLong (v w : Val) :
    hasRettype (shll v w) .Xlong = true := by
  cases v with
  | Vlong n₁ =>
      cases w with
      | Vint n₂ =>
          change hasRettype
            (match shiftAmount64 n₂ with
             | some k => .Vlong (Wrd.shl n₁ k)
             | none => .Vundef) .Xlong = true
          exact optionalLongHasRettype (shiftAmount64 n₂) (Wrd.shl n₁)
      | _ => rfl
  | _ => rfl

theorem shrlHasRettypeLong (v w : Val) :
    hasRettype (shrl v w) .Xlong = true := by
  cases v with
  | Vlong n₁ =>
      cases w with
      | Vint n₂ =>
          change hasRettype
            (match shiftAmount64 n₂ with
             | some k => .Vlong (Wrd.shr n₁ k)
             | none => .Vundef) .Xlong = true
          exact optionalLongHasRettype (shiftAmount64 n₂) (Wrd.shr n₁)
      | _ => rfl
  | _ => rfl

theorem shrluHasRettypeLong (v w : Val) :
    hasRettype (shrlu v w) .Xlong = true := by
  cases v with
  | Vlong n₁ =>
      cases w with
      | Vint n₂ =>
          change hasRettype
            (match shiftAmount64 n₂ with
             | some k => .Vlong (Wrd.shru n₁ k)
             | none => .Vundef) .Xlong = true
          exact optionalLongHasRettype (shiftAmount64 n₂) (Wrd.shru n₁)
      | _ => rfl
  | _ => rfl

end Val
end CompCert
