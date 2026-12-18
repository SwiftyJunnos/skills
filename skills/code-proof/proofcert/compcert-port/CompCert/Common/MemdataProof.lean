/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Memdata.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Memdata.v`, verbatim:

(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*          Sandrine Blazy, ENSIIE and INRIA Paris-Rocquencourt        *)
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
import CompCert.Common.ValuesProof
import CompCert.Common.Memdata

/-! Proof-oriented properties of the byte encoding in `Memdata.lean`. -/

namespace CompCert

private theorem unsigned_repr8 (x : Int) :
    Wrd.unsigned (Wrd.repr 8 x) = x % 256 := by
  simp only [Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt]
  have hp : (((2 ^ 8 : Nat) : Int)) = 256 := by decide
  rw [hp]
  have hm : 0 ≤ x % (256 : Int) := Int.emod_nonneg _ (by omega)
  rw [Int.toNat_of_nonneg hm]

theorem intOfBytes_bytesOfInt : ∀ (n : Nat) (x : Int),
    0 ≤ x → x < (256 : Int) ^ n → intOfBytes (bytesOfInt n x) = x
  | 0, x, hx0, hxb => by
      simp only [bytesOfInt, intOfBytes]
      omega
  | n + 1, x, hx0, hxb => by
      simp only [bytesOfInt, intOfBytes, unsigned_repr8]
      have hdivEq : zdiv x 256 = x / 256 := by
        simp [zdiv, Int.fdiv_eq_ediv]
      have hq0 : 0 ≤ zdiv x 256 := by
        rw [hdivEq]
        exact Int.ediv_nonneg hx0 (by omega)
      have hqb : zdiv x 256 < (256 : Int) ^ n := by
        rw [hdivEq]
        apply Int.ediv_lt_of_lt_mul (by omega)
        simpa [Int.pow_succ, Int.mul_comm] using hxb
      rw [intOfBytes_bytesOfInt n (zdiv x 256) hq0 hqb]
      rw [zdiv, Int.fdiv_eq_ediv]
      simp only [if_pos (Or.inl (by omega : 0 ≤ (256 : Int))), Int.sub_zero]
      have hrecombine := Int.ediv_mul_add_emod x 256
      omega

theorem revIfBe_involutive (l : List Byte) : revIfBe (revIfBe l) = l := by
  unfold revIfBe
  cases Archi.bigEndian <;> simp

theorem decodeInt_encodeInt (n : Nat) (x : Int)
    (hx0 : 0 ≤ x) (hxb : x < (256 : Int) ^ n) :
    decodeInt (encodeInt n x) = x := by
  unfold decodeInt encodeInt
  rw [revIfBe_involutive]
  exact intOfBytes_bytesOfInt n x hx0 hxb

theorem decodeInt_encodeInt_1 (x : Int) :
    decodeInt (encodeInt 1 x) = x % 256 := by
  unfold decodeInt encodeInt
  rw [revIfBe_involutive]
  simp [bytesOfInt, intOfBytes, unsigned_repr8]

theorem decodeInt_encodeInt_2 (x : Int) (hx : 0 ≤ x) :
    decodeInt (encodeInt 2 x) = x % 65536 := by
  unfold decodeInt encodeInt
  rw [revIfBe_involutive]
  simp only [bytesOfInt, intOfBytes, unsigned_repr8, Int.add_zero, Int.mul_zero]
  have hdiv : zdiv x 256 = x / 256 := by simp [zdiv, Int.fdiv_eq_ediv]
  rw [hdiv]
  have hr0lo := Int.emod_nonneg x (by omega : (256 : Int) ≠ 0)
  have hr0hi := Int.emod_lt_of_pos x (by omega : (0 : Int) < 256)
  have hqlo := Int.ediv_nonneg hx (by omega : (0 : Int) ≤ 256)
  have hr1lo := Int.emod_nonneg (x / 256) (by omega : (256 : Int) ≠ 0)
  have hr1hi := Int.emod_lt_of_pos (x / 256) (by omega : (0 : Int) < 256)
  have hr16lo := Int.emod_nonneg x (by omega : (65536 : Int) ≠ 0)
  have hr16hi := Int.emod_lt_of_pos x (by omega : (0 : Int) < 65536)
  have heq0 := Int.ediv_mul_add_emod x 256
  have heq1 := Int.ediv_mul_add_emod (x / 256) 256
  have heq16 := Int.ediv_mul_add_emod x 65536
  omega

theorem decodeInt_encodeInt_4 (x : I32) :
    Wrd.repr 32 (decodeInt (encodeInt 4 (Wrd.unsigned x))) = x := by
  have hx0 : 0 ≤ Wrd.unsigned x := by simp [Wrd.unsigned]
  have hxb : Wrd.unsigned x < (256 : Int) ^ 4 := by
    have hb := BitVec.isLt x
    simp only [Wrd.unsigned]
    omega
  rw [decodeInt_encodeInt 4 (Wrd.unsigned x) hx0 hxb]
  simp [Wrd.repr, Wrd.unsigned]

theorem decodeInt_encodeInt_8 (x : I64) :
    Wrd.repr 64 (decodeInt (encodeInt 8 (Wrd.unsigned x))) = x := by
  have hx0 : 0 ≤ Wrd.unsigned x := by simp [Wrd.unsigned]
  have hxb : Wrd.unsigned x < (256 : Int) ^ 8 := by
    have hb := BitVec.isLt x
    simp only [Wrd.unsigned]
    omega
  rw [decodeInt_encodeInt 8 (Wrd.unsigned x) hx0 hxb]
  simp [Wrd.repr, Wrd.unsigned]

theorem repr_decodeInt_encodeInt_1 (x : I32) :
    Wrd.repr 32 (decodeInt (encodeInt 1 (Wrd.unsigned x))) = Wrd.zeroExt 8 x := by
  rw [decodeInt_encodeInt_1]
  simp [Wrd.zeroExt, Wrd.repr, Wrd.unsigned, zmod, twoPowerNat, Int.fmod_eq_emod]

theorem repr_decodeInt_encodeInt_2 (x : I32) :
    Wrd.repr 32 (decodeInt (encodeInt 2 (Wrd.unsigned x))) = Wrd.zeroExt 16 x := by
  rw [decodeInt_encodeInt_2]
  · simp [Wrd.zeroExt, Wrd.repr, Wrd.unsigned, zmod, twoPowerNat, Int.fmod_eq_emod]
  · simp [Wrd.unsigned]

private theorem unsigned_zeroExt_8 (x : I32) :
    Wrd.unsigned (Wrd.zeroExt 8 x) = Wrd.unsigned x % 256 := by
  have hu : 0 ≤ Wrd.unsigned x := by simp [Wrd.unsigned]
  have hr0 := Int.emod_nonneg (Wrd.unsigned x) (by omega : (256 : Int) ≠ 0)
  have hr8 := Int.emod_lt_of_pos (Wrd.unsigned x) (by omega : (0 : Int) < 256)
  have hr32 : Wrd.unsigned x % 256 % 4294967296 = Wrd.unsigned x % 256 :=
    Int.emod_eq_of_lt hr0 (by omega)
  simp [Wrd.zeroExt, Wrd.unsigned, Wrd.repr, zmod, twoPowerNat,
    Int.fmod_eq_emod]
  have hr32' : (x.toNat : Int) % 256 % 4294967296 = (x.toNat : Int) % 256 := by
    simpa only [Wrd.unsigned] using hr32
  have hr0' : 0 ≤ (x.toNat : Int) % 256 := by simpa only [Wrd.unsigned] using hr0
  rw [hr32']
  exact Int.max_eq_left hr0'

private theorem unsigned_zeroExt_16 (x : I32) :
    Wrd.unsigned (Wrd.zeroExt 16 x) = Wrd.unsigned x % 65536 := by
  have hu : 0 ≤ Wrd.unsigned x := by simp [Wrd.unsigned]
  have hr0 := Int.emod_nonneg (Wrd.unsigned x) (by omega : (65536 : Int) ≠ 0)
  have hr16 := Int.emod_lt_of_pos (Wrd.unsigned x) (by omega : (0 : Int) < 65536)
  have hr32 : Wrd.unsigned x % 65536 % 4294967296 = Wrd.unsigned x % 65536 :=
    Int.emod_eq_of_lt hr0 (by omega)
  simp [Wrd.zeroExt, Wrd.unsigned, Wrd.repr, zmod, twoPowerNat,
    Int.fmod_eq_emod]
  have hr32' : (x.toNat : Int) % 65536 % 4294967296 = (x.toNat : Int) % 65536 := by
    simpa only [Wrd.unsigned] using hr32
  have hr0' : 0 ≤ (x.toNat : Int) % 65536 := by simpa only [Wrd.unsigned] using hr0
  rw [hr32']
  exact Int.max_eq_left hr0'

private theorem zeroExt_idem_8 (x : I32) : Wrd.zeroExt 8 (Wrd.zeroExt 8 x) = Wrd.zeroExt 8 x := by
  apply BitVec.eq_of_toNat_eq
  have h := unsigned_zeroExt_8 (Wrd.zeroExt 8 x)
  rw [unsigned_zeroExt_8 x] at h
  simp [Int.emod_emod] at h
  have h₂ := unsigned_zeroExt_8 x
  apply Int.ofNat_inj.mp
  simpa only [Wrd.unsigned] using h.trans h₂.symm

private theorem zeroExt_idem_16 (x : I32) : Wrd.zeroExt 16 (Wrd.zeroExt 16 x) = Wrd.zeroExt 16 x := by
  apply BitVec.eq_of_toNat_eq
  have h := unsigned_zeroExt_16 (Wrd.zeroExt 16 x)
  rw [unsigned_zeroExt_16 x] at h
  simp [Int.emod_emod] at h
  have h₂ := unsigned_zeroExt_16 x
  apply Int.ofNat_inj.mp
  simpa only [Wrd.unsigned] using h.trans h₂.symm

theorem signExt_repr_decodeInt_encodeInt_1 (x : I32) :
    Wrd.signExt 8 (Wrd.repr 32 (decodeInt (encodeInt 1 (Wrd.unsigned x)))) =
      Wrd.signExt 8 x := by
  rw [repr_decodeInt_encodeInt_1]
  unfold Wrd.signExt
  simp only [if_neg (by omega : ¬ (8 : Int) ≤ 0)]
  rw [unsigned_zeroExt_8]
  simp [twoPowerNat, zmod, Int.fmod_eq_emod, Int.emod_emod]

theorem signExt_repr_decodeInt_encodeInt_2 (x : I32) :
    Wrd.signExt 16 (Wrd.repr 32 (decodeInt (encodeInt 2 (Wrd.unsigned x)))) =
      Wrd.signExt 16 x := by
  rw [repr_decodeInt_encodeInt_2]
  unfold Wrd.signExt
  simp only [if_neg (by omega : ¬ (16 : Int) ≤ 0)]
  rw [unsigned_zeroExt_16]
  simp [twoPowerNat, zmod, Int.fmod_eq_emod, Int.emod_emod]

private theorem signExt_zeroExt_8 (x : I32) :
    Wrd.signExt 8 (Wrd.zeroExt 8 x) = Wrd.signExt 8 x := by
  rw [← repr_decodeInt_encodeInt_1]
  exact signExt_repr_decodeInt_encodeInt_1 x

private theorem signExt_zeroExt_16 (x : I32) :
    Wrd.signExt 16 (Wrd.zeroExt 16 x) = Wrd.signExt 16 x := by
  rw [← repr_decodeInt_encodeInt_2]
  exact signExt_repr_decodeInt_encodeInt_2 x

@[simp] theorem cfloat_ofBits_toBits (f : CFloat) : CFloat.ofBits f.toBits = f := by
  cases f
  rfl

@[simp] theorem cfloat32_ofBits_toBits (f : CFloat32) : CFloat32.ofBits f.toBits = f := by
  cases f
  rfl

theorem projBytes_injBytes (bytes : List Byte) : projBytes (injBytes bytes) = some bytes := by
  induction bytes with
  | nil => rfl
  | cons b bytes ih =>
      simp only [injBytes, List.map_cons, projBytes]
      change Option.map (b :: ·) (projBytes (injBytes bytes)) = some (b :: bytes)
      rw [ih]
      rfl

theorem checkValue_injValueRec (n : Nat) (v : Val) (q : Quantity) :
    checkValue n v q (injValueRec n v q) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [checkValue, injValueRec, Val.eq_self, ih]

theorem projValue_injValue (q : Quantity) (v : Val) : projValue q (injValue q v) = v := by
  cases q <;> simp [projValue, injValue, Quantity.sizeNat, injValueRec,
    checkValue, Val.eq_self]

theorem projBytes_injValue (q : Quantity) (v : Val) : projBytes (injValue q v) = none := by
  cases q <;> rfl

@[simp] theorem decodeVal_replicate_undef (chunk : MemoryChunk) :
    decodeVal chunk (List.replicate (sizeChunkNat chunk) .Undef) = .Vundef := by
  cases chunk <;>
    simp [decodeVal, projBytes, projValue, sizeChunkNat, MemoryChunk.size,
      Val.loadResult, Archi.ptr64]

/-- CompCert's `decode_encode_val` specialized to equal chunks. -/
theorem decodeVal_encodeVal (chunk : MemoryChunk) (v : Val) :
    decodeVal chunk (encodeVal chunk v) = Val.loadResult chunk v := by
  cases v <;> cases chunk <;>
    simp [decodeVal, encodeVal, projBytes_injBytes, projBytes_injValue,
      projValue_injValue, repr_decodeInt_encodeInt_1, repr_decodeInt_encodeInt_2,
      signExt_repr_decodeInt_encodeInt_1, signExt_repr_decodeInt_encodeInt_2,
      decodeInt_encodeInt_4, decodeInt_encodeInt_8, Val.loadResult,
      Val.normBool, Val.isBool, Val.eq, CFloat.eqDec, CFloat32.eqDec,
      zeroExt_idem_8, zeroExt_idem_16, signExt_zeroExt_8, signExt_zeroExt_16,
      decodeVal_replicate_undef, Archi.ptr64]
  all_goals first | exact decodeVal_replicate_undef _ | rfl

end CompCert
