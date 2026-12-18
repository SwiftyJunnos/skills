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
from 2026-08-31 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.Values

/-!
# Port of `common/Memdata.v`

Byte-level encoding and decoding of values.  This is the layer that makes
CompCert's memory model *concrete*: a value is stored as a list of `memval`s,
either real bytes or `Fragment`s (byte-sized pieces of an opaque pointer, which
cannot be forged by byte arithmetic).
-/

namespace CompCert

/-- CompCert's `quantity`. -/
inductive Quantity where
  | Q32 | Q64
  deriving Repr, DecidableEq, Inhabited

namespace Quantity

def sizeNat : Quantity → Nat
  | Q32 => 4 | Q64 => 8

/-- CompCert's `quantity_chunk`. -/
def ofChunk : MemoryChunk → Quantity
  | .Mint64 | .Mfloat64 | .Many64 => Q64
  | _ => Q32

end Quantity

/-- CompCert's `memval`. -/
inductive Memval where
  | Undef
  | Byte (b : CompCert.Byte)
  | Fragment (v : Val) (q : Quantity) (n : Nat)
  deriving Inhabited

/-- `size_chunk_nat`. -/
def sizeChunkNat (c : MemoryChunk) : Nat := c.size.toNat

/-! ## Integers <-> bytes -/

/-- CompCert's `bytes_of_int`: little-endian, `n` bytes. -/
def bytesOfInt : Nat → Int → List CompCert.Byte
  | 0, _ => []
  | m + 1, x => Wrd.repr 8 x :: bytesOfInt m (zdiv x 256)

/-- CompCert's `int_of_bytes`: little-endian. -/
def intOfBytes : List CompCert.Byte → Int
  | [] => 0
  | b :: l => Wrd.unsigned b + intOfBytes l * 256

@[inline] def revIfBe (l : List CompCert.Byte) : List CompCert.Byte :=
  if Archi.bigEndian then l.reverse else l

@[inline] def encodeInt (sz : Nat) (x : Int) : List CompCert.Byte := revIfBe (bytesOfInt sz x)
@[inline] def decodeInt (b : List CompCert.Byte) : Int := intOfBytes (revIfBe b)

/-! ## Values <-> memvals -/

@[inline] def injBytes (bl : List CompCert.Byte) : List Memval := bl.map .Byte

def projBytes : List Memval → Option (List CompCert.Byte)
  | [] => some []
  | .Byte b :: vl => (projBytes vl).map (b :: ·)
  | _ => none

def injValueRec : Nat → Val → Quantity → List Memval
  | 0, _, _ => []
  | m + 1, v, q => .Fragment v q m :: injValueRec m v q

@[inline] def injValue (q : Quantity) (v : Val) : List Memval := injValueRec q.sizeNat v q

def checkValue : Nat → Val → Quantity → List Memval → Bool
  | 0, _, _, [] => true
  | m + 1, v, q, .Fragment v' q' m' :: vl => Val.eq v v' && q == q' && m == m' && checkValue m v q vl
  | _, _, _, _ => false

def projValue (q : Quantity) (vl : List Memval) : Val :=
  match vl with
  | .Fragment v _ _ :: _ => if checkValue q.sizeNat v q vl then v else .Vundef
  | _ => .Vundef

/-- CompCert's `encode_val`. -/
def encodeVal (chunk : MemoryChunk) (v : Val) : List Memval :=
  match v, chunk with
  | .Vint n, .Mbool | .Vint n, .Mint8signed | .Vint n, .Mint8unsigned =>
      injBytes (encodeInt 1 (Wrd.unsigned n))
  | .Vint n, .Mint16signed | .Vint n, .Mint16unsigned =>
      injBytes (encodeInt 2 (Wrd.unsigned n))
  | .Vint n, .Mint32 => injBytes (encodeInt 4 (Wrd.unsigned n))
  | .Vptr _ _, .Mint32 => if Archi.ptr64 then List.replicate 4 .Undef else injValue .Q32 v
  | .Vlong n, .Mint64 => injBytes (encodeInt 8 (Wrd.unsigned n))
  | .Vptr _ _, .Mint64 => if Archi.ptr64 then injValue .Q64 v else List.replicate 8 .Undef
  | .Vsingle n, .Mfloat32 => injBytes (encodeInt 4 (Wrd.unsigned (CFloat32.toBits n)))
  | .Vfloat n, .Mfloat64 => injBytes (encodeInt 8 (Wrd.unsigned (CFloat.toBits n)))
  | _, .Many32 => injValue .Q32 v
  | _, .Many64 => injValue .Q64 v
  | _, _ => List.replicate (sizeChunkNat chunk) .Undef

/-- CompCert's `decode_val`. -/
def decodeVal (chunk : MemoryChunk) (vl : List Memval) : Val :=
  match projBytes vl with
  | some bl =>
      match chunk with
      | .Mbool => Val.normBool (.Vint (Wrd.zeroExt 8 (Wrd.repr 32 (decodeInt bl))))
      | .Mint8signed => .Vint (Wrd.signExt 8 (Wrd.repr 32 (decodeInt bl)))
      | .Mint8unsigned => .Vint (Wrd.zeroExt 8 (Wrd.repr 32 (decodeInt bl)))
      | .Mint16signed => .Vint (Wrd.signExt 16 (Wrd.repr 32 (decodeInt bl)))
      | .Mint16unsigned => .Vint (Wrd.zeroExt 16 (Wrd.repr 32 (decodeInt bl)))
      | .Mint32 => .Vint (Wrd.repr 32 (decodeInt bl))
      | .Mint64 => .Vlong (Wrd.repr 64 (decodeInt bl))
      | .Mfloat32 => .Vsingle (CFloat32.ofBits (Wrd.repr 32 (decodeInt bl)))
      | .Mfloat64 => .Vfloat (CFloat.ofBits (Wrd.repr 64 (decodeInt bl)))
      | .Many32 => .Vundef
      | .Many64 => .Vundef
  | none =>
      match chunk with
      | .Mint32 => if Archi.ptr64 then .Vundef else Val.loadResult chunk (projValue .Q32 vl)
      | .Many32 => Val.loadResult chunk (projValue .Q32 vl)
      | .Mint64 => if Archi.ptr64 then Val.loadResult chunk (projValue .Q64 vl) else .Vundef
      | .Many64 => Val.loadResult chunk (projValue .Q64 vl)
      | _ => .Vundef

end CompCert
