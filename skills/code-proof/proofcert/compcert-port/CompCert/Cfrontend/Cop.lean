/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`cfrontend/Cop.v` of CompCert 3.17.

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

MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file was translated from Coq into Lean 4
and modified (adapted to Lean 4, with definitions and proofs added or changed for the port) for
the CompCert port of the development repository of this package; changes made
from 2026-08-31 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Cfrontend.Ctypes

/-!
# Port of `cfrontend/Cop.v`

The semantics of C operators: casts, the "usual arithmetic conversions", and
the overloaded arithmetic / comparison / shift operators, each driven by a
`classify_*` function on the static types of the operands.

This is a direct transcription.  The only structural change is that the
`classify_*` result types keep their CompCert names, so a reader can put the two
files side by side.
-/

namespace CompCert

/-- CompCert's `unary_operation`. -/
inductive UnaryOperation where
  | Onotbool | Onotint | Oneg | Oabsfloat
  deriving Repr, DecidableEq, Inhabited

/-- CompCert's `binary_operation`. -/
inductive BinaryOperation where
  | Oadd | Osub | Omul | Odiv | Omod
  | Oand | Oor | Oxor | Oshl | Oshr
  | Oeq | One | Olt | Ogt | Ole | Oge
  deriving Repr, DecidableEq, Inhabited

/-- CompCert's `incr_or_decr`. -/
inductive IncrOrDecr where
  | Incr | Decr
  deriving Repr, DecidableEq, Inhabited

/-! ## Casts -/

/-- CompCert's `classify_cast_cases`. -/
inductive CastCase where
  | pointer
  | i2i (sz2 : Intsize) (si2 : Signedness)
  | f2f | s2s | f2s | s2f
  | i2f (si1 : Signedness) | i2s (si1 : Signedness)
  | f2i (sz2 : Intsize) (si2 : Signedness) | s2i (sz2 : Intsize) (si2 : Signedness)
  | l2l | i2l (si1 : Signedness) | l2i (sz2 : Intsize) (si2 : Signedness)
  | l2f (si1 : Signedness) | l2s (si1 : Signedness)
  | f2l (si2 : Signedness) | s2l (si2 : Signedness)
  | i2bool | l2bool | f2bool | s2bool
  | struct (id1 id2 : Ident) | union (id1 id2 : Ident)
  | void
  | default
  deriving Repr, Inhabited

open CType in
/-- CompCert's `classify_cast`. -/
def classifyCast (tfrom tto : CType) : CastCase :=
  match tto, tfrom with
  | Tvoid, _ => .void
  -- to int
  | Tint sz2 si2 _, Tint _ _ _ =>
      match sz2 with
      | .IBool => .i2bool
      | .I32 => if Archi.ptr64 then .i2i sz2 si2 else .pointer
      | _ => .i2i sz2 si2
  | Tint sz2 si2 _, Tlong _ _ => if sz2 == .IBool then .l2bool else .l2i sz2 si2
  | Tint sz2 si2 _, Tfloat .F64 _ => if sz2 == .IBool then .f2bool else .f2i sz2 si2
  | Tint sz2 si2 _, Tfloat .F32 _ => if sz2 == .IBool then .s2bool else .s2i sz2 si2
  | Tint sz2 si2 _, Tpointer _ _ | Tint sz2 si2 _, Tarray _ _ _
  | Tint sz2 si2 _, Tfunction _ _ _ =>
      if Archi.ptr64 then
        (if sz2 == .IBool then .l2bool else .l2i sz2 si2)
      else
        match sz2 with
        | .IBool => .i2bool
        | .I32 => .pointer
        | _ => .i2i sz2 si2
  -- to long
  | Tlong _ _, Tlong _ _ => if Archi.ptr64 then .pointer else .l2l
  | Tlong _ _, Tint _ si1 _ => .i2l si1
  | Tlong si2 _, Tfloat .F64 _ => .f2l si2
  | Tlong si2 _, Tfloat .F32 _ => .s2l si2
  | Tlong si2 _, Tpointer _ _ | Tlong si2 _, Tarray _ _ _ | Tlong si2 _, Tfunction _ _ _ =>
      if Archi.ptr64 then .pointer else .i2l si2
  -- to float
  | Tfloat .F64 _, Tint _ si1 _ => .i2f si1
  | Tfloat .F32 _, Tint _ si1 _ => .i2s si1
  | Tfloat .F64 _, Tlong si1 _ => .l2f si1
  | Tfloat .F32 _, Tlong si1 _ => .l2s si1
  | Tfloat .F64 _, Tfloat .F64 _ => .f2f
  | Tfloat .F32 _, Tfloat .F32 _ => .s2s
  | Tfloat .F64 _, Tfloat .F32 _ => .s2f
  | Tfloat .F32 _, Tfloat .F64 _ => .f2s
  -- to pointer
  | Tpointer _ _, Tint _ si _ => if Archi.ptr64 then .i2l si else .pointer
  | Tpointer _ _, Tlong _ _ => if Archi.ptr64 then .pointer else .l2i .I32 .Unsigned
  | Tpointer _ _, Tpointer _ _ | Tpointer _ _, Tarray _ _ _
  | Tpointer _ _, Tfunction _ _ _ => .pointer
  -- to struct / union
  | Tstruct id2 _, Tstruct id1 _ => .struct id1 id2
  | Tunion id2 _, Tunion id1 _ => .union id1 id2
  | _, _ => .default

def castIntInt (sz : Intsize) (sg : Signedness) (i : I32) : I32 :=
  match sz, sg with
  | .I8, .Signed => Wrd.signExt 8 i
  | .I8, .Unsigned => Wrd.zeroExt 8 i
  | .I16, .Signed => Wrd.signExt 16 i
  | .I16, .Unsigned => Wrd.zeroExt 16 i
  | .I32, _ => i
  | .IBool, _ => if i == 0 then 0 else 1

def castIntFloat (si : Signedness) (i : I32) : CFloat :=
  match si with | .Signed => CFloat.ofInt i | .Unsigned => CFloat.ofIntu i

def castFloatInt (si : Signedness) (f : CFloat) : Option I32 :=
  match si with | .Signed => CFloat.toInt f | .Unsigned => CFloat.toIntu f

def castIntSingle (si : Signedness) (i : I32) : CFloat32 :=
  match si with | .Signed => CFloat32.ofInt i | .Unsigned => CFloat32.ofIntu i

def castSingleInt (si : Signedness) (f : CFloat32) : Option I32 :=
  match si with | .Signed => CFloat32.toInt f | .Unsigned => CFloat32.toIntu f

def castIntLong (si : Signedness) (i : I32) : I64 :=
  match si with
  | .Signed => Wrd.repr 64 (Wrd.signed i)
  | .Unsigned => Wrd.repr 64 (Wrd.unsigned i)

def castLongFloat (si : Signedness) (i : I64) : CFloat :=
  match si with | .Signed => CFloat.ofLong i | .Unsigned => CFloat.ofLongu i

def castLongSingle (si : Signedness) (i : I64) : CFloat32 :=
  match si with | .Signed => CFloat32.ofLong i | .Unsigned => CFloat32.ofLongu i

def castFloatLong (si : Signedness) (f : CFloat) : Option I64 :=
  match si with | .Signed => CFloat.toLong f | .Unsigned => CFloat.toLongu f

def castSingleLong (si : Signedness) (f : CFloat32) : Option I64 :=
  match si with | .Signed => CFloat32.toLong f | .Unsigned => CFloat32.toLongu f

/-- CompCert's `sem_cast`. -/
def semCast (v : Val) (t1 t2 : CType) (m : Mem) : Option Val :=
  match classifyCast t1 t2 with
  | .pointer =>
      match v with
      | .Vptr _ _ => some v
      | .Vint _ => if Archi.ptr64 then none else some v
      | .Vlong _ => if Archi.ptr64 then some v else none
      | _ => none
  | .i2i sz2 si2 => match v with | .Vint i => some (.Vint (castIntInt sz2 si2 i)) | _ => none
  | .f2f => match v with | .Vfloat f => some (.Vfloat f) | _ => none
  | .s2s => match v with | .Vsingle f => some (.Vsingle f) | _ => none
  | .s2f => match v with | .Vsingle f => some (.Vfloat (CFloat.ofSingle f)) | _ => none
  | .f2s => match v with | .Vfloat f => some (.Vsingle (CFloat.toSingle f)) | _ => none
  | .i2f si1 => match v with | .Vint i => some (.Vfloat (castIntFloat si1 i)) | _ => none
  | .i2s si1 => match v with | .Vint i => some (.Vsingle (castIntSingle si1 i)) | _ => none
  | .f2i sz2 si2 =>
      match v with
      | .Vfloat f => (castFloatInt si2 f).map (fun i => .Vint (castIntInt sz2 si2 i))
      | _ => none
  | .s2i sz2 si2 =>
      match v with
      | .Vsingle f => (castSingleInt si2 f).map (fun i => .Vint (castIntInt sz2 si2 i))
      | _ => none
  | .i2bool =>
      match v with
      | .Vint n => some (.Vint (if n == 0 then 0 else 1))
      | .Vptr b ofs =>
          if Archi.ptr64 then none
          else if Mem.weakValidPointer m b (Ptrofs.unsigned ofs) then some Val.Vone else none
      | _ => none
  | .l2bool =>
      match v with
      | .Vlong n => some (.Vint (if n == 0 then 0 else 1))
      | .Vptr b ofs =>
          if !Archi.ptr64 then none
          else if Mem.weakValidPointer m b (Ptrofs.unsigned ofs) then some Val.Vone else none
      | _ => none
  | .f2bool =>
      match v with
      | .Vfloat f => some (.Vint (if CFloat.cmp .Ceq f CFloat.zero then 0 else 1))
      | _ => none
  | .s2bool =>
      match v with
      | .Vsingle f => some (.Vint (if CFloat32.cmp .Ceq f CFloat32.zero then 0 else 1))
      | _ => none
  | .l2l => match v with | .Vlong n => some (.Vlong n) | _ => none
  | .i2l si => match v with | .Vint n => some (.Vlong (castIntLong si n)) | _ => none
  | .l2i sz si =>
      match v with
      | .Vlong n => some (.Vint (castIntInt sz si (Wrd.repr 32 (Wrd.unsigned n))))
      | _ => none
  | .l2f si1 => match v with | .Vlong i => some (.Vfloat (castLongFloat si1 i)) | _ => none
  | .l2s si1 => match v with | .Vlong i => some (.Vsingle (castLongSingle si1 i)) | _ => none
  | .f2l si2 => match v with | .Vfloat f => (castFloatLong si2 f).map .Vlong | _ => none
  | .s2l si2 => match v with | .Vsingle f => (castSingleLong si2 f).map .Vlong | _ => none
  | .struct id1 id2 => match v with | .Vptr _ _ => if id1 == id2 then some v else none | _ => none
  | .union id1 id2 => match v with | .Vptr _ _ => if id1 == id2 then some v else none | _ => none
  | .void => some v
  | .default => none

/-! ## Truth value -/

/-- CompCert's `classify_bool_cases`. -/
inductive BoolCase where
  | i | l | f | s | default
  deriving Repr, Inhabited

def classifyBool (ty : CType) : BoolCase :=
  match typeconv ty with
  | .Tint _ _ _ => .i
  | .Tpointer _ _ => if Archi.ptr64 then .l else .i
  | .Tfloat .F64 _ => .f
  | .Tfloat .F32 _ => .s
  | .Tlong _ _ => .l
  | _ => .default

/-- CompCert's `bool_val`. -/
def boolVal (v : Val) (t : CType) (m : Mem) : Option Bool :=
  match classifyBool t with
  | .i =>
      match v with
      | .Vint n => some (!(n == 0))
      | .Vptr b ofs =>
          if Archi.ptr64 then none
          else if Mem.weakValidPointer m b (Ptrofs.unsigned ofs) then some true else none
      | _ => none
  | .l =>
      match v with
      | .Vlong n => some (!(n == 0))
      | .Vptr b ofs =>
          if !Archi.ptr64 then none
          else if Mem.weakValidPointer m b (Ptrofs.unsigned ofs) then some true else none
      | _ => none
  | .f => match v with | .Vfloat f => some (!(CFloat.cmp .Ceq f CFloat.zero)) | _ => none
  | .s => match v with | .Vsingle f => some (!(CFloat32.cmp .Ceq f CFloat32.zero)) | _ => none
  | .default => none

/-! ## Unary operators -/

def semNotbool (v : Val) (ty : CType) (m : Mem) : Option Val :=
  (boolVal v ty m).map (fun b => Val.ofBool (!b))

/-- CompCert's `classify_neg_cases`, shared by `neg`, `absfloat`. -/
inductive NegCase where
  | i (s : Signedness) | f | s | l (sg : Signedness) | default
  deriving Repr, Inhabited

def classifyNeg (ty : CType) : NegCase :=
  match ty with
  | .Tint .I32 .Unsigned _ => .i .Unsigned
  | .Tint _ _ _ => .i .Signed
  | .Tfloat .F64 _ => .f
  | .Tfloat .F32 _ => .s
  | .Tlong si _ => .l si
  | _ => .default

def semNeg (v : Val) (ty : CType) : Option Val :=
  match classifyNeg ty with
  | .i _ => match v with | .Vint n => some (.Vint (Wrd.neg n)) | _ => none
  | .f => match v with | .Vfloat f => some (.Vfloat (CFloat.neg f)) | _ => none
  | .s => match v with | .Vsingle f => some (.Vsingle (CFloat32.neg f)) | _ => none
  | .l _ => match v with | .Vlong n => some (.Vlong (Wrd.neg n)) | _ => none
  | .default => none

def semAbsfloat (v : Val) (ty : CType) : Option Val :=
  match classifyNeg ty with
  | .i sg => match v with
             | .Vint n => some (.Vfloat (CFloat.abs (castIntFloat sg n))) | _ => none
  | .f => match v with | .Vfloat f => some (.Vfloat (CFloat.abs f)) | _ => none
  | .s => match v with
          | .Vsingle f => some (.Vfloat (CFloat.abs (CFloat.ofSingle f))) | _ => none
  | .l sg => match v with
             | .Vlong n => some (.Vfloat (CFloat.abs (castLongFloat sg n))) | _ => none
  | .default => none

/-- CompCert's `classify_notint_cases`. -/
inductive NotintCase where
  | i (s : Signedness) | l (s : Signedness) | default
  deriving Repr, Inhabited

def classifyNotint (ty : CType) : NotintCase :=
  match ty with
  | .Tint .I32 .Unsigned _ => .i .Unsigned
  | .Tint _ _ _ => .i .Signed
  | .Tlong si _ => .l si
  | _ => .default

def semNotint (v : Val) (ty : CType) : Option Val :=
  match classifyNotint ty with
  | .i _ => match v with | .Vint n => some (.Vint (Wrd.not n)) | _ => none
  | .l _ => match v with | .Vlong n => some (.Vlong (Wrd.not n)) | _ => none
  | .default => none

/-! ## Usual binary conversions -/

/-- CompCert's `binarith_cases`. -/
inductive BinarithCase where
  | i (s : Signedness) | l (s : Signedness) | f | s | default
  deriving Repr, Inhabited

def classifyBinarith (ty1 ty2 : CType) : BinarithCase :=
  match ty1, ty2 with
  | .Tint .I32 .Unsigned _, .Tint _ _ _ => .i .Unsigned
  | .Tint _ _ _, .Tint .I32 .Unsigned _ => .i .Unsigned
  | .Tint _ _ _, .Tint _ _ _ => .i .Signed
  | .Tlong .Signed _, .Tlong .Signed _ => .l .Signed
  | .Tlong _ _, .Tlong _ _ => .l .Unsigned
  | .Tlong sg _, .Tint _ _ _ => .l sg
  | .Tint _ _ _, .Tlong sg _ => .l sg
  | .Tfloat .F32 _, .Tfloat .F32 _ => .s
  | .Tfloat _ _, .Tfloat _ _ => .f
  | .Tfloat .F64 _, .Tint _ _ _ | .Tfloat .F64 _, .Tlong _ _ => .f
  | .Tint _ _ _, .Tfloat .F64 _ | .Tlong _ _, .Tfloat .F64 _ => .f
  | .Tfloat .F32 _, .Tint _ _ _ | .Tfloat .F32 _, .Tlong _ _ => .s
  | .Tint _ _ _, .Tfloat .F32 _ | .Tlong _ _, .Tfloat .F32 _ => .s
  | _, _ => .default

def binarithType : BinarithCase → CType
  | .i sg => .Tint .I32 sg noattr
  | .l sg => .Tlong sg noattr
  | .f => .Tfloat .F64 noattr
  | .s => .Tfloat .F32 noattr
  | .default => .Tvoid

/-- CompCert's `sem_binarith`: cast both operands to the common type, then
    dispatch. -/
def semBinarith
    (semInt : Signedness → I32 → I32 → Option Val)
    (semLong : Signedness → I64 → I64 → Option Val)
    (semFloat : CFloat → CFloat → Option Val)
    (semSingle : CFloat32 → CFloat32 → Option Val)
    (v1 : Val) (t1 : CType) (v2 : Val) (t2 : CType) (m : Mem) : Option Val :=
  let c := classifyBinarith t1 t2
  let t := binarithType c
  match semCast v1 t1 t m, semCast v2 t2 t m with
  | some v1', some v2' =>
      match c with
      | .i sg => match v1', v2' with | .Vint n1, .Vint n2 => semInt sg n1 n2 | _, _ => none
      | .f => match v1', v2' with | .Vfloat n1, .Vfloat n2 => semFloat n1 n2 | _, _ => none
      | .s => match v1', v2' with | .Vsingle n1, .Vsingle n2 => semSingle n1 n2 | _, _ => none
      | .l sg => match v1', v2' with | .Vlong n1, .Vlong n2 => semLong sg n1 n2 | _, _ => none
      | .default => none
  | _, _ => none

/-! ## Addition and subtraction -/

/-- CompCert's `classify_add_cases`. -/
inductive AddCase where
  | pi (ty : CType) (si : Signedness)
  | pl (ty : CType)
  | ip (si : Signedness) (ty : CType)
  | lp (ty : CType)
  | default
  deriving Repr, Inhabited

def classifyAdd (ty1 ty2 : CType) : AddCase :=
  match typeconv ty1, typeconv ty2 with
  | .Tpointer ty _, .Tint _ si _ => .pi ty si
  | .Tpointer ty _, .Tlong _ _ => .pl ty
  | .Tint _ si _, .Tpointer ty _ => .ip si ty
  | .Tlong _ _, .Tpointer ty _ => .lp ty
  | _, _ => .default

def ptrofsOfInt (si : Signedness) (n : I32) : Ptrofs :=
  match si with | .Signed => Ptrofs.ofInts n | .Unsigned => Ptrofs.ofIntu n

def semAddPtrInt (cenv : CompositeEnv) (ty : CType) (si : Signedness) (v1 v2 : Val) :
    Option Val :=
  match v1, v2 with
  | .Vptr b1 ofs1, .Vint n2 =>
      let n2 := ptrofsOfInt si n2
      some (.Vptr b1 (Ptrofs.add ofs1 (Ptrofs.mul (Ptrofs.repr (sizeof cenv ty)) n2)))
  | .Vint n1, .Vint n2 =>
      if Archi.ptr64 then none
      else some (.Vint (Wrd.add n1 (Wrd.mul (Wrd.repr 32 (sizeof cenv ty)) n2)))
  | .Vlong n1, .Vint n2 =>
      let n2 := castIntLong si n2
      if Archi.ptr64 then
        some (.Vlong (Wrd.add n1 (Wrd.mul (Wrd.repr 64 (sizeof cenv ty)) n2)))
      else none
  | _, _ => none

def semAddPtrLong (cenv : CompositeEnv) (ty : CType) (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | .Vptr b1 ofs1, .Vlong n2 =>
      let n2 := Ptrofs.ofInt64 n2
      some (.Vptr b1 (Ptrofs.add ofs1 (Ptrofs.mul (Ptrofs.repr (sizeof cenv ty)) n2)))
  | .Vint n1, .Vlong n2 =>
      let n2 := Wrd.repr 32 (Wrd.unsigned n2)
      if Archi.ptr64 then none
      else some (.Vint (Wrd.add n1 (Wrd.mul (Wrd.repr 32 (sizeof cenv ty)) n2)))
  | .Vlong n1, .Vlong n2 =>
      if Archi.ptr64 then
        some (.Vlong (Wrd.add n1 (Wrd.mul (Wrd.repr 64 (sizeof cenv ty)) n2)))
      else none
  | _, _ => none

def semAdd (cenv : CompositeEnv) (v1 : Val) (t1 : CType) (v2 : Val) (t2 : CType) (m : Mem) :
    Option Val :=
  match classifyAdd t1 t2 with
  | .pi ty si => semAddPtrInt cenv ty si v1 v2
  | .pl ty => semAddPtrLong cenv ty v1 v2
  | .ip si ty => semAddPtrInt cenv ty si v2 v1
  | .lp ty => semAddPtrLong cenv ty v2 v1
  | .default =>
      semBinarith
        (fun _ n1 n2 => some (.Vint (Wrd.add n1 n2)))
        (fun _ n1 n2 => some (.Vlong (Wrd.add n1 n2)))
        (fun n1 n2 => some (.Vfloat (CFloat.add n1 n2)))
        (fun n1 n2 => some (.Vsingle (CFloat32.add n1 n2)))
        v1 t1 v2 t2 m

/-- CompCert's `classify_sub_cases`. -/
inductive SubCase where
  | pi (ty : CType) (si : Signedness)
  | pp (ty : CType)
  | pl (ty : CType)
  | default
  deriving Repr, Inhabited

def classifySub (ty1 ty2 : CType) : SubCase :=
  match typeconv ty1, typeconv ty2 with
  | .Tpointer ty _, .Tint _ si _ => .pi ty si
  | .Tpointer ty _, .Tpointer _ _ => .pp ty
  | .Tpointer ty _, .Tlong _ _ => .pl ty
  | _, _ => .default

def semSub (cenv : CompositeEnv) (v1 : Val) (t1 : CType) (v2 : Val) (t2 : CType) (m : Mem) :
    Option Val :=
  match classifySub t1 t2 with
  | .pi ty si =>
      match v1, v2 with
      | .Vptr b1 ofs1, .Vint n2 =>
          let n2 := ptrofsOfInt si n2
          some (.Vptr b1 (Ptrofs.sub ofs1 (Ptrofs.mul (Ptrofs.repr (sizeof cenv ty)) n2)))
      | .Vint n1, .Vint n2 =>
          if Archi.ptr64 then none
          else some (.Vint (Wrd.sub n1 (Wrd.mul (Wrd.repr 32 (sizeof cenv ty)) n2)))
      | .Vlong n1, .Vint n2 =>
          let n2 := castIntLong si n2
          if Archi.ptr64 then
            some (.Vlong (Wrd.sub n1 (Wrd.mul (Wrd.repr 64 (sizeof cenv ty)) n2)))
          else none
      | _, _ => none
  | .pl ty =>
      match v1, v2 with
      | .Vptr b1 ofs1, .Vlong n2 =>
          let n2 := Ptrofs.ofInt64 n2
          some (.Vptr b1 (Ptrofs.sub ofs1 (Ptrofs.mul (Ptrofs.repr (sizeof cenv ty)) n2)))
      | .Vint n1, .Vlong n2 =>
          let n2 := Wrd.repr 32 (Wrd.unsigned n2)
          if Archi.ptr64 then none
          else some (.Vint (Wrd.sub n1 (Wrd.mul (Wrd.repr 32 (sizeof cenv ty)) n2)))
      | .Vlong n1, .Vlong n2 =>
          if Archi.ptr64 then
            some (.Vlong (Wrd.sub n1 (Wrd.mul (Wrd.repr 64 (sizeof cenv ty)) n2)))
          else none
      | _, _ => none
  | .pp ty =>
      match v1, v2 with
      | .Vptr b1 ofs1, .Vptr b2 ofs2 =>
          if b1 == b2 then
            let sz := sizeof cenv ty
            if 0 < sz && sz ≤ Ptrofs.maxSigned then
              some (Val.Vptrofs (Wrd.divs (Ptrofs.sub ofs1 ofs2) (Ptrofs.repr sz)))
            else none
          else none
      | _, _ => none
  | .default =>
      semBinarith
        (fun _ n1 n2 => some (.Vint (Wrd.sub n1 n2)))
        (fun _ n1 n2 => some (.Vlong (Wrd.sub n1 n2)))
        (fun n1 n2 => some (.Vfloat (CFloat.sub n1 n2)))
        (fun n1 n2 => some (.Vsingle (CFloat32.sub n1 n2)))
        v1 t1 v2 t2 m

/-! ## Multiplication, division, modulus, bitwise -/

def semMul (v1 : Val) (t1 : CType) (v2 : Val) (t2 : CType) (m : Mem) : Option Val :=
  semBinarith
    (fun _ n1 n2 => some (.Vint (Wrd.mul n1 n2)))
    (fun _ n1 n2 => some (.Vlong (Wrd.mul n1 n2)))
    (fun n1 n2 => some (.Vfloat (CFloat.mul n1 n2)))
    (fun n1 n2 => some (.Vsingle (CFloat32.mul n1 n2)))
    v1 t1 v2 t2 m

def semDiv (v1 : Val) (t1 : CType) (v2 : Val) (t2 : CType) (m : Mem) : Option Val :=
  semBinarith
    (fun sg n1 n2 =>
      match sg with
      | .Signed =>
          if n2 == 0 || (n1 == Wrd.repr 32 (Wrd.minSigned 32) && n2 == Wrd.mone)
          then none else some (.Vint (Wrd.divs n1 n2))
      | .Unsigned => if n2 == 0 then none else some (.Vint (Wrd.divu n1 n2)))
    (fun sg n1 n2 =>
      match sg with
      | .Signed =>
          if n2 == 0 || (n1 == Wrd.repr 64 (Wrd.minSigned 64) && n2 == Wrd.mone)
          then none else some (.Vlong (Wrd.divs n1 n2))
      | .Unsigned => if n2 == 0 then none else some (.Vlong (Wrd.divu n1 n2)))
    (fun n1 n2 => some (.Vfloat (CFloat.div n1 n2)))
    (fun n1 n2 => some (.Vsingle (CFloat32.div n1 n2)))
    v1 t1 v2 t2 m

def semMod (v1 : Val) (t1 : CType) (v2 : Val) (t2 : CType) (m : Mem) : Option Val :=
  semBinarith
    (fun sg n1 n2 =>
      match sg with
      | .Signed =>
          if n2 == 0 || (n1 == Wrd.repr 32 (Wrd.minSigned 32) && n2 == Wrd.mone)
          then none else some (.Vint (Wrd.mods n1 n2))
      | .Unsigned => if n2 == 0 then none else some (.Vint (Wrd.modu n1 n2)))
    (fun sg n1 n2 =>
      match sg with
      | .Signed =>
          if n2 == 0 || (n1 == Wrd.repr 64 (Wrd.minSigned 64) && n2 == Wrd.mone)
          then none else some (.Vlong (Wrd.mods n1 n2))
      | .Unsigned => if n2 == 0 then none else some (.Vlong (Wrd.modu n1 n2)))
    (fun _ _ => none) (fun _ _ => none)
    v1 t1 v2 t2 m

def semAnd (v1 : Val) (t1 : CType) (v2 : Val) (t2 : CType) (m : Mem) : Option Val :=
  semBinarith (fun _ n1 n2 => some (.Vint (Wrd.and n1 n2)))
              (fun _ n1 n2 => some (.Vlong (Wrd.and n1 n2)))
              (fun _ _ => none) (fun _ _ => none) v1 t1 v2 t2 m

def semOr (v1 : Val) (t1 : CType) (v2 : Val) (t2 : CType) (m : Mem) : Option Val :=
  semBinarith (fun _ n1 n2 => some (.Vint (Wrd.or n1 n2)))
              (fun _ n1 n2 => some (.Vlong (Wrd.or n1 n2)))
              (fun _ _ => none) (fun _ _ => none) v1 t1 v2 t2 m

def semXor (v1 : Val) (t1 : CType) (v2 : Val) (t2 : CType) (m : Mem) : Option Val :=
  semBinarith (fun _ n1 n2 => some (.Vint (Wrd.xor n1 n2)))
              (fun _ n1 n2 => some (.Vlong (Wrd.xor n1 n2)))
              (fun _ _ => none) (fun _ _ => none) v1 t1 v2 t2 m

/-! ## Shifts

Shifts do *not* perform the usual binary conversions: each argument is converted
independently and the result keeps the signedness of the first argument. -/

/-- CompCert's `classify_shift_cases`. -/
inductive ShiftCase where
  | ii (s : Signedness) | ll (s : Signedness) | il (s : Signedness) | li (s : Signedness)
  | default
  deriving Repr, Inhabited

def classifyShift (ty1 ty2 : CType) : ShiftCase :=
  match typeconv ty1, typeconv ty2 with
  | .Tint .I32 .Unsigned _, .Tint _ _ _ => .ii .Unsigned
  | .Tint _ _ _, .Tint _ _ _ => .ii .Signed
  | .Tint .I32 .Unsigned _, .Tlong _ _ => .il .Unsigned
  | .Tint _ _ _, .Tlong _ _ => .il .Signed
  | .Tlong s _, .Tint _ _ _ => .li s
  | .Tlong s _, .Tlong _ _ => .ll s
  | _, _ => .default

def semShift (semInt : Signedness → I32 → I32 → I32) (semLong : Signedness → I64 → I64 → I64)
    (v1 : Val) (t1 : CType) (v2 : Val) (t2 : CType) : Option Val :=
  match classifyShift t1 t2 with
  | .ii sg =>
      match v1, v2 with
      | .Vint n1, .Vint n2 =>
          if Wrd.ltu n2 (Wrd.iwordsize 32) then some (.Vint (semInt sg n1 n2)) else none
      | _, _ => none
  | .il sg =>
      match v1, v2 with
      | .Vint n1, .Vlong n2 =>
          if Wrd.ltu n2 (Wrd.repr 64 32) then some (.Vint (semInt sg n1 (Wrd.loword n2)))
          else none
      | _, _ => none
  | .li sg =>
      match v1, v2 with
      | .Vlong n1, .Vint n2 =>
          -- `Int64.iwordsize'` is 64 as a 32-bit integer.
          if Wrd.ltu n2 (Wrd.repr 32 64) then
            some (.Vlong (semLong sg n1 (Wrd.repr 64 (Wrd.unsigned n2))))
          else none
      | _, _ => none
  | .ll sg =>
      match v1, v2 with
      | .Vlong n1, .Vlong n2 =>
          if Wrd.ltu n2 (Wrd.iwordsize 64) then some (.Vlong (semLong sg n1 n2)) else none
      | _, _ => none
  | .default => none

def semShl (v1 : Val) (t1 : CType) (v2 : Val) (t2 : CType) : Option Val :=
  semShift (fun _ n1 n2 => Wrd.shl n1 n2) (fun _ n1 n2 => Wrd.shl n1 n2) v1 t1 v2 t2

def semShr (v1 : Val) (t1 : CType) (v2 : Val) (t2 : CType) : Option Val :=
  semShift
    (fun sg n1 n2 => match sg with | .Signed => Wrd.shr n1 n2 | .Unsigned => Wrd.shru n1 n2)
    (fun sg n1 n2 => match sg with | .Signed => Wrd.shr n1 n2 | .Unsigned => Wrd.shru n1 n2)
    v1 t1 v2 t2

/-! ## Comparisons -/

/-- CompCert's `classify_cmp_cases`. -/
inductive CmpCase where
  | pp | pi (si : Signedness) | ip (si : Signedness) | pl | lp | default
  deriving Repr, Inhabited

def classifyCmp (ty1 ty2 : CType) : CmpCase :=
  match typeconv ty1, typeconv ty2 with
  | .Tpointer _ _, .Tpointer _ _ => .pp
  | .Tpointer _ _, .Tint _ si _ => .pi si
  | .Tint _ si _, .Tpointer _ _ => .ip si
  | .Tpointer _ _, .Tlong _ _ => .pl
  | .Tlong _ _, .Tpointer _ _ => .lp
  | _, _ => .default

def cmpPtr (m : Mem) (c : Comparison) (v1 v2 : Val) : Option Val :=
  (if Archi.ptr64 then Val.cmpluBool (Mem.validPointer m) c v1 v2
   else Val.cmpuBool (Mem.validPointer m) c v1 v2).map Val.ofBool

def semCmp (c : Comparison) (v1 : Val) (t1 : CType) (v2 : Val) (t2 : CType) (m : Mem) :
    Option Val :=
  match classifyCmp t1 t2 with
  | .pp => cmpPtr m c v1 v2
  | .pi si =>
      match v2 with
      | .Vint n2 => cmpPtr m c v1 (Val.Vptrofs (ptrofsOfInt si n2))
      | .Vptr _ _ => if Archi.ptr64 then none else cmpPtr m c v1 v2
      | _ => none
  | .ip si =>
      match v1 with
      | .Vint n1 => cmpPtr m c (Val.Vptrofs (ptrofsOfInt si n1)) v2
      | .Vptr _ _ => if Archi.ptr64 then none else cmpPtr m c v1 v2
      | _ => none
  | .pl =>
      match v2 with
      | .Vlong n2 => cmpPtr m c v1 (Val.Vptrofs (Ptrofs.ofInt64 n2))
      | .Vptr _ _ => if Archi.ptr64 then cmpPtr m c v1 v2 else none
      | _ => none
  | .lp =>
      match v1 with
      | .Vlong n1 => cmpPtr m c (Val.Vptrofs (Ptrofs.ofInt64 n1)) v2
      | .Vptr _ _ => if Archi.ptr64 then cmpPtr m c v1 v2 else none
      | _ => none
  | .default =>
      semBinarith
        (fun sg n1 n2 => some (Val.ofBool
            (match sg with | .Signed => Wrd.cmp c n1 n2 | .Unsigned => Wrd.cmpu c n1 n2)))
        (fun sg n1 n2 => some (Val.ofBool
            (match sg with | .Signed => Wrd.cmp c n1 n2 | .Unsigned => Wrd.cmpu c n1 n2)))
        (fun n1 n2 => some (Val.ofBool (CFloat.cmp c n1 n2)))
        (fun n1 n2 => some (Val.ofBool (CFloat32.cmp c n1 n2)))
        v1 t1 v2 t2 m

/-! ## Function applications and `switch` -/

/-- CompCert's `classify_fun_cases`. -/
inductive FunCase where
  | f (targs : List CType) (tres : CType) (cc : CallingConvention)
  | default
  deriving Inhabited

def classifyFun (ty : CType) : FunCase :=
  match ty with
  | .Tfunction args res cc => .f args res cc
  | .Tpointer (.Tfunction args res cc) _ => .f args res cc
  | _ => .default

def semSwitchArg (v : Val) (ty : CType) : Option Int :=
  match ty with
  | .Tint _ _ _ => match v with | .Vint n => some (Wrd.unsigned n) | _ => none
  | .Tlong _ _ => match v with | .Vlong n => some (Wrd.unsigned n) | _ => none
  | _ => none

/-! ## Combined semantics -/

def semUnaryOperation (op : UnaryOperation) (v : Val) (ty : CType) (m : Mem) : Option Val :=
  match op with
  | .Onotbool => semNotbool v ty m
  | .Onotint => semNotint v ty
  | .Oneg => semNeg v ty
  | .Oabsfloat => semAbsfloat v ty

def semBinaryOperation (cenv : CompositeEnv) (op : BinaryOperation)
    (v1 : Val) (t1 : CType) (v2 : Val) (t2 : CType) (m : Mem) : Option Val :=
  match op with
  | .Oadd => semAdd cenv v1 t1 v2 t2 m
  | .Osub => semSub cenv v1 t1 v2 t2 m
  | .Omul => semMul v1 t1 v2 t2 m
  | .Omod => semMod v1 t1 v2 t2 m
  | .Odiv => semDiv v1 t1 v2 t2 m
  | .Oand => semAnd v1 t1 v2 t2 m
  | .Oor => semOr v1 t1 v2 t2 m
  | .Oxor => semXor v1 t1 v2 t2 m
  | .Oshl => semShl v1 t1 v2 t2
  | .Oshr => semShr v1 t1 v2 t2
  | .Oeq => semCmp .Ceq v1 t1 v2 t2 m
  | .One => semCmp .Cne v1 t1 v2 t2 m
  | .Olt => semCmp .Clt v1 t1 v2 t2 m
  | .Ogt => semCmp .Cgt v1 t1 v2 t2 m
  | .Ole => semCmp .Cle v1 t1 v2 t2 m
  | .Oge => semCmp .Cge v1 t1 v2 t2 m

def semIncrdecr (cenv : CompositeEnv) (id : IncrOrDecr) (v : Val) (ty : CType) (m : Mem) :
    Option Val :=
  match id with
  | .Incr => semAdd cenv v ty (.Vint 1) typeInt32s m
  | .Decr => semSub cenv v ty (.Vint 1) typeInt32s m

def incrdecrType (ty : CType) : CType :=
  match typeconv ty with
  | .Tpointer ty a => .Tpointer ty a
  | .Tint sz sg _ => .Tint sz sg noattr
  | .Tlong sg _ => .Tlong sg noattr
  | .Tfloat sz _ => .Tfloat sz noattr
  | _ => .Tvoid

/-! ## Bitfield access -/

def chunkForCarrier : Intsize → MemoryChunk
  | .I8 | .IBool => .Mint8unsigned
  | .I16 => .Mint16unsigned
  | .I32 => .Mint32

def bitsizeCarrier : Intsize → Int
  | .I8 | .IBool => 8
  | .I16 => 16
  | .I32 => 32

/-- Bit 0 is the least significant bit on little-endian, the most significant
    one on big-endian. -/
def firstBit (sz : Intsize) (pos width : Int) : Int :=
  if Archi.bigEndian then bitsizeCarrier sz - pos - width else pos

def bitfieldExtract (sz : Intsize) (sg : Signedness) (pos width : Int) (c : I32) : I32 :=
  if sz == .IBool || sg == .Unsigned
  then Wrd.unsignedBitfieldExtract (firstBit sz pos width) width c
  else Wrd.signedBitfieldExtract (firstBit sz pos width) width c

def bitfieldNormalize (sz : Intsize) (sg : Signedness) (width : Int) (n : I32) : I32 :=
  if sz == .IBool || sg == .Unsigned then Wrd.zeroExt width n else Wrd.signExt width n

end CompCert
