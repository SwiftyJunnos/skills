/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`cfrontend/Ctypes.v` of CompCert 3.17.

Original notice of CompCert 3.17 `cfrontend/Ctypes.v`, verbatim:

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
import CompCert.Common.Globalenvs

/-!
# Port of `cfrontend/Ctypes.v`

C types, composite (struct/union) environments, and the layout algorithm:
`sizeof`, `alignof`, `field_offset` including ISO C bitfields.

Structural notes:

* `composite` loses its three proof fields (`co_sizeof_pos`,
  `co_alignof_two_p`, `co_sizeof_alignof`), and `Ctypes.program` loses
  `prog_comp_env_eq`, as everywhere in this port.
* `alignof` / `sizeof` / `rank_type` recurse through `Tarray` and look composites
  up in the environment.  In Coq they are plain `Fixpoint`s on the type; the
  same works here.
-/

namespace CompCert

/-- CompCert's `signedness`. -/
inductive Signedness where
  | Signed | Unsigned
  deriving Repr, DecidableEq, Inhabited

/-- CompCert's `intsize`. -/
inductive Intsize where
  | I8 | I16 | I32 | IBool
  deriving Repr, DecidableEq, Inhabited

/-- CompCert's `floatsize`. -/
inductive Floatsize where
  | F32 | F64
  deriving Repr, DecidableEq, Inhabited

/-- CompCert's `attr`.  `attrAlignas` is the log2 of the required alignment. -/
structure Attr where
  attrVolatile : Bool
  attrAlignas : Option Nat
  deriving Repr, DecidableEq, Inhabited

def noattr : Attr := ⟨false, none⟩

/-- CompCert's `type`. -/
inductive CType where
  | Tvoid
  | Tint (sz : Intsize) (sg : Signedness) (a : Attr)
  | Tlong (sg : Signedness) (a : Attr)
  | Tfloat (sz : Floatsize) (a : Attr)
  | Tpointer (t : CType) (a : Attr)
  | Tarray (t : CType) (n : Int) (a : Attr)
  | Tfunction (targs : List CType) (tres : CType) (cc : CallingConvention)
  | Tstruct (id : Ident) (a : Attr)
  | Tunion (id : Ident) (a : Attr)
  deriving Repr, Inhabited

namespace CType

-- CompCert's `type_eq`.  `deriving DecidableEq` cannot handle the nested
-- `List CType` of `Tfunction`, so equality is spelled out, mutually with the
-- list case.
mutual

/-- CompCert's `type_eq`, as a boolean. -/
def beq : CType → CType → Bool
  | Tvoid, Tvoid => true
  | Tint s1 g1 a1, Tint s2 g2 a2 => s1 == s2 && g1 == g2 && a1 == a2
  | Tlong g1 a1, Tlong g2 a2 => g1 == g2 && a1 == a2
  | Tfloat s1 a1, Tfloat s2 a2 => s1 == s2 && a1 == a2
  | Tpointer t1 a1, Tpointer t2 a2 => beq t1 t2 && a1 == a2
  | Tarray t1 n1 a1, Tarray t2 n2 a2 => beq t1 t2 && n1 == n2 && a1 == a2
  | Tfunction ar1 r1 c1, Tfunction ar2 r2 c2 => beqList ar1 ar2 && beq r1 r2 && c1 == c2
  | Tstruct i1 a1, Tstruct i2 a2 => i1 == i2 && a1 == a2
  | Tunion i1 a1, Tunion i2 a2 => i1 == i2 && a1 == a2
  | _, _ => false

def beqList : List CType → List CType → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqList xs ys
  | _, _ => false

end

instance : BEq CType := ⟨beq⟩

/-! ### `type_eq` is a lawful `BEq`

    Coq's `type_eq` is a `Decidable` equality, so `dec_eq_true` and friends come
    for free.  `beq` above is hand-written -- `deriving DecidableEq` cannot
    handle the nested `List CType` -- so its lawfulness has to be proved.  It
    is a plain mutual induction and it is what makes the `check type_eq ...`
    guards of the reduction rules usable in a proof. -/

mutual

theorem beq_refl : ∀ (t : CType), beq t t = true
  | .Tvoid => rfl
  | .Tint s g a => by simp [beq]
  | .Tlong g a => by simp [beq]
  | .Tfloat s a => by simp [beq]
  | .Tpointer u a => by simp [beq, beq_refl u]
  | .Tarray u n a => by simp [beq, beq_refl u]
  | .Tfunction ar r c => by simp [beq, beqList_refl ar, beq_refl r]
  | .Tstruct i a => by simp [beq]
  | .Tunion i a => by simp [beq]

theorem beqList_refl : ∀ (l : List CType), beqList l l = true
  | [] => rfl
  | x :: xs => by simp [beqList, beq_refl x, beqList_refl xs]

end

mutual

theorem eq_of_beq : ∀ (t1 t2 : CType), beq t1 t2 = true → t1 = t2
  | .Tvoid, t2, h => by cases t2 <;> simp_all [beq]
  | .Tint s1 g1 a1, t2, h => by cases t2 <;> simp_all [beq]
  | .Tlong g1 a1, t2, h => by cases t2 <;> simp_all [beq]
  | .Tfloat s1 a1, t2, h => by cases t2 <;> simp_all [beq]
  | .Tstruct i1 a1, t2, h => by cases t2 <;> simp_all [beq]
  | .Tunion i1 a1, t2, h => by cases t2 <;> simp_all [beq]
  | .Tpointer u1 a1, t2, h => by
      cases t2 <;> simp only [beq, Bool.and_eq_true, beq_iff_eq,
        Bool.false_eq_true] at h
      rename_i u2 a2
      obtain ⟨e1, e2⟩ := h
      have hu := eq_of_beq u1 u2 e1
      subst hu; subst e2; rfl
  | .Tarray u1 n1 a1, t2, h => by
      cases t2 <;> simp only [beq, Bool.and_eq_true, beq_iff_eq,
        Bool.false_eq_true] at h
      rename_i u2 n2 a2
      obtain ⟨⟨e1, e2⟩, e3⟩ := h
      have hu := eq_of_beq u1 u2 e1
      subst hu; subst e2; subst e3; rfl
  | .Tfunction ar1 r1 c1, t2, h => by
      cases t2 <;> simp only [beq, Bool.and_eq_true, beq_iff_eq,
        Bool.false_eq_true] at h
      rename_i ar2 r2 c2
      obtain ⟨⟨e1, e2⟩, e3⟩ := h
      have ha := eqList_of_beq ar1 ar2 e1
      have hr := eq_of_beq r1 r2 e2
      subst ha; subst hr; subst e3; rfl

theorem eqList_of_beq : ∀ (l1 l2 : List CType), beqList l1 l2 = true → l1 = l2
  | [], l2, h => by cases l2 <;> simp_all [beqList]
  | x :: xs, l2, h => by
      cases l2 <;> simp only [beqList, Bool.and_eq_true, Bool.false_eq_true] at h
      rename_i y ys
      obtain ⟨e1, e2⟩ := h
      have hx := eq_of_beq x y e1
      have hxs := eqList_of_beq xs ys e2
      subst hx; subst hxs; rfl

end

instance : ReflBEq CType where
  rfl := beq_refl _

instance : LawfulBEq CType where
  eq_of_beq h := eq_of_beq _ _ h


def attrOf : CType → Attr
  | Tvoid => noattr
  | Tint _ _ a => a
  | Tlong _ a => a
  | Tfloat _ a => a
  | Tpointer _ a => a
  | Tarray _ _ a => a
  | Tfunction _ _ _ => noattr
  | Tstruct _ a => a
  | Tunion _ a => a

def changeAttributes (f : Attr → Attr) : CType → CType
  | Tvoid => Tvoid
  | Tint sz si a => Tint sz si (f a)
  | Tlong si a => Tlong si (f a)
  | Tfloat sz a => Tfloat sz (f a)
  | Tpointer elt a => Tpointer elt (f a)
  | Tarray elt sz a => Tarray elt sz (f a)
  | t@(Tfunction _ _ _) => t
  | Tstruct id a => Tstruct id (f a)
  | Tunion id a => Tunion id (f a)

@[inline] def removeAttributes (ty : CType) : CType := changeAttributes (fun _ => noattr) ty

def attrUnion (a1 a2 : Attr) : Attr :=
  { attrVolatile := a1.attrVolatile || a2.attrVolatile
    attrAlignas :=
      match a1.attrAlignas, a2.attrAlignas with
      | none, al => al
      | al, none => al
      | some n1, some n2 => some (max n1 n2) }

@[inline] def mergeAttributes (ty : CType) (a : Attr) : CType :=
  changeAttributes (attrUnion a) ty

end CType

/-- Maximal width in bits of a bitfield of the given integer size. -/
def bitsizeIntsize : Intsize → Int
  | .I8 => 8 | .I16 => 16 | .I32 => 32 | .IBool => 1

/-- CompCert's `struct_or_union`. -/
inductive StructOrUnion where
  | Struct | Union
  deriving Repr, DecidableEq, Inhabited

/-- CompCert's `member`. -/
inductive Member where
  | Member_plain (id : Ident) (t : CType)
  | Member_bitfield (id : Ident) (sz : Intsize) (sg : Signedness) (a : Attr)
                    (width : Int) (padding : Bool)
  deriving Repr, BEq, Inhabited

abbrev Members := List Member

namespace Member

def name : Member → Ident
  | Member_plain id _ => id
  | Member_bitfield id _ _ _ _ _ => id

/-- CompCert's `type_member`.  A bitfield narrower than its carrier reads back
    as a *signed* value. -/
def type : Member → CType
  | Member_plain _ t => t
  | Member_bitfield _ sz sg a w _ =>
      let sg' := if w < bitsizeIntsize sz then Signedness.Signed else sg
      .Tint sz sg' a

def isPadding : Member → Bool
  | Member_plain _ _ => false
  | Member_bitfield _ _ _ _ _ p => p

/-- CompCert's `field_zero_or_padding`. -/
def zeroOrPadding : Member → Bool
  | Member_plain _ _ => false
  | Member_bitfield _ _ _ _ w p => w ≤ 0 || p

end Member

/-- CompCert's `composite_definition`. -/
inductive CompositeDefinition where
  | Composite (id : Ident) (su : StructOrUnion) (m : Members) (a : Attr)
  deriving Repr, BEq, Inhabited

def CompositeDefinition.name : CompositeDefinition → Ident
  | .Composite id _ _ _ => id

/-- CompCert's `composite`, minus its three proof fields. -/
structure Composite where
  coSu : StructOrUnion
  coMembers : Members
  coAttr : Attr
  coSizeof : Int
  coAlignof : Int
  coRank : Nat
  deriving Repr, Inhabited

abbrev CompositeEnv := PTree Composite

/-- CompCert's `bitfield`: a plain field, or a bit range inside a carrier. -/
inductive Bitfield where
  | Full
  | Bits (sz : Intsize) (sg : Signedness) (pos : Int) (width : Int)
  deriving Repr, DecidableEq, Inhabited

def typeInt32s : CType := .Tint .I32 .Signed noattr
def typeBool : CType := .Tint .IBool .Signed noattr

/-! ## Conversions -/

/-- CompCert's `typeconv`: the usual unary conversion. -/
def typeconv (ty : CType) : CType :=
  match ty with
  | .Tint .I8 _ _ | .Tint .I16 _ _ | .Tint .IBool _ _ => .Tint .I32 .Signed noattr
  | .Tarray t _ _ => .Tpointer t noattr
  | .Tfunction _ _ _ => .Tpointer ty noattr
  | _ => CType.removeAttributes ty

/-- CompCert's `default_argument_conversion`. -/
def defaultArgumentConversion (ty : CType) : CType :=
  match ty with
  | .Tint .I8 _ _ | .Tint .I16 _ _ | .Tint .IBool _ _ => .Tint .I32 .Signed noattr
  | .Tfloat _ _ => .Tfloat .F64 noattr
  | .Tarray t _ _ => .Tpointer t noattr
  | .Tfunction _ _ _ => .Tpointer ty noattr
  | _ => CType.removeAttributes ty

/-! ## Completeness, alignment, size -/

def completeType (env : CompositeEnv) : CType → Bool
  | .Tvoid => false
  | .Tint _ _ _ | .Tlong _ _ | .Tfloat _ _ | .Tpointer _ _ => true
  | .Tarray t' _ _ => completeType env t'
  | .Tfunction _ _ _ => false
  | .Tstruct id _ | .Tunion id _ => (env.get id).isSome

def completeOrFunctionType (env : CompositeEnv) (t : CType) : Bool :=
  match t with
  | .Tfunction _ _ _ => true
  | _ => completeType env t

/-- CompCert's `align_attr`: `_Alignas(n)` overrides the natural alignment. -/
def alignAttr (a : Attr) (al : Int) : Int :=
  match a.attrAlignas with
  | some l => twoPowerNat l
  | none => al

/-- CompCert's `alignof`.  Total: incomplete types get alignment 1. -/
def alignof (env : CompositeEnv) (t : CType) : Int :=
  alignAttr (CType.attrOf t) <|
    match t with
    | .Tvoid => 1
    | .Tint .I8 _ _ => 1
    | .Tint .I16 _ _ => 2
    | .Tint .I32 _ _ => 4
    | .Tint .IBool _ _ => 1
    | .Tlong _ _ => Archi.alignInt64
    | .Tfloat .F32 _ => 4
    | .Tfloat .F64 _ => Archi.alignFloat64
    | .Tpointer _ _ => if Archi.ptr64 then 8 else 4
    | .Tarray t' _ _ => alignof env t'
    | .Tfunction _ _ _ => 1
    | .Tstruct id _ | .Tunion id _ =>
        match env.get id with | some co => co.coAlignof | none => 1

/-- CompCert's `sizeof`.  Total: `void` and functions have size 1, undefined
    composites size 0. -/
def sizeof (env : CompositeEnv) : CType → Int
  | .Tvoid => 1
  | .Tint .I8 _ _ => 1
  | .Tint .I16 _ _ => 2
  | .Tint .I32 _ _ => 4
  | .Tint .IBool _ _ => 1
  | .Tlong _ _ => 8
  | .Tfloat .F32 _ => 4
  | .Tfloat .F64 _ => 8
  | .Tpointer _ _ => if Archi.ptr64 then 8 else 4
  | .Tarray t' n _ => sizeof env t' * max 0 n
  | .Tfunction _ _ _ => 1
  | .Tstruct id _ | .Tunion id _ =>
      match env.get id with | some co => co.coSizeof | none => 0

/-! ## Layout of struct members

Everything below works in *bits*, which is how CompCert handles bitfields. -/

@[inline] def bitalignof (env : CompositeEnv) (t : CType) : Int := alignof env t * 8
@[inline] def bitsizeof (env : CompositeEnv) (t : CType) : Int := sizeof env t * 8

def bitalignofIntsize : Intsize → Int
  | .I8 | .IBool => 8
  | .I16 => 16
  | .I32 => 32

/-- Coqlib's `floor`. -/
@[inline] def floorDiv (n amount : Int) : Int := zdiv n amount * amount

/-- CompCert's `next_field`: the bit position just after member `m`. -/
def nextField (env : CompositeEnv) (pos : Int) (m : Member) : Int :=
  match m with
  | .Member_plain _ t => align pos (bitalignof env t) + bitsizeof env t
  | .Member_bitfield _ sz _ _ w _ =>
      let s := bitalignofIntsize sz
      if w ≤ 0 then align pos s
      else
        let curr := floorDiv pos s
        let next := curr + s
        if pos + w ≤ next then pos + w else next + w

/-- CompCert's `layout_field`: byte offset and bitfield designator. -/
def layoutField (env : CompositeEnv) (pos : Int) (m : Member) : Res (Int × Bitfield) :=
  match m with
  | .Member_plain _ t => .OK (zdiv (align pos (bitalignof env t)) 8, .Full)
  | .Member_bitfield _ sz sg _ w _ =>
      if w ≤ 0 then .Error [.MSG "accessing zero-width bitfield"]
      else if bitsizeIntsize sz < w then .Error [.MSG "bitfield too wide"]
      else
        let s := bitalignofIntsize sz
        let start := floorDiv pos s
        let next := start + s
        if pos + w ≤ next then .OK (zdiv start 8, .Bits sz sg (pos - start) w)
        else .OK (zdiv next 8, .Bits sz sg 0 w)

def layoutStart (p : Int) (bf : Bitfield) : Int :=
  p * 8 + match bf with | .Full => 0 | .Bits _ _ pos _ => pos

def layoutWidth (env : CompositeEnv) (t : CType) (bf : Bitfield) : Int :=
  match bf with | .Full => bitsizeof env t | .Bits _ _ _ w => w

def layoutAlignment (env : CompositeEnv) (t : CType) (bf : Bitfield) : Int :=
  match bf with
  | .Full => alignof env t
  | .Bits sz _ _ _ => zdiv (bitalignofIntsize sz) 8

/-! ## Size and alignment of composites -/

def alignofComposite (env : CompositeEnv) : Members → Int
  | [] => 1
  | m :: ms =>
      if m.isPadding then alignofComposite env ms
      else max (alignof env m.type) (alignofComposite env ms)

def bitsizeofStruct (env : CompositeEnv) (cur : Int) : Members → Int
  | [] => cur
  | m :: ms => bitsizeofStruct env (nextField env cur m) ms

@[inline] def bytesOfBits (n : Int) : Int := zdiv (n + 7) 8

@[inline] def sizeofStruct (env : CompositeEnv) (m : Members) : Int :=
  bytesOfBits (bitsizeofStruct env 0 m)

def sizeofUnion (env : CompositeEnv) : Members → Int
  | [] => 0
  | m :: ms => max (sizeof env m.type) (sizeofUnion env ms)

def sizeofComposite (env : CompositeEnv) (su : StructOrUnion) (m : Members) : Int :=
  match su with
  | .Struct => sizeofStruct env m
  | .Union => sizeofUnion env m

/-! ## Field lookup -/

def fieldType (id : Ident) : Members → Res CType
  | [] => .Error [.MSG "Unknown field ", .CTX id]
  | m :: ms => if id == m.name then .OK m.type else fieldType id ms

def fieldOffsetRec (env : CompositeEnv) (id : Ident) : Members → Int → Res (Int × Bitfield)
  | [], _ => .Error [.MSG "Unknown field ", .CTX id]
  | m :: ms, pos =>
      if id == m.name then layoutField env pos m
      else fieldOffsetRec env id ms (nextField env pos m)

@[inline] def fieldOffset (env : CompositeEnv) (id : Ident) (ms : Members) :
    Res (Int × Bitfield) :=
  fieldOffsetRec env id ms 0

/-- CompCert's `union_field_offset`: the byte offset is always 0. -/
def unionFieldOffset (env : CompositeEnv) (id : Ident) : Members → Res (Int × Bitfield)
  | [] => .Error [.MSG "Unknown field ", .CTX id]
  | m :: ms => if id == m.name then layoutField env 0 m else unionFieldOffset env id ms

/-! ## Access modes -/

/-- CompCert's `mode`. -/
inductive AccessMode where
  | By_value (chunk : MemoryChunk)
  | By_reference
  | By_copy
  | By_nothing
  deriving Repr, DecidableEq, Inhabited

def accessMode : CType → AccessMode
  | .Tint .I8 .Signed _ => .By_value .Mint8signed
  | .Tint .I8 .Unsigned _ => .By_value .Mint8unsigned
  | .Tint .I16 .Signed _ => .By_value .Mint16signed
  | .Tint .I16 .Unsigned _ => .By_value .Mint16unsigned
  | .Tint .I32 _ _ => .By_value .Mint32
  | .Tint .IBool _ _ => .By_value .Mbool
  | .Tlong _ _ => .By_value .Mint64
  | .Tfloat .F32 _ => .By_value .Mfloat32
  | .Tfloat .F64 _ => .By_value .Mfloat64
  | .Tvoid => .By_nothing
  | .Tpointer _ _ => .By_value MemoryChunk.Mptr
  | .Tarray _ _ _ => .By_reference
  | .Tfunction _ _ _ => .By_reference
  | .Tstruct _ _ => .By_copy
  | .Tunion _ _ => .By_copy

/-- A type denotes a volatile access when it is `volatile` *and* accessed by
    value. -/
def typeIsVolatile (ty : CType) : Bool :=
  match accessMode ty with
  | .By_value _ => (CType.attrOf ty).attrVolatile
  | _ => false

/-- CompCert's `alignof_blockcopy`: capped at 8. -/
def alignofBlockcopy (env : CompositeEnv) : CType → Int
  | .Tvoid => 1
  | .Tint .I8 _ _ => 1
  | .Tint .I16 _ _ => 2
  | .Tint .I32 _ _ => 4
  | .Tint .IBool _ _ => 1
  | .Tlong _ _ => 8
  | .Tfloat .F32 _ => 4
  | .Tfloat .F64 _ => 8
  | .Tpointer _ _ => if Archi.ptr64 then 8 else 4
  | .Tarray t' _ _ => alignofBlockcopy env t'
  | .Tfunction _ _ _ => 1
  | .Tstruct id _ | .Tunion id _ =>
      match env.get id with | some co => min 8 co.coAlignof | none => 1

/-! ## Ranks -/

def rankType (ce : CompositeEnv) : CType → Nat
  | .Tarray t' _ _ => rankType ce t' + 1
  | .Tstruct id _ | .Tunion id _ =>
      match ce.get id with | none => 0 | some co => co.coRank + 1
  | _ => 0

def rankMembers (ce : CompositeEnv) : Members → Nat
  | [] => 0
  | .Member_plain _ t :: m => max (rankType ce t) (rankMembers ce m)
  | .Member_bitfield _ _ _ _ _ _ :: m => rankMembers ce m

/-! ## C types to back-end types -/

def typeOfParams (params : List (Ident × CType)) : List CType := params.map Prod.snd

def typOfType : CType → Typ
  | .Tvoid => .Tint
  | .Tint _ _ _ => .Tint
  | .Tlong _ _ => .Tlong
  | .Tfloat .F32 _ => .Tsingle
  | .Tfloat .F64 _ => .Tfloat
  | .Tpointer _ _ | .Tarray _ _ _ | .Tfunction _ _ _ | .Tstruct _ _ | .Tunion _ _ => Typ.Tptr

def argtypeOfType : CType → XType
  | .Tvoid => .Xvoid
  | .Tint .I32 _ _ => .Xint
  | .Tint .I8 .Signed _ => .Xint8signed
  | .Tint .I8 .Unsigned _ => .Xint8unsigned
  | .Tint .I16 .Signed _ => .Xint16signed
  | .Tint .I16 .Unsigned _ => .Xint16unsigned
  | .Tint .IBool _ _ => .Xbool
  | .Tlong _ _ => .Xlong
  | .Tfloat .F32 _ => .Xsingle
  | .Tfloat .F64 _ => .Xfloat
  | .Tpointer _ _ => .Xptr
  | .Tarray _ _ _ | .Tfunction _ _ _ | .Tstruct _ _ | .Tunion _ _ => .Xptr

/-- Array, function, struct and union types cannot be function return types, so
    they map to `Xvoid` here (unlike `argtype_of_type`). -/
def rettypeOfType : CType → XType
  | .Tvoid => .Xvoid
  | .Tint .I32 _ _ => .Xint
  | .Tint .I8 .Signed _ => .Xint8signed
  | .Tint .I8 .Unsigned _ => .Xint8unsigned
  | .Tint .I16 .Signed _ => .Xint16signed
  | .Tint .I16 .Unsigned _ => .Xint16unsigned
  | .Tint .IBool _ _ => .Xbool
  | .Tlong _ _ => .Xlong
  | .Tfloat .F32 _ => .Xsingle
  | .Tfloat .F64 _ => .Xfloat
  | .Tpointer _ _ => .Xptr
  | .Tarray _ _ _ | .Tfunction _ _ _ | .Tstruct _ _ | .Tunion _ _ => .Xvoid

def signatureOfType (args : List CType) (res : CType) (cc : CallingConvention) : Signature :=
  ⟨args.map argtypeOfType, rettypeOfType res, cc⟩

/-! ## Building the composite environment -/

def completeMembers (env : CompositeEnv) : Members → Bool
  | [] => true
  | m :: ms => completeType env m.type && completeMembers env ms

def compositeOfDef (env : CompositeEnv) (id : Ident) (su : StructOrUnion)
    (m : Members) (a : Attr) : Res Composite :=
  match env.get id with
  | some _ => .Error [.MSG "Multiple definitions of struct or union ", .CTX id]
  | none =>
      if !completeMembers env m then
        .Error [.MSG "Incomplete struct or union ", .CTX id]
      else
        let al := alignAttr a (alignofComposite env m)
        .OK { coSu := su, coMembers := m, coAttr := a
              coSizeof := align (sizeofComposite env su m) al
              coAlignof := al
              coRank := rankMembers env m }

def addCompositeDefinitions (env : CompositeEnv) : List CompositeDefinition → Res CompositeEnv
  | [] => .OK env
  | .Composite id su m a :: defs =>
      match compositeOfDef env id su m a with
      | .Error e => .Error e
      | .OK co => addCompositeDefinitions (env.set id co) defs

def buildCompositeEnv (defs : List CompositeDefinition) : Res CompositeEnv :=
  addCompositeDefinitions PTree.empty defs

/-! ## Programs -/

/-- CompCert's `Ctypes.fundef F`.  Note that this is **not** `AST.fundef`: the
    C front-end carries the C signature of external functions. -/
inductive CFundef (F : Type) where
  | Internal (f : F)
  | External (ef : ExternalFunction) (args : List CType) (res : CType) (cc : CallingConvention)

/-- CompCert's `Ctypes.program F`, minus `prog_comp_env_eq`.  `F` is the type of
    function definitions (`Csyntax.function` for CompCert C). -/
structure CProgram (F : Type) where
  progDefs : List (Ident × Globdef (CFundef F) CType)
  progPublic : List Ident
  progMain : Ident
  progTypes : List CompositeDefinition
  progCompEnv : CompositeEnv

/-- CompCert's `program_of_program` coercion. -/
def CProgram.toProgram {F : Type} (p : CProgram F) : Program (CFundef F) CType :=
  { progDefs := p.progDefs, progPublic := p.progPublic, progMain := p.progMain }

/-- CompCert's `make_program`. -/
def makeProgram {F : Type} (types : List CompositeDefinition)
    (defs : List (Ident × Globdef (CFundef F) CType)) (pub : List Ident) (main : Ident) :
    Res (CProgram F) :=
  match buildCompositeEnv types with
  | .Error e => .Error e
  | .OK ce => .OK { progDefs := defs, progPublic := pub, progMain := main
                    progTypes := types, progCompEnv := ce }

end CompCert
