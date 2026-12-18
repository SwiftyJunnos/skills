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
from 2026-08-31 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.AST

/-!
# Port of `common/Values.v`

Only the operations reachable from `Cexec` are ported.  `Values.v` defines a
hundred `Val.*` combinators for the back-end (`Val.mul`, `Val.shrx`, ...); the C
front-end computes with `Int.*` / `Float.*` directly inside `Cop`, so the list
below (obtained by grepping `Val.` in `Cop`, `Csem`, `Cexec`, `Events`,
`Memory`, `Memdata`, `Globalenvs`) is complete for our purposes.

The relational parts of `Values.v` -- `Val.lessdef`, `Val.inject`, and their
theory -- are compiler-correctness machinery with no executable content, and
are deliberately absent.
-/

namespace CompCert

/-- CompCert's `block`. -/
abbrev Block := Positive

/-- CompCert's `val`. -/
inductive Val where
  | Vundef
  | Vint (n : I32)
  | Vlong (n : I64)
  | Vfloat (f : CFloat)
  | Vsingle (f : CFloat32)
  | Vptr (b : Block) (ofs : Ptrofs)
  deriving Inhabited

namespace Val

/-- CompCert's `Val.eq`: structural equality, using `Float.eq_dec` on floats
    (so `Vfloat 0.0` and `Vfloat (-0.0)` are distinct). -/
def eq : Val → Val → Bool
  | .Vundef, .Vundef => true
  | .Vint a, .Vint b => a == b
  | .Vlong a, .Vlong b => a == b
  | .Vfloat a, .Vfloat b => CFloat.eqDec a b
  | .Vsingle a, .Vsingle b => CFloat32.eqDec a b
  | .Vptr b1 o1, .Vptr b2 o2 => b1 == b2 && o1 == o2
  | _, _ => false

instance : BEq Val := ⟨eq⟩

def Vzero : Val := .Vint 0
def Vone : Val := .Vint 1
def Vmone : Val := .Vint (Wrd.mone)
def Vtrue : Val := .Vint 1
def Vfalse : Val := .Vint 0

def Vnullptr : Val := if Archi.ptr64 then .Vlong 0 else .Vint 0

def Vptrofs (n : Ptrofs) : Val :=
  if Archi.ptr64 then .Vlong (Ptrofs.toInt64 n) else .Vint (Ptrofs.toInt n)

/-! ## Typing predicates (as decidable `Bool`s) -/

/-- CompCert's `Val.has_type`. -/
def hasType (v : Val) (t : Typ) : Bool :=
  match v, t with
  | .Vundef, _ => true
  | .Vint _, .Tint => true
  | .Vlong _, .Tlong => true
  | .Vfloat _, .Tfloat => true
  | .Vsingle _, .Tsingle => true
  | .Vptr _ _, .Tint => !Archi.ptr64
  | .Vptr _ _, .Tlong => Archi.ptr64
  | .Vint _, .Tany32 => true
  | .Vsingle _, .Tany32 => true
  | .Vptr _ _, .Tany32 => !Archi.ptr64
  | _, .Tany64 => true
  | _, _ => false

/-- Shared body of `has_argtype` and `has_rettype`; they differ only on `Xany64`
    and on `Vundef`. -/
def hasXTypeCommon (v : Val) (x : XType) : Option Bool :=
  match x, v with
  | .Xbool, .Vint n => some (n == 0 || n == 1)
  | .Xint8signed, .Vint n => some (n == Wrd.signExt 8 n)
  | .Xint8unsigned, .Vint n => some (n == Wrd.zeroExt 8 n)
  | .Xint16signed, .Vint n => some (n == Wrd.signExt 16 n)
  | .Xint16unsigned, .Vint n => some (n == Wrd.zeroExt 16 n)
  | .Xint, .Vint _ => some true
  | .Xint, .Vptr _ _ => some (!Archi.ptr64)
  | .Xlong, .Vlong _ => some true
  | .Xlong, .Vptr _ _ => some Archi.ptr64
  | .Xfloat, .Vfloat _ => some true
  | .Xsingle, .Vsingle _ => some true
  | .Xptr, .Vptr _ _ => some true
  | .Xptr, .Vint _ => some (!Archi.ptr64)
  | .Xptr, .Vlong _ => some Archi.ptr64
  | .Xany32, .Vint _ => some true
  | .Xany32, .Vsingle _ => some true
  | .Xany32, .Vptr _ _ => some (!Archi.ptr64)
  | _, _ => none

/-- CompCert's `Val.has_argtype`.  `Xany64` accepts every *defined* value;
    `Vundef` is rejected except at `Xvoid`. -/
def hasArgtype (v : Val) (x : XType) : Bool :=
  match hasXTypeCommon v x with
  | some b => b
  | none =>
      match x, v with
      | .Xany64, .Vundef => false
      | .Xany64, _ => true
      | .Xvoid, _ => true
      | _, _ => false

/-- CompCert's `Val.has_rettype`.  Differs from `has_argtype` in two places:
    `Xany64` accepts `Vundef` too, and there is no `Xvoid` catch-all, so at
    `Xvoid` only `Vundef` is accepted. -/
def hasRettype (v : Val) (x : XType) : Bool :=
  match hasXTypeCommon v x with
  | some b => b
  | none =>
      match x, v with
      | .Xany64, _ => true
      | _, .Vundef => true
      | _, _ => false

/-! ## Booleans -/

def ofBool (b : Bool) : Val := if b then Vtrue else Vfalse

def isBool (v : Val) : Bool := eq v Vtrue || eq v Vfalse

def normBool (v : Val) : Val := if isBool v then v else .Vundef

/-! ## Arithmetic and pointer operations -/

def zeroExt (nbits : Int) (v : Val) : Val :=
  match v with
  | .Vint n => .Vint (Wrd.zeroExt nbits n)
  | _ => .Vundef

def signExt (nbits : Int) (v : Val) : Val :=
  match v with
  | .Vint n => .Vint (Wrd.signExt nbits n)
  | _ => .Vundef

def add (v1 v2 : Val) : Val :=
  match v1, v2 with
  | .Vint n1, .Vint n2 => .Vint (n1 + n2)
  | .Vptr b1 ofs1, .Vint n2 =>
      if Archi.ptr64 then .Vundef else .Vptr b1 (Ptrofs.add ofs1 (Ptrofs.ofInt n2))
  | .Vint n1, .Vptr b2 ofs2 =>
      if Archi.ptr64 then .Vundef else .Vptr b2 (Ptrofs.add ofs2 (Ptrofs.ofInt n1))
  | _, _ => .Vundef

def addl (v1 v2 : Val) : Val :=
  match v1, v2 with
  | .Vlong n1, .Vlong n2 => .Vlong (n1 + n2)
  | .Vptr b1 ofs1, .Vlong n2 =>
      if Archi.ptr64 then .Vptr b1 (Ptrofs.add ofs1 (Ptrofs.ofInt64 n2)) else .Vundef
  | .Vlong n1, .Vptr b2 ofs2 =>
      if Archi.ptr64 then .Vptr b2 (Ptrofs.add ofs2 (Ptrofs.ofInt64 n1)) else .Vundef
  | _, _ => .Vundef

/-- CompCert's `Val.subl`.  Unlike `addl`, subtracting two pointers into the
    same block is defined. -/
def subl (v1 v2 : Val) : Val :=
  match v1, v2 with
  | .Vlong n1, .Vlong n2 => .Vlong (n1 - n2)
  | .Vptr b1 ofs1, .Vlong n2 =>
      if Archi.ptr64 then .Vptr b1 (Ptrofs.sub ofs1 (Ptrofs.ofInt64 n2)) else .Vundef
  | .Vptr b1 ofs1, .Vptr b2 ofs2 =>
      if !Archi.ptr64 then .Vundef
      else if b1 == b2 then .Vlong (Ptrofs.toInt64 (Ptrofs.sub ofs1 ofs2)) else .Vundef
  | _, _ => .Vundef

/-- CompCert's `Val.mull'`: widening 32x32 -> 64 multiplication. -/
def mull' (v1 v2 : Val) : Val :=
  match v1, v2 with
  | .Vint n1, .Vint n2 => .Vlong (Wrd.repr 64 (Wrd.unsigned n1 * Wrd.unsigned n2))
  | _, _ => .Vundef

def divls (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | .Vlong n1, .Vlong n2 =>
      if n2 == 0 || (n1 == Wrd.repr 64 (Wrd.minSigned 64) && n2 == Wrd.mone) then none
      else some (.Vlong (Wrd.divs n1 n2))
  | _, _ => none

def modls (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | .Vlong n1, .Vlong n2 =>
      if n2 == 0 || (n1 == Wrd.repr 64 (Wrd.minSigned 64) && n2 == Wrd.mone) then none
      else some (.Vlong (Wrd.mods n1 n2))
  | _, _ => none

def divlu (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | .Vlong n1, .Vlong n2 => if n2 == 0 then none else some (.Vlong (Wrd.divu n1 n2))
  | _, _ => none

def modlu (v1 v2 : Val) : Option Val :=
  match v1, v2 with
  | .Vlong n1, .Vlong n2 => if n2 == 0 then none else some (.Vlong (Wrd.modu n1 n2))
  | _, _ => none

/-- The shift amount of the 64-bit shifts is a 32-bit integer; `Int64.iwordsize'`
    is `64` at width 32. -/
def shiftAmount64 (n2 : I32) : Option I64 :=
  if Wrd.ltu n2 (Wrd.repr 32 64) then some (Wrd.repr 64 (Wrd.unsigned n2)) else none

def shll (v1 v2 : Val) : Val :=
  match v1, v2 with
  | .Vlong n1, .Vint n2 =>
      match shiftAmount64 n2 with | some k => .Vlong (Wrd.shl n1 k) | none => .Vundef
  | _, _ => .Vundef

def shrl (v1 v2 : Val) : Val :=
  match v1, v2 with
  | .Vlong n1, .Vint n2 =>
      match shiftAmount64 n2 with | some k => .Vlong (Wrd.shr n1 k) | none => .Vundef
  | _, _ => .Vundef

def shrlu (v1 v2 : Val) : Val :=
  match v1, v2 with
  | .Vlong n1, .Vint n2 =>
      match shiftAmount64 n2 with | some k => .Vlong (Wrd.shru n1 k) | none => .Vundef
  | _, _ => .Vundef

def longofwords (v1 v2 : Val) : Val :=
  match v1, v2 with
  | .Vint n1, .Vint n2 => .Vlong (Wrd.ofwords n1 n2)
  | _, _ => .Vundef

def loword (v : Val) : Val :=
  match v with | .Vlong n => .Vint (Wrd.loword n) | _ => .Vundef

def hiword (v : Val) : Val :=
  match v with | .Vlong n => .Vint (Wrd.hiword n) | _ => .Vundef

def offsetPtr (v : Val) (delta : Ptrofs) : Val :=
  match v with | .Vptr b ofs => .Vptr b (Ptrofs.add ofs delta) | _ => .Vundef

/-! ## Pointer comparisons

CompCert puts these in a section parameterised by `valid_ptr : block -> Z ->
bool`; we pass it explicitly. -/

/-- CompCert's `cmp_different_blocks`. -/
def cmpDifferentBlocks (c : Comparison) : Option Bool :=
  match c with
  | .Ceq => some false
  | .Cne => some true
  | _ => none

def cmpuBool (validPtr : Block → Int → Bool) (c : Comparison) (v1 v2 : Val) : Option Bool :=
  let weakValidPtr := fun b ofs => validPtr b ofs || validPtr b (ofs - 1)
  match v1, v2 with
  | .Vint n1, .Vint n2 => some (Wrd.cmpu c n1 n2)
  | .Vint n1, .Vptr b2 ofs2 =>
      if Archi.ptr64 then none
      else if n1 == 0 && weakValidPtr b2 (Ptrofs.unsigned ofs2) then cmpDifferentBlocks c
      else none
  | .Vptr b1 ofs1, .Vptr b2 ofs2 =>
      if Archi.ptr64 then none
      else if b1 == b2 then
        if weakValidPtr b1 (Ptrofs.unsigned ofs1) && weakValidPtr b2 (Ptrofs.unsigned ofs2)
        then some (Ptrofs.cmpu c ofs1 ofs2) else none
      else
        if validPtr b1 (Ptrofs.unsigned ofs1) && validPtr b2 (Ptrofs.unsigned ofs2)
        then cmpDifferentBlocks c else none
  | .Vptr b1 ofs1, .Vint n2 =>
      if Archi.ptr64 then none
      else if n2 == 0 && weakValidPtr b1 (Ptrofs.unsigned ofs1) then cmpDifferentBlocks c
      else none
  | _, _ => none

def cmpluBool (validPtr : Block → Int → Bool) (c : Comparison) (v1 v2 : Val) : Option Bool :=
  let weakValidPtr := fun b ofs => validPtr b ofs || validPtr b (ofs - 1)
  match v1, v2 with
  | .Vlong n1, .Vlong n2 => some (Wrd.cmpu c n1 n2)
  | .Vlong n1, .Vptr b2 ofs2 =>
      if !Archi.ptr64 then none
      else if n1 == 0 && weakValidPtr b2 (Ptrofs.unsigned ofs2) then cmpDifferentBlocks c
      else none
  | .Vptr b1 ofs1, .Vptr b2 ofs2 =>
      if !Archi.ptr64 then none
      else if b1 == b2 then
        if weakValidPtr b1 (Ptrofs.unsigned ofs1) && weakValidPtr b2 (Ptrofs.unsigned ofs2)
        then some (Ptrofs.cmpu c ofs1 ofs2) else none
      else
        if validPtr b1 (Ptrofs.unsigned ofs1) && validPtr b2 (Ptrofs.unsigned ofs2)
        then cmpDifferentBlocks c else none
  | .Vptr b1 ofs1, .Vlong n2 =>
      if !Archi.ptr64 then none
      else if n2 == 0 && weakValidPtr b1 (Ptrofs.unsigned ofs1) then cmpDifferentBlocks c
      else none
  | _, _ => none

/-! ## Normalisation -/

def normalize (v : Val) (ty : Typ) : Val :=
  match v, ty with
  | .Vundef, _ => .Vundef
  | .Vint _, .Tint => v
  | .Vlong _, .Tlong => v
  | .Vfloat _, .Tfloat => v
  | .Vsingle _, .Tsingle => v
  | .Vptr _ _, .Tint => if Archi.ptr64 then .Vundef else v
  | .Vptr _ _, .Tany32 => if Archi.ptr64 then .Vundef else v
  | .Vptr _ _, .Tlong => if Archi.ptr64 then v else .Vundef
  | .Vint _, .Tany32 => v
  | .Vsingle _, .Tany32 => v
  | _, .Tany64 => v
  | _, _ => .Vundef

/-- CompCert's `Val.load_result`. -/
def loadResult (chunk : MemoryChunk) (v : Val) : Val :=
  match chunk, v with
  | .Mbool, .Vint n => normBool (.Vint (Wrd.zeroExt 8 n))
  | .Mint8signed, .Vint n => .Vint (Wrd.signExt 8 n)
  | .Mint8unsigned, .Vint n => .Vint (Wrd.zeroExt 8 n)
  | .Mint16signed, .Vint n => .Vint (Wrd.signExt 16 n)
  | .Mint16unsigned, .Vint n => .Vint (Wrd.zeroExt 16 n)
  | .Mint32, .Vint n => .Vint n
  | .Mint32, .Vptr b ofs => if Archi.ptr64 then .Vundef else .Vptr b ofs
  | .Mint64, .Vlong n => .Vlong n
  | .Mint64, .Vptr b ofs => if Archi.ptr64 then .Vptr b ofs else .Vundef
  | .Mfloat32, .Vsingle f => .Vsingle f
  | .Mfloat64, .Vfloat f => .Vfloat f
  | .Many32, .Vint _ => v
  | .Many32, .Vsingle _ => v
  | .Many32, .Vptr _ _ => if Archi.ptr64 then .Vundef else v
  | .Many64, _ => v
  | _, _ => .Vundef

end Val

end CompCert
