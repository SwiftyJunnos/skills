/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/AST.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/AST.v`, verbatim:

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
import CompCert.Common.Errors
import CompCert.Lib.Floats

/-!
# Port of `common/AST.v`

Only the parts reachable from `Cexec` are kept: types, signatures, memory
chunks, initialisation data, global definitions, programs, and external
functions.  The `transform_program*` combinators (compiler passes) are out of
scope for an interpreter.
-/

namespace CompCert

/-- CompCert's `ident`. -/
abbrev Ident := Positive

/-- CompCert's `typ`, the weak types of the intermediate languages. -/
inductive Typ where
  | Tint      -- 32-bit integers or pointers
  | Tfloat    -- 64-bit doubles
  | Tlong     -- 64-bit integers
  | Tsingle   -- 32-bit singles
  | Tany32
  | Tany64
  deriving Repr, DecidableEq, Inhabited

namespace Typ

def Tptr : Typ := if Archi.ptr64 then Tlong else Tint

def size : Typ → Int
  | Tint => 4 | Tfloat => 8 | Tlong => 8 | Tsingle => 4 | Tany32 => 4 | Tany64 => 8

end Typ

/-- CompCert's `xtype`, the extended types used in external-function signatures. -/
inductive XType where
  | Xbool
  | Xint8signed | Xint8unsigned | Xint16signed | Xint16unsigned
  | Xint | Xfloat | Xlong | Xsingle | Xptr | Xany32 | Xany64 | Xvoid
  deriving Repr, DecidableEq, Inhabited

namespace XType

def Xsize_t : XType := if Archi.ptr64 then Xlong else Xint

/-- CompCert's `inj_type`. -/
def ofTyp : Typ → XType
  | .Tint => Xint | .Tfloat => Xfloat | .Tlong => Xlong
  | .Tsingle => Xsingle | .Tany32 => Xany32 | .Tany64 => Xany64

/-- CompCert's `proj_xtype`. -/
def toTyp : XType → Typ
  | Xbool | Xint8signed | Xint8unsigned | Xint16signed | Xint16unsigned | Xint => .Tint
  | Xfloat => .Tfloat
  | Xlong => .Tlong
  | Xsingle => .Tsingle
  | Xptr => Typ.Tptr
  | Xany32 => .Tany32
  | Xany64 => .Tany64
  | Xvoid => .Tint

end XType

/-- CompCert's `calling_convention`. -/
structure CallingConvention where
  ccVararg : Option Int := none
  ccUnproto : Bool := false
  ccStructret : Bool := false
  deriving Repr, DecidableEq, Inhabited

def ccDefault : CallingConvention := {}

/-- CompCert's `signature`. -/
structure Signature where
  sigArgs : List XType
  sigRes : XType
  sigCc : CallingConvention
  deriving Repr, DecidableEq, Inhabited

namespace Signature

@[inline] def mk' (args : List XType) (res : XType) : Signature := ⟨args, res, ccDefault⟩
@[inline] def projArgs (s : Signature) : List Typ := s.sigArgs.map XType.toTyp
@[inline] def projRes (s : Signature) : Typ := XType.toTyp s.sigRes

end Signature

def signatureMain : Signature := Signature.mk' [] .Xint

/-- CompCert's `memory_chunk`. -/
inductive MemoryChunk where
  | Mbool
  | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned
  | Mint32 | Mint64 | Mfloat32 | Mfloat64 | Many32 | Many64
  deriving Repr, DecidableEq, Inhabited

namespace MemoryChunk

def Mptr : MemoryChunk := if Archi.ptr64 then Mint64 else Mint32

/-- CompCert's `type_of_chunk`. -/
def typeOf : MemoryChunk → Typ
  | Mbool | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned | Mint32 => .Tint
  | Mint64 => .Tlong
  | Mfloat32 => .Tsingle
  | Mfloat64 => .Tfloat
  | Many32 => .Tany32
  | Many64 => .Tany64

/-- CompCert's `xtype_of_chunk`. -/
def xtypeOf : MemoryChunk → XType
  | Mbool => .Xbool
  | Mint8signed => .Xint8signed | Mint8unsigned => .Xint8unsigned
  | Mint16signed => .Xint16signed | Mint16unsigned => .Xint16unsigned
  | Mint32 => .Xint | Mint64 => .Xlong
  | Mfloat32 => .Xsingle | Mfloat64 => .Xfloat
  | Many32 => .Xany32 | Many64 => .Xany64

/-- CompCert's `chunk_of_type`. -/
def ofTyp : Typ → MemoryChunk
  | .Tint => Mint32 | .Tfloat => Mfloat64 | .Tlong => Mint64
  | .Tsingle => Mfloat32 | .Tany32 => Many32 | .Tany64 => Many64

/-- `size_chunk` (defined in `Memdata.v`, kept here for convenience). -/
def size : MemoryChunk → Int
  | Mbool | Mint8signed | Mint8unsigned => 1
  | Mint16signed | Mint16unsigned => 2
  | Mint32 | Mfloat32 | Many32 => 4
  | Mint64 | Mfloat64 | Many64 => 8

/-- `align_chunk` (from `Memdata.v`). -/
def align : MemoryChunk → Int
  | Mbool | Mint8signed | Mint8unsigned => 1
  | Mint16signed | Mint16unsigned => 2
  | Mint32 | Mfloat32 => 4
  | Mint64 => 8
  | Mfloat64 | Many32 | Many64 => 4

end MemoryChunk

/-- CompCert's `init_data`. -/
inductive InitData where
  | Init_int8 (n : I32)
  | Init_int16 (n : I32)
  | Init_int32 (n : I32)
  | Init_int64 (n : I64)
  | Init_float32 (f : CFloat32)
  | Init_float64 (f : CFloat)
  | Init_space (n : Int)
  | Init_addrof (id : Ident) (ofs : Ptrofs)
  deriving Inhabited

namespace InitData

def size : InitData → Int
  | Init_int8 _ => 1
  | Init_int16 _ => 2
  | Init_int32 _ => 4
  | Init_int64 _ => 8
  | Init_float32 _ => 4
  | Init_float64 _ => 8
  | Init_addrof _ _ => if Archi.ptr64 then 8 else 4
  | Init_space n => max n 0

def listSize (l : List InitData) : Int := l.foldl (fun acc i => acc + i.size) 0

end InitData

/-- CompCert's `globvar V`. -/
structure Globvar (V : Type) where
  gvarInfo : V
  gvarInit : List InitData
  gvarReadonly : Bool
  gvarVolatile : Bool
  deriving Inhabited

/-- CompCert's `globdef F V`. -/
inductive Globdef (F V : Type) where
  | Gfun (f : F)
  | Gvar (v : Globvar V)

/-- CompCert's `program F V`. -/
structure Program (F V : Type) where
  progDefs : List (Ident × Globdef F V)
  progPublic : List Ident
  progMain : Ident

namespace Program

variable {F V : Type}

@[inline] def defsNames (p : Program F V) : List Ident := p.progDefs.map Prod.fst

/-- CompCert's `prog_defmap`: later definitions win. -/
def defmap (p : Program F V) : PTree (Globdef F V) :=
  p.progDefs.foldl (fun m (id, g) => m.set id g) PTree.empty

end Program

/-- CompCert's `external_function`. -/
inductive ExternalFunction where
  | EF_external (name : String) (sg : Signature)
  | EF_builtin (name : String) (sg : Signature)
  | EF_runtime (name : String) (sg : Signature)
  | EF_vload (chunk : MemoryChunk)
  | EF_vstore (chunk : MemoryChunk)
  | EF_malloc
  | EF_free
  | EF_memcpy (sz al : Int)
  | EF_annot (kind : Positive) (text : String) (targs : List Typ)
  | EF_annot_val (kind : Positive) (text : String) (targ : Typ)
  | EF_inline_asm (text : String) (sg : Signature) (clobbers : List String)
  | EF_debug (kind : Positive) (text : Ident) (targs : List Typ)
  deriving Repr, DecidableEq, Inhabited

namespace ExternalFunction

open MemoryChunk in
/-- CompCert's `ef_sig`. -/
def sig : ExternalFunction → Signature
  | EF_external _ sg => sg
  | EF_builtin _ sg => sg
  | EF_runtime _ sg => sg
  | EF_vload chunk => Signature.mk' [.Xptr] (xtypeOf chunk)
  | EF_vstore chunk => Signature.mk' [.Xptr, xtypeOf chunk] .Xvoid
  | EF_malloc => Signature.mk' [XType.Xsize_t] .Xptr
  | EF_free => Signature.mk' [.Xptr] .Xvoid
  | EF_memcpy _ _ => Signature.mk' [.Xptr, .Xptr] .Xvoid
  | EF_annot _ _ targs => Signature.mk' (targs.map XType.ofTyp) .Xvoid
  | EF_annot_val _ _ targ => Signature.mk' [XType.ofTyp targ] (XType.ofTyp targ)
  | EF_inline_asm _ sg _ => sg
  | EF_debug _ _ targs => Signature.mk' (targs.map XType.ofTyp) .Xvoid

/-- CompCert's `ef_inline`. -/
def inline : ExternalFunction → Bool
  | EF_external _ _ | EF_runtime _ _ | EF_malloc | EF_free => false
  | _ => true

/-- CompCert's `ef_reloads`. -/
def reloads : ExternalFunction → Bool
  | EF_annot _ _ _ | EF_debug _ _ _ => false
  | _ => true

end ExternalFunction

/-- CompCert's `fundef F`. -/
inductive Fundef (F : Type) where
  | Internal (f : F)
  | External (ef : ExternalFunction)

end CompCert
