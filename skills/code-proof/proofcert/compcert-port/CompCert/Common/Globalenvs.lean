/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Globalenvs.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Globalenvs.v`, verbatim:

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
import CompCert.Common.Events

/-!
# Port of `common/Globalenvs.v`

The global environment maps symbol names to blocks and blocks to definitions,
and knows how to build the initial memory state from a program's
initialisation data.  The three range/injectivity proof fields of `mkgenv` are
dropped, as elsewhere.
-/

namespace CompCert

/-- CompCert's `Genv.t F V`. -/
structure Genv (F V : Type) where
  genvPublic : List Ident
  genvSymb : PTree Block
  genvDefs : PTree (Globdef F V)
  genvNext : Block

namespace Genv

variable {F V : Type}

/-! ## Lookup -/

@[inline] def findSymbol (ge : Genv F V) (id : Ident) : Option Block := ge.genvSymb.get id

def symbolAddress (ge : Genv F V) (id : Ident) (ofs : Ptrofs) : Val :=
  match findSymbol ge id with
  | some b => .Vptr b ofs
  | none => .Vundef

def publicSymbol (ge : Genv F V) (id : Ident) : Bool :=
  match findSymbol ge id with
  | none => false
  | some _ => ge.genvPublic.contains id

@[inline] def findDef (ge : Genv F V) (b : Block) : Option (Globdef F V) := ge.genvDefs.get b

def findFunctPtr (ge : Genv F V) (b : Block) : Option F :=
  match findDef ge b with | some (.Gfun f) => some f | _ => none

/-- CompCert's `Genv.find_funct`: the offset must be zero. -/
def findFunct (ge : Genv F V) (v : Val) : Option F :=
  match v with
  | .Vptr b ofs => if ofs == Ptrofs.zero then findFunctPtr ge b else none
  | _ => none

/-- CompCert's `Genv.invert_symbol`, a fold over `genv_symb` keeping the last
    matching identifier in `PTree.elements` order. -/
def invertSymbol (ge : Genv F V) (b : Block) : Option Ident :=
  ge.genvSymb.fold (fun res id b' => if b == b' then some id else res) none

def findVarInfo (ge : Genv F V) (b : Block) : Option (Globvar V) :=
  match findDef ge b with | some (.Gvar v) => some v | _ => none

def blockIsVolatile (ge : Genv F V) (b : Block) : Bool :=
  match findVarInfo ge b with
  | none => false
  | some gv => gv.gvarVolatile

/-! ## Construction -/

def addGlobal (ge : Genv F V) (idg : Ident × Globdef F V) : Genv F V :=
  { genvPublic := ge.genvPublic
    genvSymb := ge.genvSymb.set idg.1 ge.genvNext
    genvDefs := ge.genvDefs.set ge.genvNext idg.2
    genvNext := ge.genvNext + 1 }

@[inline] def addGlobals (ge : Genv F V) (gl : List (Ident × Globdef F V)) : Genv F V :=
  gl.foldl addGlobal ge

def emptyGenv (pub : List Ident) : Genv F V :=
  { genvPublic := pub, genvSymb := PTree.empty, genvDefs := PTree.empty, genvNext := 1 }

def globalenv (p : Program F V) : Genv F V :=
  addGlobals (emptyGenv p.progPublic) p.progDefs

/-! ## Initial memory -/

-- `h` is unused in the body but discharges the termination obligation.
set_option linter.unusedVariables false in
/-- CompCert's `store_zeros`, byte by byte. -/
def storeZeros (m : Mem) (b : Block) (p n : Int) : Option Mem :=
  if h : n ≤ 0 then some m
  else match Mem.store .Mint8unsigned m b p (.Vint 0) with
       | some m' => storeZeros m' b (p + 1) (n - 1)
       | none => none
termination_by n.toNat
decreasing_by omega

def storeInitData (ge : Genv F V) (m : Mem) (b : Block) (p : Int) (id : InitData) : Option Mem :=
  match id with
  | .Init_int8 n => Mem.store .Mint8unsigned m b p (.Vint n)
  | .Init_int16 n => Mem.store .Mint16unsigned m b p (.Vint n)
  | .Init_int32 n => Mem.store .Mint32 m b p (.Vint n)
  | .Init_int64 n => Mem.store .Mint64 m b p (.Vlong n)
  | .Init_float32 n => Mem.store .Mfloat32 m b p (.Vsingle n)
  | .Init_float64 n => Mem.store .Mfloat64 m b p (.Vfloat n)
  | .Init_addrof symb ofs =>
      match findSymbol ge symb with
      | none => none
      | some b' => Mem.store MemoryChunk.Mptr m b p (.Vptr b' ofs)
  | .Init_space _ => some m

def storeInitDataList (ge : Genv F V) (m : Mem) (b : Block) (p : Int) :
    List InitData → Option Mem
  | [] => some m
  | id :: idl =>
      match storeInitData ge m b p id with
      | none => none
      | some m' => storeInitDataList ge m' b (p + id.size) idl

def permGlobvar (gv : Globvar V) : Permission :=
  if gv.gvarVolatile then .Nonempty
  else if gv.gvarReadonly then .Readable
  else .Writable

def allocGlobal (ge : Genv F V) (m : Mem) (idg : Ident × Globdef F V) : Option Mem :=
  match idg.2 with
  | .Gfun _ =>
      let (m1, b) := Mem.alloc m 0 1
      Mem.dropPerm m1 b 0 1 .Nonempty
  | .Gvar v =>
      let init := v.gvarInit
      let sz := InitData.listSize init
      let (m1, b) := Mem.alloc m 0 sz
      match storeZeros m1 b 0 sz with
      | none => none
      | some m2 =>
          match storeInitDataList ge m2 b 0 init with
          | none => none
          | some m3 => Mem.dropPerm m3 b 0 sz (permGlobvar v)

def allocGlobals (ge : Genv F V) (m : Mem) : List (Ident × Globdef F V) → Option Mem
  | [] => some m
  | g :: gl =>
      match allocGlobal ge m g with
      | none => none
      | some m' => allocGlobals ge m' gl

/-- CompCert's `Genv.init_mem`. -/
def initMem (p : Program F V) : Option Mem :=
  allocGlobals (globalenv p) Mem.empty p.progDefs

end Genv

end CompCert
