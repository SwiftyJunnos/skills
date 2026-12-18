/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Events.v`, `common/Determinism.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Events.v`, verbatim:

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

Original notice of CompCert 3.17 `common/Determinism.v`, verbatim:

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
import CompCert.Common.Memory

/-!
# Port of the executable content of `common/Events.v` and `common/Determinism.v`

`Events.v` is mostly the *relational* specification of external calls
(`external_call`, `volatile_load`, ...) plus its metatheory.  `Cexec` does not
use any of it executably: it re-implements the executable counterparts itself
and takes the truly external ones (`do_external_function`, `do_inline_assembly`)
as parameters of its `Section EXEC`.  So what we need here is just the
observable-event vocabulary, plus the `world` of `Determinism.v` that `Cexec`
threads through every step.

`world` is coinductive in Coq (`CoInductive world := World (io : ...) (vload :
...) (vstore : ...)`).  In Lean the same declaration is a strictly positive
`inductive`: `World` only ever occurs in the *codomain* of the fields.  Building
a genuinely infinite world (as `Interp.ml` does with `lazy`) is then a matter of
using `partial def`, which is what the driver does.
-/

namespace CompCert

/-- CompCert's `eventval`. -/
inductive Eventval where
  | EVint (n : I32)
  | EVlong (n : I64)
  | EVfloat (f : CFloat)
  | EVsingle (f : CFloat32)
  | EVptr_global (id : Ident) (ofs : Ptrofs)
  deriving Inhabited

/-- CompCert's `event`. -/
inductive Event where
  | Event_syscall (name : String) (args : List Eventval) (res : Eventval)
  | Event_vload (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs) (res : Eventval)
  | Event_vstore (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs) (arg : Eventval)
  | Event_annot (text : String) (args : List Eventval)
  deriving Inhabited

/-- CompCert's `trace`. -/
abbrev Trace := List Event

/-- CompCert's `E0`. -/
def E0 : Trace := []

/-- CompCert's `Eapp`. -/
@[inline] def Eapp (t1 t2 : Trace) : Trace := t1 ++ t2

/-- CompCert's `Determinism.world`.  Coinductive in Coq; here a strictly
    positive inductive, inhabited by finite worlds and, via `partial def`, by
    infinite ones. -/
inductive World where
  | World
      (io : String → List Eventval → Option (Eventval × World))
      (vload : MemoryChunk → Ident → Ptrofs → Option (Eventval × World))
      (vstore : MemoryChunk → Ident → Ptrofs → Eventval → Option World)

-- Inside `namespace World` the identifier `World` denotes the constructor, so
-- the type has to be written `CompCert.World` in these signatures.
namespace World

@[inline] def nextworldIo :
    CompCert.World → String → List Eventval → Option (Eventval × CompCert.World)
  | .World io _ _ => io

@[inline] def nextworldVload :
    CompCert.World → MemoryChunk → Ident → Ptrofs → Option (Eventval × CompCert.World)
  | .World _ vl _ => vl

@[inline] def nextworldVstore :
    CompCert.World → MemoryChunk → Ident → Ptrofs → Eventval → Option CompCert.World
  | .World _ _ vs => vs

/-- The world in which every external interaction is stuck.  Useful as a
    default and as the base case showing `World` is inhabited. -/
def stuck : CompCert.World :=
  .World (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)

instance : Inhabited CompCert.World := ⟨stuck⟩

end World

end CompCert
