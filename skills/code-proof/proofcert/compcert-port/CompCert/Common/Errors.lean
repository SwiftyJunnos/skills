/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Errors.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Errors.v`, verbatim:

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
import CompCert.Lib.Maps

/-! # Port of `common/Errors.v` -/

namespace CompCert

/-- CompCert's `errcode`. -/
inductive Errcode where
  | MSG (s : String)
  | CTX (i : Positive)   -- an identifier, printed through the string table
  | POS (i : Positive)   -- a raw positive
  deriving Repr, Inhabited, DecidableEq

abbrev Errmsg := List Errcode

/-- CompCert's `res A`. -/
inductive Res (A : Type) where
  | OK (a : A)
  | Error (msg : Errmsg)
  deriving Repr, Inhabited

namespace Res

@[inline] def bind {A B : Type} : Res A → (A → Res B) → Res B
  | .OK a, f => f a
  | .Error m, _ => .Error m

@[inline] def map {A B : Type} (f : A → B) : Res A → Res B
  | .OK a => .OK (f a)
  | .Error m => .Error m

@[inline] def toOption {A : Type} : Res A → Option A
  | .OK a => some a
  | .Error _ => none

end Res

instance : Monad Res where
  pure := Res.OK
  bind := Res.bind
  map := Res.map

/-- CompCert's `assertion` idiom. -/
@[inline] def assertion (b : Bool) (msg : Errmsg) : Res Unit :=
  if b then .OK () else .Error msg

end CompCert
