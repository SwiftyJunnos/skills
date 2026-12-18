/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`lib/Coqlib.v` of CompCert 3.17.

Original notice of CompCert 3.17 `lib/Coqlib.v`, verbatim:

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
/-
  Port of the fragment of CompCert's `lib/Coqlib.v` that the executable
  semantics needs.  Coqlib is overwhelmingly lemmas; only a handful of
  *definitions* are used by `Cexec` and its dependencies.

  Coq's `Z.div` / `Z.modulo` are FLOOR division (round towards -inf), which is
  `Int.fdiv` / `Int.fmod` in Lean, while `Z.quot` / `Z.rem` truncate towards
  zero (`Int.tdiv` / `Int.tmod`).  CompCert relies on both, so we name them
  explicitly everywhere rather than using `/` and `%`.
-/
namespace CompCert

/-- Coq `Z.div`: floor division. -/
@[inline] def zdiv (a b : Int) : Int := Int.fdiv a b
/-- Coq `Z.modulo`: floor remainder, same sign as the divisor. -/
@[inline] def zmod (a b : Int) : Int := Int.fmod a b
/-- Coq `Z.quot`: truncating division (towards zero). -/
@[inline] def zquot (a b : Int) : Int := Int.tdiv a b
/-- Coq `Z.rem`: truncating remainder, same sign as the dividend. -/
@[inline] def zrem (a b : Int) : Int := Int.tmod a b

/-- `two_power_nat n = 2^n`. -/
@[inline] def twoPowerNat (n : Nat) : Int := (2 : Int) ^ n

/-- CompCert's `align n amount`: round `n` up to the next multiple of `amount`. -/
def align (n amount : Int) : Int := zdiv (n + amount - 1) amount * amount

/-- Coq `Z.divide` as a decision, i.e. CompCert's `Zdivide_dec`. -/
@[inline] def zdivides (p n : Int) : Bool := p != 0 && zmod n p == 0

/-- CompCert's `list_nth_z`, indexing a list with a `Z`; `none` when out of range. -/
def listNthZ {A : Type} : List A → Int → Option A
  | [], _ => none
  | hd :: tl, n => if n == 0 then some hd else listNthZ tl (n - 1)

/-- CompCert's `proj_sumbool`, i.e. reflecting a decision into a `Bool`. -/
@[inline] def projSumbool (p : Prop) [Decidable p] : Bool := decide p

/-- CompCert's `option_map`. -/
@[inline] def optionMap {A B : Type} (f : A → B) : Option A → Option B
  | some a => some (f a)
  | none => none

end CompCert
