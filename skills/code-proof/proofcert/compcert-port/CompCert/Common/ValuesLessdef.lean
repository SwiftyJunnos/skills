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
from 2026-09-27 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.Values

/-!
# Value approximation

CompCert's `Val.lessdef`: an undefined source value may be refined to any
target value; every defined value is related only to itself.
-/

namespace CompCert
namespace Val

inductive Lessdef : Val → Val → Prop where
  | refl (v : Val) : Lessdef v v
  | undef (v : Val) : Lessdef .Vundef v

inductive LessdefList : List Val → List Val → Prop where
  | nil : LessdefList [] []
  | cons : Lessdef v tv → LessdefList vs tvs →
      LessdefList (v :: vs) (tv :: tvs)

theorem Lessdef.trans {v₁ v₂ v₃ : Val} :
    Lessdef v₁ v₂ → Lessdef v₂ v₃ → Lessdef v₁ v₃ := by
  intro h₁ h₂
  cases h₁ with
  | refl => exact h₂
  | undef => exact .undef _

theorem Lessdef.ofEq {v₁ v₂ : Val} (h : v₁ = v₂) : Lessdef v₁ v₂ := by
  subst v₂
  exact .refl _

theorem lessdefListRefl (vs : List Val) : LessdefList vs vs := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih => exact .cons (.refl v) ih

end Val
end CompCert
