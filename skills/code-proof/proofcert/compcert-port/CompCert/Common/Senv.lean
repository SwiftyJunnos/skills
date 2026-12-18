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
from 2026-09-26 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.Globalenvs

/-!
# Symbol environments

CompCert's relational semantics of external calls depends only on the symbol
view of a global environment, not on the type of its internal functions.  This
module provides that common view.  Keeping it separate from `Genv` lets
languages with different function types (in particular Csyntax and Clight)
share one external-call relation.

Unlike Coq's `Senv.t`, this structure contains only computational data.  The
well-formedness properties carried by the Coq record remain propositions about
environments, consistently with this port's treatment of `Genv`.
-/

namespace CompCert

/-- The five observable operations of CompCert's `Globalenvs.Senv.t`. -/
structure Senv where
  findSymbol : Ident → Option Block
  publicSymbol : Ident → Bool
  invertSymbol : Block → Option Ident
  blockIsVolatile : Block → Bool
  nextBlock : Block

namespace Genv

/-- Forget function and variable definitions, retaining only their symbol
    environment.  This is CompCert's `Genv.to_senv`. -/
@[inline] def toSenv (ge : Genv F V) : Senv where
  findSymbol := findSymbol ge
  publicSymbol := publicSymbol ge
  invertSymbol := invertSymbol ge
  blockIsVolatile := blockIsVolatile ge
  nextBlock := ge.genvNext

@[simp] theorem toSenv_findSymbol (ge : Genv F V) (id : Ident) :
    (toSenv ge).findSymbol id = findSymbol ge id := rfl

@[simp] theorem toSenv_publicSymbol (ge : Genv F V) (id : Ident) :
    (toSenv ge).publicSymbol id = publicSymbol ge id := rfl

@[simp] theorem toSenv_invertSymbol (ge : Genv F V) (b : Block) :
    (toSenv ge).invertSymbol b = invertSymbol ge b := rfl

@[simp] theorem toSenv_blockIsVolatile (ge : Genv F V) (b : Block) :
    (toSenv ge).blockIsVolatile b = blockIsVolatile ge b := rfl

@[simp] theorem toSenv_nextBlock (ge : Genv F V) :
    (toSenv ge).nextBlock = ge.genvNext := rfl

end Genv

/-- As in CompCert, every global environment can be used where only its
    symbol environment is observed. -/
instance (F V : Type) : CoeTC (Genv F V) Senv where
  coe := Genv.toSenv

end CompCert
