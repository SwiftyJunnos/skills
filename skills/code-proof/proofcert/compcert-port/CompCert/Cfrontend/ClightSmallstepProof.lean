/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`cfrontend/Clight.v` of CompCert 3.17.

Original notice of CompCert 3.17 `cfrontend/Clight.v`, verbatim:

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
import CompCert.Cfrontend.Semantics

/-!
# The single-event property of Clight

The only Clight rules whose trace is not definitionally empty delegate to the
external-call relation.  Consequently the same proof applies to both function
entry conventions.
-/

namespace CompCert
namespace ClightRel

/-- Every Clight step emits at most one event when external calls do. -/
theorem step_single_events {externalCall : ExtSpec}
    (hExternal : externalCall.SingleEvents) {ge : GlobalEnv}
    {functionEntry : FunctionEntry} {s t s'}
    (h : Step externalCall ge functionEntry s t s') : t.length ≤ 1 := by
  cases h <;> first
    | apply CompCert.externalCall_trace_length hExternal <;> assumption
    | simp [E0]

end ClightRel

namespace Clight

/-- `semantics1` has the single-event property. -/
theorem semantics1_single_events (externalCall : ExtSpec)
    (hExternal : externalCall.SingleEvents) (p : Program) :
    Smallstep.SingleEvents (semantics1 externalCall p) := by
  intro s t s' h
  exact ClightRel.step_single_events hExternal h

/-- `semantics2` has the single-event property. -/
theorem semantics2_single_events (externalCall : ExtSpec)
    (hExternal : externalCall.SingleEvents) (p : Program) :
    Smallstep.SingleEvents (semantics2 externalCall p) := by
  intro s t s' h
  exact ClightRel.step_single_events hExternal h

end Clight
end CompCert
