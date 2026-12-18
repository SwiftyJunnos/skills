/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It was written for the port (it
translates no CompCert file).

Copyright (c) 2026 Meta Platforms, Inc. and affiliates.

This file is free software; you can redistribute it and/or modify it under the terms of the
GNU Lesser General Public License as published by the Free Software Foundation, either
version 2.1 of the License, or (at your option) any later version (compcert-port/COPYING.LGPL-2.1 of this package).
It is distributed in the hope that it will be useful, but WITHOUT ANY WARRANTY; without even the implied
warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the License for more details.
Written from 2026-09-26 to 2026-10-23 (dates of the history of this file in the development repository).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.Smallstep
import CompCert.Cfrontend.CsemRel
import CompCert.Cfrontend.ClightRel

/-!
# Whole-program semantics for C and Clight

This module packages the relational transition systems in the uniform
`Smallstep.Semantics` interface.  In particular, the two Clight semantics
differ only in their internal-function entry convention, exactly as in
CompCert's `Clight.v`.
-/

namespace CompCert

namespace Csem

/-- The nondeterministic CompCert C semantics. -/
def semantics (S : ExtSpec) (p : CsyntaxProgram) : Smallstep.Semantics where
  State := CState
  step := Step S (globalenvC p)
  initialState := InitialState p
  finalState := FinalState

@[simp] theorem semantics_state (S : ExtSpec) (p : CsyntaxProgram) :
    (semantics S p).State = CState := rfl

@[simp] theorem semantics_step (S : ExtSpec) (p : CsyntaxProgram) :
    (semantics S p).step = Step S (globalenvC p) := rfl

@[simp] theorem semantics_initialState (S : ExtSpec) (p : CsyntaxProgram) :
    (semantics S p).initialState = InitialState p := rfl

@[simp] theorem semantics_finalState (S : ExtSpec) (p : CsyntaxProgram) :
    (semantics S p).finalState = FinalState := rfl

end Csem

namespace Clight

/-- Clight semantics with parameters allocated in memory (`FunctionEntry1`). -/
def semantics1 (externalCall : ExtSpec) (p : Program) :
    Smallstep.Semantics where
  State := ClightRel.State
  step := ClightRel.Step externalCall (ClightRel.globalenv p) ClightRel.FunctionEntry1
  initialState := ClightRel.InitialState p
  finalState := ClightRel.FinalState

/-- Clight semantics with parameters bound to temporaries (`FunctionEntry2`). -/
def semantics2 (externalCall : ExtSpec) (p : Program) :
    Smallstep.Semantics where
  State := ClightRel.State
  step := ClightRel.Step externalCall (ClightRel.globalenv p) ClightRel.FunctionEntry2
  initialState := ClightRel.InitialState p
  finalState := ClightRel.FinalState

@[simp] theorem semantics1_state (externalCall : ExtSpec) (p : Program) :
    (semantics1 externalCall p).State = ClightRel.State := rfl

@[simp] theorem semantics2_state (externalCall : ExtSpec) (p : Program) :
    (semantics2 externalCall p).State = ClightRel.State := rfl

@[simp] theorem semantics1_step (externalCall : ExtSpec) (p : Program) :
    (semantics1 externalCall p).step =
      ClightRel.Step externalCall (ClightRel.globalenv p) ClightRel.FunctionEntry1 := rfl

@[simp] theorem semantics2_step (externalCall : ExtSpec) (p : Program) :
    (semantics2 externalCall p).step =
      ClightRel.Step externalCall (ClightRel.globalenv p) ClightRel.FunctionEntry2 := rfl

@[simp] theorem semantics1_initialState
    (externalCall : ExtSpec) (p : Program) :
    (semantics1 externalCall p).initialState = ClightRel.InitialState p := rfl

@[simp] theorem semantics2_initialState
    (externalCall : ExtSpec) (p : Program) :
    (semantics2 externalCall p).initialState = ClightRel.InitialState p := rfl

@[simp] theorem semantics1_finalState
    (externalCall : ExtSpec) (p : Program) :
    (semantics1 externalCall p).finalState = ClightRel.FinalState := rfl

@[simp] theorem semantics2_finalState
    (externalCall : ExtSpec) (p : Program) :
    (semantics2 externalCall p).finalState = ClightRel.FinalState := rfl

end Clight

end CompCert
