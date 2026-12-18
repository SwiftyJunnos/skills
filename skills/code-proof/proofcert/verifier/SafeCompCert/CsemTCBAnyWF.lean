/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemTCBLibState
import SafeCompCert.VerifierWF
import SafeCompCert.CsemDirect.LocalStore.Syntax

/-!
# Trusted statements about C programs (Csem): the any-client forms over `SafeCAcceptedWF`

Part of the **trusted base**, definitions only (track `csd-b1`, M11 blocker B1; maintainer decisions
`PLAN_CSEM_DIRECT.md` §7 item 1 and M11 poll Q2 of 2026-11-08). The counterpart of
`CsemTCBAny` and `CsemTCBLibStateAny`: the same three any-client statements, over the scope premise

  `SafeCAcceptedWF p := VerifierWF.checkProgram clientFirstUnused p = [] ∧ LocalStore.checkProgram p = true`

instead of `CsemTCB.SafeCAccepted p := SafeCAccept.accepts p = true`. Its import closure does not
contain the SafeC front end (`SafeCAccept`).

The two premises compare as follows: every client accepted by the SafeC front end satisfies
`SafeCAcceptedWF` (proved in the dev-only `Testing/SafeCAcceptInclusion.lean`,
`safeCAcceptedWF_of_accepts`), so a statement over `SafeCAcceptedWF` covers at least the clients of
the same statement over `SafeCAccepted`, and implies it.

The bodies are those of the local definitions written first by track `csd-px1`
(`CsemDirect/AnyClient/TCBAny.lean`, which now re-exports these constants), and those of
`CsemTCB.CSem_fun_spec_holds_any`, `CSem_fun_safe_any` (`CsemTCBAny`) and `CSem_lib_contract_any`
(`CsemTCBLibStateAny`) with `SafeCAccepted` replaced by `SafeCAcceptedWF`. Namespace
`SafeCompCert.CsemTCBAnyWF` (the names of the any-client forms are those of `CsemTCB`, so a statement
names them qualified, e.g. `CsemTCBAnyWF.CSem_fun_spec_holds_any`).
-/

namespace SafeCompCert
namespace CsemTCBAnyWF

open CompCert
open SafeCompCert.CsemTCB

universe u

/-- The first identifier of the fresh temporaries of the well-formedness profile (`100000`, the
value of `SafeCAccept.clientFirstUnused`, restated here). -/
def clientFirstUnused : Ident := 100000

/-- **Scope premise**: the well-formedness profile `VerifierWF` reports no
diagnostic on `p` (fresh temporaries numbered from `clientFirstUnused`), and every internal function
of `p` passes the local-store check `LocalStore.checkProgram` (no run-time node `Eloc` and no
pointer literal in a function body).

Its definition is not part of what a reader must check: it occurs only as a premise of
`CSem_fun_spec_holds_any`, `CSem_fun_safe_any` and `CSem_lib_contract_any`, so it only restricts
which clients are covered, never what is stated about a covered client. Coverage of a concrete
client is decided by the kernel. -/
def SafeCAcceptedWF (p : CsyntaxProgram) : Prop :=
  VerifierWF.checkProgram clientFirstUnused p = [] ∧ CsemDirect.LocalStore.checkProgram p = true

/-- **Partial correctness of the library function named `f`, in every client** satisfying the
scope premise `SafeCAcceptedWF` and containing the library `F` (`ContainsC`):
`CSem_fun_spec_holds S p f Pre Post`. Vacuous for a client that does not satisfy the premise or does
not contain `F` (and in the cases of `CSem_fun_spec_holds`). -/
def CSem_fun_spec_holds_any (S : ExtSpec) (F : CLib) (f : String) {X : Type u}
    (Pre : Mem → List Val → X → Prop)
    (Post : X → List Val → Mem → Trace → Val → Mem → Prop) : Prop :=
  ∀ (p : CsyntaxProgram), SafeCAcceptedWF p → ContainsC p F →
    CSem_fun_spec_holds S p f Pre Post

/-- **No undefined behaviour in the calls of the library function named `f`, in every client**
satisfying the scope premise `SafeCAcceptedWF` and containing `F` (`ContainsC`):
`CSem_fun_safe S p f Pre`. Vacuous for a client that does not satisfy the premise or does not
contain `F` (and in the cases of `CSem_fun_safe`). -/
def CSem_fun_safe_any (S : ExtSpec) (F : CLib) (f : String) {X : Type u}
    (Pre : Mem → List Val → X → Prop) : Prop :=
  ∀ (p : CsyntaxProgram), SafeCAcceptedWF p → ContainsC p F →
    CSem_fun_safe S p f Pre

/-- **A library API with internal state, in every client**: `CSem_lib_contract` in every program
that satisfies the scope premise `SafeCAcceptedWF` and contains `F` (`ContainsC`); the
representation may depend on the client. -/
def CSem_lib_contract_any (S : ExtSpec) (F : CLib) {R σ : Type} (L : LawFamily R σ)
    (C : List (FunContract R)) : Prop :=
  ∀ p : CsyntaxProgram, SafeCAcceptedWF p → ContainsC p F → CSem_lib_contract S p F L C

end CsemTCBAnyWF
end SafeCompCert
