/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemTCB
import SafeCompCert.CsemTCBAnyWF

/-!
# Returning calls (trusted vocabulary of the termination-on-the-precondition statements)

Part of the **trusted base** (`docs/TOOLCHAIN.md`, "Trusted base"), definitions only.  Track
WITNESS, decision D2 of the maintainer (`docs/WITNESS_DESIGN.md` §8.1, `docs/witness/JOURNAL.md`).

**Restored on the Csem-direct branch** (track cdp-stmt, maintainer approval of 2026-11-10, journal
`docs/csemdirect/JOURNAL-cdp-stmt.md`): the text of `main` @ `132b11c1` with one change, the M11
change of every any-client form: the scope premise of `CSem_fun_returns_any` is
`CsemTCBAnyWF.SafeCAcceptedWF` instead of `SafeCAccepted`, as for
`CsemTCBAnyWF.CSem_fun_spec_holds_any` / `CSem_fun_safe_any`.

The specifications of the verifier are partial correctness: `CSem_fun_spec_holds` and
`CSem_fun_safe` say nothing about calls that do not return, so a function that diverges (safely,
without touching memory) on some of its inputs satisfies them there.  `CSem_fun_returns S p f Pre`
is a **non-vacuity statement**, not a specification: **every reachable call of the function named
`f` satisfying `Pre` has a returning run (may-termination)** — some Csem run of the call reaches
its own return
(`CsemTCB.CSem_call_returns`, the notion of `CSem_fun_pre_reached`).  It is *may*-termination:
the runs in other evaluation orders are not constrained (with `CSem_fun_safe` none of them is
stuck, but one might diverge).

Its use is checked (`#returns_check`, `Testing/ReturnsCheck.lean`, run by
`tests/calldag/check_tcb.sh` and by the per-project provenance instances):

* `CSem_fun_returns` / `CSem_fun_returns_any` statements live in trusted per-project modules
  `<Proj>Returns` (separate from the partial-correctness statements), each literally of the form
  `CSem_fun_returns S p "<f>" Pre` (resp. `CSem_fun_returns_any S F "<f>" Pre`) and paired with a
  trusted `CSem_fun_safe S p "<f>" Pre` (resp. `CSem_fun_safe_any S F "<f>" Pre`) with
  syntactically the same arguments;
* they are **never used as a premise**: no other constant of a trusted module mentions them, so no
  partial-correctness statement depends on a termination claim.
-/

namespace SafeCompCert
namespace CsemTCB

open CompCert
open CompCert.Smallstep

universe u

/-- **Every reachable call of the function named `f` satisfying `Pre` has a returning run
(may-termination).**  The function
named `f` (the global of `p` with the identifier `NameIdent.ofString f`) is a function definition
`fd` at block `b`; for every call state `Callstate fd args k m` reachable from an initial state of
`p` and every logical variable `x` with `Pre m args x`, the call has a Csem run to its own return
(`CSem_call_returns`: trace `t`, result `v`, final memory `m'`).  Holds vacuously if no reachable
call satisfies `Pre` (non-vacuity is `CSem_fun_pre_reached`). -/
def CSem_fun_returns (S : ExtSpec) (p : CsyntaxProgram) (f : String) {X : Type u}
    (Pre : Mem → List Val → X → Prop) : Prop :=
  ∀ (b : Block) (fd : CFundefC),
    Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd →
    ∀ (s₀ : CState) (t₀ : Trace) (k : Cont) (m : Mem) (args : List Val) (x : X),
      CompCert.InitialState p s₀ →
      Star (CompCert.Step S (globalenvC p)) s₀ t₀ (.Callstate fd args k m) →
      Pre m args x →
      ∃ (t : Trace) (v : Val) (m' : Mem), CSem_call_returns S p fd args k m t v m'

/-- **`CSem_fun_returns` in every client**: for every client program `p` satisfying the scope
premise `CsemTCBAnyWF.SafeCAcceptedWF` (premise only; M11 change, see the module header) that
contains the library `F` verbatim (`ContainsC`). -/
def CSem_fun_returns_any (S : ExtSpec) (F : CLib) (f : String) {X : Type u}
    (Pre : Mem → List Val → X → Prop) : Prop :=
  ∀ (p : CsyntaxProgram), CsemTCBAnyWF.SafeCAcceptedWF p → ContainsC p F →
    CSem_fun_returns S p f Pre

end CsemTCB
end SafeCompCert
