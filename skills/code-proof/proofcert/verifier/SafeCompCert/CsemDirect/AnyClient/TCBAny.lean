/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemTCBAnyWF

/-!
# Any-client statements over the approved scope premise (re-export of the trusted forms)

Track `csd-px1` (M10 prerequisite PX1, `docs/csemdirect/MIGRATION_MINIZ_CJSON.md` §4.3 and §5.2;
journal `docs/csemdirect/JOURNAL-px1.md`) wrote the any-client forms of the Csem-direct stack here as local
definitions; track `csd-b1` (M11 blocker B1, journal `docs/csemdirect/JOURNAL-b1.md`) moved them,
with the same bodies, to the trusted definitions-only module `CsemTCBAnyWF` (maintainer decisions
`PLAN_CSEM_DIRECT.md` §7 item 1 and M11 poll Q2). This module now **re-exports** the trusted
constants under their former names in the namespace `SafeCompCert.CsemDirect.AnyClient.TCB`
(`export`: each local name is an alias of the trusted constant, so every theorem of the stack stated
with `TCB.CSem_fun_spec_holds_any`, `TCB.CSem_fun_safe_any`, `TCB.CSem_lib_contract_any` or
`TCB.SafeCAcceptedWF` has the trusted constant in its type, with no proof change):

* `clientFirstUnused`, `SafeCAcceptedWF p := VerifierWF.checkProgram clientFirstUnused p = [] ∧
  LocalStore.checkProgram p = true` (the first conjunct is literally `VerifierWF.Wf clientFirstUnused
  p`);
* `CSem_fun_spec_holds_any`, `CSem_fun_safe_any`, `CSem_lib_contract_any`: the bodies of the trusted
  `CsemTCB.CSem_fun_spec_holds_any`, `CSem_fun_safe_any`, `CSem_lib_contract_any` with
  `SafeCAccepted` replaced by `SafeCAcceptedWF`.

It also holds what a definitions-only trusted module may not: the `Decidable` instance of the
premise (used by `decide +kernel` on concrete clients) and the two projections
`SafeCAcceptedWF.wf`, `SafeCAcceptedWF.check` (declared in the trusted constant's namespace,
`SafeCompCert.CsemTCBAnyWF.SafeCAcceptedWF`, so that the dot notation `h.wf`, `h.check` of the
proofs resolves on the trusted head). Guards: `Testing/CsemDirectAnyClientCheck.lean` (the aliases
resolve to the trusted constants, `Expr ==` and binders pinned).
-/

namespace SafeCompCert
namespace CsemDirect
namespace AnyClient
namespace TCB

export SafeCompCert.CsemTCBAnyWF (clientFirstUnused SafeCAcceptedWF CSem_fun_spec_holds_any
  CSem_fun_safe_any CSem_lib_contract_any)

end TCB
end AnyClient
end CsemDirect

namespace CsemTCBAnyWF

open CompCert

instance (p : CsyntaxProgram) : Decidable (SafeCAcceptedWF p) :=
  inferInstanceAs (Decidable (VerifierWF.Wf clientFirstUnused p ∧
    CsemDirect.LocalStore.checkProgram p = true))

/-- The well-formedness half of the premise. -/
theorem SafeCAcceptedWF.wf {p : CsyntaxProgram} (h : SafeCAcceptedWF p) :
    VerifierWF.Wf clientFirstUnused p := h.1

/-- The local-store half of the premise. -/
theorem SafeCAcceptedWF.check {p : CsyntaxProgram} (h : SafeCAcceptedWF p) :
    CsemDirect.LocalStore.checkProgram p = true := h.2

end CsemTCBAnyWF
end SafeCompCert
