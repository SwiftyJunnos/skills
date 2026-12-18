/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Common.Errors

/-!
# The result of a computation known to succeed (`isOK`, `getOK`)

Track `csd-specroot` (`docs/csemdirect/JOURNAL-specroot.md`). `isOK`, `getOK` and `eq_OK_getOK`,
moved verbatim from `Testing/FinalNonVacuity` (same names, same namespace
`SafeCompCert.Testing.FinalNonVacuity`, same text), so that the program modules `<Mod>Prog` written by
`tools/scm-extract.sh --prog-module` (`p := getOK _ mk_ok` over `<Mod>Src`) import only the port's
`Errors` and their `<Mod>Src`. `FinalNonVacuity`
imports this module; every use (`open SafeCompCert.Testing.FinalNonVacuity (isOK getOK …)`) is
unchanged.
-/

namespace SafeCompCert.Testing.FinalNonVacuity

open CompCert

/-! ## Helpers -/

/-- `true` iff the pass succeeded. -/
def isOK {A : Type} : Res A → Bool
  | .OK _ => true
  | .Error _ => false

/-- The result of a pass known to succeed. -/
def getOK {A : Type} : (r : Res A) → isOK r = true → A
  | .OK a, _ => a
  | .Error _, h => nomatch h

theorem eq_OK_getOK {A : Type} (r : Res A) (h : isOK r = true) : r = .OK (getOK r h) := by
  cases r with
  | OK _ => rfl
  | Error _ => nomatch h

end SafeCompCert.Testing.FinalNonVacuity
