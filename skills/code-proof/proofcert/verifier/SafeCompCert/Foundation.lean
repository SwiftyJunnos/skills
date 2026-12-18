/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.Csyntax
import CompCert.Cfrontend.Csem

/-!
# SafeCompCert foundation

This deliberately small module checks the boundary between the standalone
verifier package and the parent `compcertlean` package.  Subsequent verifier
modules can import migrated definitions through this boundary without editing
them.
-/

namespace SafeCompCert

/-- The source program type consumed by the verifier. -/
abbrev SourceProgram := CompCert.CsyntaxProgram

/-- The source semantic state type reused from the CompCertLean migration. -/
abbrev SourceState := CompCert.CState

end SafeCompCert

