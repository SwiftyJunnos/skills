/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Common.Memory
import CompCert.Common.MemoryProof
import SafeCompCert.CsemTCBMemDefs
import SafeCompCert.CsemTCBMem
import SafeCompCert.Compress.MemSpec

/-!
# `CsemWP`: the trusted memory vocabulary, re-used

The trusted per-program statements (`Testing/*Csem.lean`) use `IsInt`, `ArrayAt`, `ArrayRO`,
`Modifies` and `locRange` (`CsemTCBMemDefs`, namespace `SafeCsharpminorBigstep`), `WritableAt`
(`CsemTCBMem`, namespace `CsemTCB`), and `byteMv`, `BytesIn` (`Compress.MemSpec`).  The `WP` names
are the trusted constants themselves, not restatements (review
`csd-intmerge-review1` S2; before, this module restated them from a `#print` of the trusted
constants):

* `IsInt`, `locRange`, `byteMv`, `BytesIn`, `Modifies`: `export`s (the names denote the trusted
  constants; `unfold`/`simp` unfold the trusted definitions);
* `ArrayRO`, `ArrayAt`, `WritableAt`: reducible abbreviations of the trusted constants, so that the
  `WP` lemmas about them keep their dot notation (`ArrayAt.toRO`, `ArrayAt.lt_next`,
  `WritableAt.lt_next`, … in `WP/Array.lean`, `WP/ArrayExtra.lean`); fields, anonymous
  constructors and pattern matching go through the abbreviation.

The gated checks
(`Testing/CsemDirectCheckCommon.lean`, `CsemDirect/LibMem/WPVocab.lean`) still state the identities.
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert

export SafeCsharpminorBigstep (IsInt locRange Modifies)
export Compress.MemSpec (byteMv BytesIn)

/-- `SafeCsharpminorBigstep.ArrayRO` (`CsemTCBMemDefs`): the `int` array `l` is readable at
`(b, o)`. -/
abbrev ArrayRO : Mem → Block → Int → List Int → Prop := SafeCsharpminorBigstep.ArrayRO

/-- `SafeCsharpminorBigstep.ArrayAt` (`CsemTCBMemDefs`): the `int` array `l` is readable and
writable at `(b, o)`. -/
abbrev ArrayAt : Mem → Block → Int → List Int → Prop := SafeCsharpminorBigstep.ArrayAt

/-- `CsemTCB.WritableAt` (`CsemTCBMem`): `n` writable `int` cells at `(b, o)`, any contents. -/
abbrev WritableAt : Mem → Block → Int → Nat → Prop := CsemTCB.WritableAt

end WP
end CsemDirect
end SafeCompCert
