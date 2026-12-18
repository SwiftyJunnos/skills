/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemTCB
import SafeCompCert.CsemTCBMemDefs
import SafeCompCert.ListSegments

/-!
# Memory vocabulary of the trusted C-level statements

Part of the **trusted base**, definitions only.  The per-program
pre/postconditions of `Testing/CD<Alg>Csem.lean` describe Csem memories with a
few plain predicates on `Mem` and lists, written (for historical reasons) next
to the SafeC#minor big-step rules and now defined in `CsemTCBMemDefs.lean`
(same names); they mention no SafeC#minor notion.  This
module makes them available under `SafeCompCert.CsemTCB` (`open
SafeCompCert.CsemTCB`), so that the trusted files name only `CsemTCB`:

* `ArrayAt m b o l` (`CsemTCBMemDefs.lean`): the `int` array `l`
  is stored at block `b`, byte offset `o` — every `x ∈ l` is a 32-bit signed
  integer, cell `i` loads (`Mint32`) as `Vint (repr l[i])` and is writable;
* `ArrayRO m b o l` (same file): `ArrayAt` without writability;
* `IsInt z` (same file, not re-exported: it occurs only inside `ArrayAt` and
  `ArrayRO`, whose cells are `int`s): `-2^31 ≤ z ≤ 2^31 - 1`;
* `locRange b lo hi` (`CsemTCBMemDefs.lean`): the locations
  `(b, o)` with `lo ≤ o < hi`;
* `Modifies fp m m'` (same file): `Mem.UnchangedOn (¬ fp) m m'` — outside
  `fp`, permissions and contents of the blocks of `m` are unchanged and no
  block of `m` disappears;
* `Sorted l` (`ListSegments.lean`): `l.Pairwise (· ≤ ·)`;
* `WritableAt m b o n` (defined here): the `n` cells of 4 bytes at block `b`,
  byte offsets `o, o+4, …`, are writable — nothing is assumed about their
  contents (write-only / work buffers).

The program `p` of a trusted statement is the generated
`Testing.CD<Alg>.p := getOK (makeProgram types defs pub mainId) mk_ok`
(`Testing.FinalNonVacuity.getOK`, `CompCert`'s `makeProgram` on the exporter's
data of `Testing.CD<Alg>Src`; `mk_ok` is a kernel-checked `decide`).
`tests/calldag/TcbProvenance.lean` checks mechanically that the trusted files
mention nothing else (allowlist there).
-/

namespace SafeCompCert
namespace CsemTCB

open CompCert

export SafeCsharpminorBigstep (ArrayAt ArrayRO locRange Modifies)
export ListSegments (Sorted)

/-- The `n` `int` cells at block `b`, byte offset `o`, are writable (contents arbitrary). -/
def WritableAt (m : Mem) (b : Block) (o : Int) (n : Nat) : Prop :=
  ∀ i : Nat, i < n → Mem.validAccess m .Mint32 b (o + 4 * i) .Writable = true

end CsemTCB
end SafeCompCert
