/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Common.MemoryProof

/-!
# Memory vocabulary of the trusted C-level statements: the definitions

Not trusted by itself; its constants are allowed when reached by the provenance checks
(`baseAllowedConsts` of the generic provenance checker) and re-exported under `SafeCompCert.CsemTCB`
by the trusted `CsemTCBMem`.  It imports only the CompCert port's `Common` modules.

These definitions were written next to the SafeC#minor big-step rules
(`SafeCsharpminorBigstepArray.lean`: `IsInt`, `ArrayAt`, `ArrayRO`;
`SafeCsharpminorBigstepFrame.lean`: `locRange`, `Modifies`); they mention no SafeC#minor notion
and are moved here verbatim (plan `docs/PLAN_CSEM_DIRECT.md` M1), in the
same namespace `SafeCompCert.SafeCsharpminorBigstep`, so that every constant keeps its fully
qualified name and every proof using them is unchanged.  The lemmas about them stay in those two
modules, which import this one.

On 2026-11-05 (maintainer decision; track `csd-intmerge`) the `Decidable (IsInt z)` instance,
`ArrayRO` and `ArrayAt` were rewritten from their meaning, with the same names and the same
structure fields; `Testing/CsemTCBMemDefsEquivCheck.lean` proves them equivalent to a copy of the
moved text (`docs/toolchain/TRUSTED_BASE.md`, T1).
-/

namespace SafeCompCert.SafeCsharpminorBigstep

open CompCert

/-- `z` is a value of the C type `int`. -/
def IsInt (z : Int) : Prop := -2147483648 ≤ z ∧ z ≤ 2147483647

/-- `IsInt z` is decided by testing its two bounds, the lower one first. -/
instance (z : Int) : Decidable (IsInt z) :=
  if hlo : -2147483648 ≤ z then
    if hhi : z ≤ 2147483647 then .isTrue ⟨hlo, hhi⟩ else .isFalse fun h => hhi h.2
  else .isFalse fun h => hlo h.1

/-- Readable `int` array: block `b` holds the list `l` from byte offset `o` on, element `i` in
    the 4-byte cell at `o + 4 * i`.  Every element is an `int`, and a 32-bit load of cell `i`
    returns `Vint` of element `i`.  Nothing is said about writes (`ArrayAt` below adds them,
    `ArrayAt.toRO` forgets them); used for `static const` globals. -/
structure ArrayRO (m : Mem) (b : Block) (o : Int) (l : List Int) : Prop where
  /-- the elements are `int` values -/
  ints : ∀ x, x ∈ l → IsInt x
  /-- cell `i` reads back as element `i` -/
  load : ∀ i : Nat, ∀ h : i < l.length,
    Mem.load MemoryChunk.Mint32 m b (o + 4 * (i : Int)) = some (Val.Vint (Wrd.repr 32 l[i]))

/-- Writable `int` array: what `ArrayRO m b o l` says (the elements are `int` values, cell `i` at
    byte offset `o + 4 * i` of block `b` reads back as element `i`), and moreover a 32-bit store
    to every cell is permitted. -/
structure ArrayAt (m : Mem) (b : Block) (o : Int) (l : List Int) : Prop where
  /-- the elements are `int` values -/
  ints : ∀ x, x ∈ l → IsInt x
  /-- cell `i` reads back as element `i` -/
  load : ∀ i : Nat, ∀ h : i < l.length,
    Mem.load MemoryChunk.Mint32 m b (o + 4 * (i : Int)) = some (Val.Vint (Wrd.repr 32 l[i]))
  /-- every cell may be written by a 32-bit store -/
  writable : ∀ i : Nat, i < l.length →
    Mem.validAccess m MemoryChunk.Mint32 b (o + 4 * (i : Int)) Permission.Writable = true

/-- The bytes `[lo, hi)` of block `b`. -/
def locRange (b : Block) (lo hi : Int) : Mem.LocPred :=
  fun b' o => b' = b ∧ lo ≤ o ∧ o < hi

/-- `m'` is `m` with only the footprint `fp` changed (CompCert's
    `Mem.unchanged_on` of the complement of `fp`): outside `fp`, the
    permissions and contents of the blocks valid in `m` are unchanged, and no
    valid block disappears.  Inside `fp` anything may change (contents and
    permissions), and blocks allocated by the run are unconstrained: a run may
    allocate and free local variables or call `malloc`/`free`. -/
structure Modifies (fp : Mem.LocPred) (m m' : Mem) : Prop where
  unchanged : Mem.UnchangedOn (fun b o => ¬ fp b o) m m'

end SafeCompCert.SafeCsharpminorBigstep
