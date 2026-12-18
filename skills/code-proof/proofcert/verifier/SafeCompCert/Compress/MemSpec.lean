/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Common.Memory
import SafeCompCert.CsemTCB

/-!
# Byte buffers in CompCert memories (definitions only, trusted)

Plain predicates on CompCert memories shared by the trusted C-level statements of the
compression libraries (LZ4: `Testing/LZ4DecMemSpec`, which re-exports them; FastLZ):

* `byteMv c`: the memory value of an initialized byte `c`;
* `BytesIn m b o l`: the bytes `l` are stored (initialized) at block `b`, offset `o`;
* `WritableBytes m b o n`: the `n` bytes at `b`, `o` are writable (contents arbitrary);
* `Sep b₁ o₁ n₁ b₂ o₂ n₂`: the two byte ranges do not overlap.

Moved verbatim from `LZ4DecMemSpec` (same bodies). Definitions only: no theorem in this file.
-/

namespace SafeCompCert.Compress.MemSpec

open CompCert SafeCompCert CsemTCB

/-- The memory value of the initialized byte `c`. -/
def byteMv (c : UInt8) : Memval := .Byte (Wrd.repr 8 c.toNat)

/-- The bytes `l` are stored at block `b`, offset `o`. -/
def BytesIn (m : Mem) (b : Block) (o : Int) (l : List UInt8) : Prop :=
  Mem.loadbytes m b o l.length = some (l.map byteMv)

/-- The `n` bytes at block `b`, offset `o`, are writable. -/
def WritableBytes (m : Mem) (b : Block) (o : Int) (n : Nat) : Prop :=
  Mem.rangePerm m b o (o + n) .Cur .Writable = true

/-- The byte ranges `[o₁, o₁ + n₁)` of block `b₁` and `[o₂, o₂ + n₂)` of block `b₂` are
    disjoint. -/
def Sep (b₁ : Block) (o₁ : Int) (n₁ : Nat) (b₂ : Block) (o₂ : Int) (n₂ : Nat) : Prop :=
  b₁ ≠ b₂ ∨ o₁ + n₁ ≤ o₂ ∨ o₂ + n₂ ≤ o₁

end SafeCompCert.Compress.MemSpec
