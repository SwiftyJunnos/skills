/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcMallocMay
import SafeCompCert.LibcSpec

/-!
# The libc specification in which allocation may fail

**Trusted (definitions only).**  `withMayFail S` is the external-call specification `S` with
three entries in front (`LibcExtSpec.ofTable`, dispatch on name and signature), and
`libcMay = withMayFail LibcSpec.libc`:

| C function | entry | outcomes |
|---|---|---|
| `malloc` | `LibcMallocMay.mallocMaySpec` at `mallocSig = (sig (xlong) xptr (cc none f f))` | `EF_malloc`'s effect, or `NULL` + `oomEvent` |
| `calloc` | `LibcMallocMay.callocMaySpec` (replaces `LibcCalloc.callocSpec`) | `CallocSem` (overflow rule kept), or `NULL` + `oomEvent` |
| `realloc` | `LibcMallocMay.reallocMaySpec` (replaces `LibcRealloc.reallocSpec`) | `ReallocSem`, or `NULL` + `oomEvent`, old object intact |

Every other function (`getchar`, the output functions, the 16 other entries of
`LibcSpec.table`) has exactly its `LibcSpec.libc` semantics.  The model of a failure, and what a
statement over `libcMay` means, are explained in `LibcMallocMay`: each call may fail
independently, the failure is recorded in the trace (so `libcMay` is determinate given the
trace), a run without failure event has exactly the never-fail transitions.

`libcMay` is meant for programs extracted with `tools/scm-extract.sh --malloc-may-fail`, where
`malloc` is the ordinary external `EF_external "malloc" mallocSig`.  In a program extracted
without the option, `malloc` is the builtin `EF_malloc`, whose semantics the port fixes whatever
the specification: it never fails, even under `libcMay` (only `calloc` and `realloc` would).
Conversely, under `LibcSpec.libc` the external `malloc` of a `--malloc-may-fail` program has no
transition (a stuck call).  `LibcSpec.libc` is unchanged, and so is every statement stated
over it.
-/

namespace SafeCompCert
namespace LibcSpecMay

open CompCert
open LibcExtSpec

/-- The allocation functions that may fail. -/
def mayTable : List LibcExtSpec.FunSpec :=
  [LibcMallocMay.mallocMaySpec, LibcMallocMay.callocMaySpec, LibcMallocMay.reallocMaySpec]

/-- `S` with allocation that may fail: the may-fail `malloc`, `calloc`, `realloc` in front of
`S` (they replace `S`'s entries for these names at these signatures, if any).  For the
extensions of `LibcSpec.libc` used by some libraries (`LibcStrtod.libcStrtod`,
`LibcPrint.libcCJ`, `OpenSSL.ObjRegistry.libcReg R`), `withMayFail` of that extension. -/
def withMayFail (S : ExtSpec) : ExtSpec := ofTable mayTable S

/-- **The libc external-call specification in which allocation may fail**: the may-fail
`malloc`, `calloc`, `realloc`, then `LibcSpec.libc`. -/
def libcMay : ExtSpec := withMayFail LibcSpec.libc

end LibcSpecMay
end SafeCompCert
