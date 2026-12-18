/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcCalloc

/-!
# Allocation that may fail: `malloc`, `calloc`, `realloc` with an out-of-memory outcome

**Trusted (definitions only).**  The entries of the parallel external-call specification
`LibcSpecMay.libcMay` (track malloc-mayfail, `docs/malloc-mayfail/JOURNAL.md`).

## Where `malloc` comes from

CompCert's elaborator maps every external declaration named `malloc` to the builtin
`EF_malloc`, by name (`C2C.convertFundecl`), and the port fixes its semantics to
`ExtcallMallocSem` whatever the external-call specification: a fresh block `[-8, n)` with the
size `n` stored at offset `-8`, the result `Vptr b 0`, no event, and **no failure** (any size up
to `2^64 - 1` succeeds).  With the exporter option `-malloc-may-fail` (`tools/scm-extract.sh
--malloc-may-fail`), the declaration of `malloc` is printed instead as the ordinary external
function `EF_external "malloc" sg`, with the signature `sg` the elaborator gives every other
external declaration; for `void *malloc(size_t)` on x86-64 it is
`(sig (xlong) xptr (cc none f f))` (`mallocSig`).  Its semantics then comes from the
specification: `mallocMaySpec` below.  `free` stays the builtin `EF_free`; `calloc` and `realloc`
are already ordinary externals (`LibcCalloc`, `LibcRealloc`), given may-fail entries here.

## The model

`MayFail name sizes sem` is the semantics `sem` of an allocation function that never fails,
plus one outcome:

* `ok`: every transition of `sem`, unchanged (same result, same memory, same trace: no event
  for the three functions here).  A successful `malloc` is therefore exactly the builtin
  `EF_malloc` (same block, same size header), so `free` (`EF_free`) and `realloc` accept its
  result and every proof about blocks allocated by `EF_malloc` applies;
* `oom` (out of memory): wherever `sem` would return a pointer (`Vptr b o`), the call may
  instead return the null pointer, with the memory **unchanged**, and one event
  `oomEvent name sizes = Event_syscall name [EVlong n, ...] (EVint 0)` recording the failure and
  the `size_t` arguments of the call.

What this means:

* **every call may fail, independently** of the earlier calls, of the size, and of the memory
  in use: this over-approximates real out-of-memory conditions (a statement proved for every
  outcome holds for every pattern of failures a real allocator can produce, and for more),
  except for `realloc(p, 0)` (next-to-last point below);
* the outcome is recorded in the trace, as an input is for `getchar`: the specification is not
  exactly determinate (the same call may succeed or fail) but it is **determinate given the
  trace** (`SemTraceDeterminate`), which the SCM → Csem transfer theorems need; a run in which
  no `oomEvent` occurs has exactly the transitions and the trace of the never-fail model;
* a success remains possible for **every** size: `malloc(SIZE_MAX)` may still return a fresh
  block in the model (also an over-approximation; the memory model has no bound);
* the domain is unchanged: a call is stuck (undefined) exactly when it is stuck in the never-fail
  semantics.  In particular `realloc` with a pointer it does not accept has no transition, not
  even the failure, so the safety statements still detect it;
* `calloc` keeps its overflow rule (`LibcCalloc.CallocSem.overflow`): when `nmemb * size` does
  not fit in a `size_t` it returns the null pointer deterministically and without event (that is
  not an out-of-memory failure, and `sem` returns no pointer there, so no `oom` transition
  exists either);
* `realloc`'s failure leaves the old object intact (C11 7.22.3.5p4: "If memory for the new
  object cannot be allocated, the old object is not deallocated and its value is unchanged"),
  which is "memory unchanged"; `realloc(NULL, n)` fails like `malloc(n)`;
* **caveat, `realloc(p, 0)`**: the never-fail `realloc` treats size `0` like any size (frees `p`,
  returns a fresh block of size `0`; `LibcRealloc`, "Choices"), so here `realloc(p, 0)` either
  does that or fails with `p` intact.  glibc instead frees `p` and returns `NULL` (no
  out-of-memory condition); C17 leaves it implementation-defined whether the old object is freed
  and C23 makes the call undefined.  That glibc outcome is in neither branch: the idiom
  `q = realloc(p, n); if (!q) free(p);` is proved safe under this model for `n = 0` but frees `p`
  twice on glibc.  A statement about a program that may call `realloc` with size `0` does not
  cover glibc's behaviour there;
* the stack is still unbounded (function entry allocates with the total `Mem.alloc`), as in
  CompCert.

`sizes vargs` lists the `size_t` arguments recorded in the event: `[n]` for `malloc(n)` and
`realloc(p, n)` (the pointer `p` cannot appear in an event: event values hold no heap pointer),
`[nmemb, size]` for `calloc`.
-/

namespace SafeCompCert
namespace LibcMallocMay

open CompCert
open LibcExtSpec

/-- The event of an allocation call that failed for lack of memory: the C name of the function,
its `size_t` arguments, and the result `0` (a null pointer). -/
def oomEvent (name : String) (sizes : List I64) : Event :=
  .Event_syscall name (sizes.map .EVlong) (.EVint (Wrd.repr 32 0))

/-- **An allocation function that may fail.**  `sem` is the never-fail semantics; the C name
`name` and the `size_t` arguments `sizes vargs` are recorded in the failure event. -/
inductive MayFail (name : String) (sizes : List Val → List I64) (sem : ExtcallSem) (ge : Senv) :
    List Val → Mem → Trace → Val → Mem → Prop where
  /-- Every transition of the never-fail semantics, unchanged. -/
  | ok (vargs : List Val) (m : Mem) (t : Trace) (v : Val) (m' : Mem) :
      sem ge vargs m t v m' → MayFail name sizes sem ge vargs m t v m'
  /-- Out of memory: where `sem` returns a pointer, the null pointer instead, memory unchanged,
  and the failure event. -/
  | oom (vargs : List Val) (m : Mem) (b : Block) (o : Ptrofs) (m' : Mem) :
      sem ge vargs m E0 (.Vptr b o) m' →
      MayFail name sizes sem ge vargs m [oomEvent name (sizes vargs)] Val.Vnullptr m

/-- The CompCert signature of `void *malloc(size_t)` on x86-64, as produced by the exporter with
`-malloc-may-fail`: `(sig (xlong) xptr (cc none f f))`. -/
def mallocSig : Signature := ⟨[.Xlong], .Xptr, ccDefault⟩

/-- The `size_t` argument of `malloc(n)`. -/
def mallocSizes : List Val → List I64
  | [.Vlong n] => [n]
  | _ => []

/-- The `size_t` arguments of `calloc(nmemb, size)`. -/
def callocSizes : List Val → List I64
  | [.Vlong nm, .Vlong sz] => [nm, sz]
  | _ => []

/-- The `size_t` argument of `realloc(p, n)`. -/
def reallocSizes : List Val → List I64
  | [_, .Vlong n] => [n]
  | _ => []

/-- `malloc` that may fail: the builtin's semantics `ExtcallMallocSem`, or out of memory. -/
def MallocMaySem : ExtcallSem := MayFail "malloc" mallocSizes ExtcallMallocSem

/-- `calloc` that may fail: `LibcCalloc.CallocSem`, or out of memory when it would allocate. -/
def CallocMaySem : ExtcallSem := MayFail "calloc" callocSizes LibcCalloc.CallocSem

/-- `realloc` that may fail: `LibcRealloc.ReallocSem`, or out of memory (old object intact). -/
def ReallocMaySem : ExtcallSem := MayFail "realloc" reallocSizes LibcRealloc.ReallocSem

/-- The table entry of `malloc` (the ordinary external of `-malloc-may-fail`). -/
def mallocMaySpec : FunSpec := ⟨"malloc", mallocSig, MallocMaySem⟩

/-- The table entry of `calloc`, at the signature of `LibcCalloc.callocSpec`. -/
def callocMaySpec : FunSpec := ⟨"calloc", LibcCalloc.callocSig, CallocMaySem⟩

/-- The table entry of `realloc`, at the signature of `LibcRealloc.reallocSpec`. -/
def reallocMaySpec : FunSpec := ⟨"realloc", LibcRealloc.reallocSig, ReallocMaySem⟩

end LibcMallocMay
end SafeCompCert
