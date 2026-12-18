/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcStrlen
import SafeCompCert.LibcMemcpy
import SafeCompCert.LibcRealloc
import SafeCompCert.LibcMemset
import SafeCompCert.LibcMemmove
import SafeCompCert.LibcMemcmp
import SafeCompCert.LibcCalloc
import SafeCompCert.LibcStrchr
import SafeCompCert.LibcStrncmp
import SafeCompCert.LibcMemchr
import SafeCompCert.LibcStrcspn
import SafeCompCert.LibcStrcmp
import SafeCompCert.LibcCtype
import SafeCompCert.LibcByteOrder
import SafeCompCert.LibcPuts
import SafeCompCert.LibcPutchar
import SafeCompCert.LibcPrintf
import SafeCompCert.LibcGetchar

/-!
# A libc external-call specification for the headline theorem

`libc` dispatches the external functions specified so far
(`LibcStrlen.strlenSpec`, `LibcMemcpy.memcpySpec`, `LibcRealloc.reallocSpec`,
`LibcMemset.memsetSpec`, `LibcMemmove.memmoveSpec`, `LibcMemcmp.memcmpSpec`,
`LibcCalloc.callocSpec`, `LibcStrchr.strchrSpec`, `LibcStrncmp.strncmpSpec`,
`LibcMemchr.memchrSpec`, `LibcStrcspn.strcspnSpec`, `LibcStrcmp.strcmpSpec`,
`LibcCtype.tolowerSpec`, `LibcCtype.toupperSpec`, `LibcByteOrder.ntohlSpec`,
`LibcByteOrder.ntohsSpec`, `LibcByteOrder.htonlSpec`, `LibcByteOrder.htonsSpec`)
by name and signature (`LibcExtSpec.ofTable`), then the output functions:
`puts` and `putchar` (`LibcPuts.putsSpec`, `LibcPutchar.putcharSpec`, exact
signatures) and `printf` (`LibcPrintf.printfFam`, a family of signatures),
and the input function `getchar` (`LibcGetchar.getcharSpec`, exact
signature); every other external function has no transition.  `malloc` and
`free` need no entry: the frontend maps them to `EF_malloc` / `EF_free`,
whose semantics is fixed by the port (`realloc` and `calloc` are defined in
terms of these builtins).

| C function | entry | event | determinacy |
|---|---|---|---|
| the 18 functions of `table` | `table` (exact signature) | none | exact |
| `puts`, `putchar` | `ioTable` (exact signature) | `"stdout"` (bytes written) | exact |
| `printf` | `families` (signatures of the promoted arguments) | `"stdout"` | exact |
| `getchar` | `inputTable` (exact signature) | `"getchar"` (value read; a byte may follow `EOF`, see `LibcGetchar`) | given the trace |

`EOF` is not sticky in `getchar`'s specification: a byte may be read after
`EOF`, a deliberate over-approximation of C11 7.21.7.1p3 / glibc ≥ 2.28
(sticky end-of-file indicator) that makes `CSem_safe libc p` a stronger
statement (`LibcGetchar`).

`libc = ofTable inputTable libcNoInput`: `libcNoInput` is the libc without
`getchar` (exactly determinate), `libc` adds `getchar` in front.

* `libc_unaffected`: on every name other than `puts`, `putchar`, `printf`
  and `getchar`, `libc` is the 18-entry table `ofTableStrict table`;
  `libc_eq_noInput`: off `getchar` at its signature, `libc` is
  `libcNoInput`;
* `libc_hypotheses`: `libc` satisfies `Properties`, `SingleEvents` and
  determinacy given the trace (`ExtSpecTraceDeterminate`), the hypotheses of
  the safe direction `SafeCompCertMain.csemSafe_of_safeCsharpminorSafe`;
  `libc_not_determinate`: it is not exactly determinate (`getchar`);
* `libcNoInput_hypotheses`: `libcNoInput` satisfies the three hypotheses of
  the iff theorem (exact-trace determinacy);
* `libc_headline`: the safe direction instantiated on `libc`;
  `libcNoInput_headline`: the iff theorem instantiated on `libcNoInput` (both in the non-trusted
  module `LibcHeadline`, same names: this module does not import the SafeC#minor pipeline).
-/

namespace SafeCompCert
namespace LibcSpec

open CompCert
open LibcExtSpec

/-- The table of specified libc functions. -/
def table : List FunSpec :=
  [LibcStrlen.strlenSpec, LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec,
    LibcMemset.memsetSpec, LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec,
    LibcCalloc.callocSpec, LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec,
    LibcMemchr.memchrSpec, LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec,
    LibcCtype.tolowerSpec, LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec,
    LibcByteOrder.ntohsSpec, LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]

theorem table_props : ∀ e ∈ table, FunPropsDet e.sem e.sig := by
  intro e he
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact LibcStrlen.strlenSem_props
  · exact LibcMemcpy.memcpySem_props
  · exact LibcRealloc.reallocSem_props
  · exact LibcMemset.memsetSem_props
  · exact LibcMemmove.memmoveSem_props
  · exact LibcMemcmp.memcmpSem_props
  · exact LibcCalloc.callocSem_props
  · exact LibcStrchr.strchrSem_props
  · exact LibcStrncmp.strncmpSem_props
  · exact LibcMemchr.memchrSem_props
  · exact LibcStrcspn.strcspnSem_props
  · exact LibcStrcmp.strcmpSem_props
  · exact LibcCtype.tolowerSem_props
  · exact LibcCtype.toupperSem_props
  · exact LibcByteOrder.ntohlSem_props
  · exact LibcByteOrder.ntohsSem_props
  · exact LibcByteOrder.ntohlSem_props
  · exact LibcByteOrder.ntohsSem_props

/-- The output functions with an exact signature. -/
def ioTable : List FunSpec := [LibcPuts.putsSpec, LibcPutchar.putcharSpec]

/-- The output functions with a family of signatures. -/
def families : List FamSpec := [LibcPrintf.printfFam]

theorem ioTable_props : ∀ e ∈ ioTable, FunPropsDet e.sem e.sig := by
  intro e he
  simp only [ioTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact LibcPuts.putsSem_props
  · exact LibcPutchar.putcharSem_props

theorem families_props : ∀ e ∈ families, FamPropsDet e := by
  intro e he
  simp only [families, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact LibcPrintf.printfFam_props

/-- The output part: `puts` and `putchar`, then the `printf` family, then no
transition. -/
def ioLibc : ExtSpec := ofTableFamStrict ioTable families

/-- The libc without input: the 18 entries of `table` first, then the output
functions. -/
def libcNoInput : ExtSpec := ofTable table ioLibc

/-- The input functions. -/
def inputTable : List FunSpec := [LibcGetchar.getcharSpec]

theorem inputTable_props : ∀ e ∈ inputTable, FunProps e.sem e.sig := by
  intro e he
  simp only [inputTable, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact LibcGetchar.getcharSem_props

/-- **The libc external-call specification**: `getchar`, then `libcNoInput`
(the 18 entries of `table`, then the output functions). -/
def libc : ExtSpec := ofTable inputTable libcNoInput

theorem libcNoInput_hypothesesDet : HypothesesDet libcNoInput :=
  ofTable_hypothesesDet table_props (ofTableFamStrict_hypothesesDet ioTable_props families_props)

/-- `libcNoInput` satisfies the three hypotheses of the iff theorem
(exact-trace determinacy). -/
theorem libcNoInput_hypotheses : libcNoInput.Properties ∧ libcNoInput.SingleEvents ∧
    ExternalDeterminacy.ExtSpecDeterminate libcNoInput :=
  libcNoInput_hypothesesDet

/-- **`libc` satisfies the hypotheses of the safe direction** (`Properties`,
determinacy given the trace) and `SingleEvents`. -/
theorem libc_hypotheses : libc.Properties ∧ libc.SingleEvents ∧
    ExternalDeterminacy.ExtSpecTraceDeterminate libc :=
  ofTable_hypotheses inputTable_props libcNoInput_hypothesesDet.toHypotheses

/-- Off `getchar` at its exporter signature, `libc` is `libcNoInput`. -/
theorem libc_eq_noInput {name : String} {sg : Signature}
    (h : ¬ (name = "getchar" ∧ sg = LibcGetchar.getcharSig)) :
    libc.externalFunctionsSem name sg = libcNoInput.externalFunctionsSem name sg := by
  have hn : lookup inputTable name sg = none := by
    cases hl : lookup inputTable name sg with
    | none => rfl
    | some e =>
        obtain ⟨he, hn, hs⟩ := lookup_spec hl
        simp only [inputTable, List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact absurd ⟨hn.symm, hs.symm⟩ h
  simp only [libc, ofTable, hn]

/-- `getchar` at its exporter signature has the `getchar` semantics in
`libc`. -/
theorem libc_getchar :
    libc.externalFunctionsSem "getchar" LibcGetchar.getcharSig = LibcGetchar.GetcharSem := by
  have h : lookup inputTable "getchar" LibcGetchar.getcharSig = some LibcGetchar.getcharSpec := by
    simp [lookup, inputTable, LibcGetchar.getcharSpec]
  simp only [libc, ofTable, h]
  rfl

/-- `libcNoInput` has no `getchar`: no transition at any signature. -/
theorem libcNoInput_getchar (sg : Signature) (ge : Senv) (vargs : List Val) (m : Mem)
    (t : Trace) (v : Val) (m' : Mem) :
    ¬ libcNoInput.externalFunctionsSem "getchar" sg ge vargs m t v m' := by
  have h : lookup table "getchar" sg = none := by
    simp [lookup, table, LibcStrlen.strlenSpec, LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec,
      LibcMemset.memsetSpec, LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec,
      LibcCalloc.callocSpec, LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec,
      LibcMemchr.memchrSpec, LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec,
      LibcCtype.tolowerSpec, LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec,
      LibcByteOrder.ntohsSpec, LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]
  have h' : lookup ioTable "getchar" sg = none := by
    simp [lookup, ioTable, LibcPuts.putsSpec, LibcPutchar.putcharSpec]
  have h'' : lookupFam families "getchar" sg = none := by
    simp [lookupFam, families, LibcPrintf.printfFam]
  simp only [libcNoInput, ioLibc, ofTableFamStrict, ofTable, ofFamilies, h, h', h'']
  exact id

/-- **`libc` is not exactly determinate**: `getchar` may return `0` or `1`
from the same state (documentation: `libc_hypotheses` has determinacy given
the trace, the iff theorem does not apply to `libc`). -/
theorem libc_not_determinate : ¬ ExternalDeterminacy.ExtSpecDeterminate libc := by
  intro h
  apply LibcGetchar.getcharSem_not_determinate
  rw [← libc_getchar]
  exact h.externalFunctions _ _

/-- **The 18 entries of `table` are unaffected by the input and output
functions**: on every name other than `puts`, `putchar`, `printf` and
`getchar`, at every signature, `libc` is the strict 18-entry table. -/
theorem libc_unaffected {name : String} (hp : name ≠ "puts") (hc : name ≠ "putchar")
    (hf : name ≠ "printf") (hg : name ≠ "getchar") (sg : Signature) :
    libc.externalFunctionsSem name sg = (ofTableStrict table).externalFunctionsSem name sg := by
  rw [libc_eq_noInput (fun h => hg h.1)]
  have h1 : lookup ioTable name sg = none := by
    cases h : lookup ioTable name sg with
    | none => rfl
    | some e =>
        obtain ⟨he, hn, _⟩ := lookup_spec h
        simp only [ioTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact absurd hn.symm hp
        · exact absurd hn.symm hc
  have h2 : lookupFam families name sg = none := by
    cases h : lookupFam families name sg with
    | none => rfl
    | some e =>
        obtain ⟨he, hn, _⟩ := lookupFam_spec h
        simp only [families, List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; exact absurd hn.symm hf
  simp only [libcNoInput, ioLibc, ofTableFamStrict, ofTable, ofFamilies, h1, h2]


/-- `puts` at its exporter signature has the `puts` semantics in `libc`. -/
theorem libc_puts :
    libc.externalFunctionsSem "puts" LibcPuts.putsSig = LibcPuts.PutsSem := by
  have h : lookup table "puts" LibcPuts.putsSig = none := by
    simp [lookup, table, LibcStrlen.strlenSpec, LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec,
      LibcMemset.memsetSpec, LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec,
      LibcCalloc.callocSpec, LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec,
      LibcMemchr.memchrSpec, LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec,
      LibcCtype.tolowerSpec, LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec,
      LibcByteOrder.ntohsSpec, LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]
  have h' : lookup ioTable "puts" LibcPuts.putsSig = some LibcPuts.putsSpec := by
    simp [lookup, ioTable, LibcPuts.putsSpec, LibcPutchar.putcharSpec]
  rw [libc_eq_noInput (by decide)]
  simp only [libcNoInput, ioLibc, ofTableFamStrict, ofTable, h, h']
  rfl

/-- `putchar` at its exporter signature has the `putchar` semantics in `libc`. -/
theorem libc_putchar :
    libc.externalFunctionsSem "putchar" LibcPutchar.putcharSig = LibcPutchar.PutcharSem := by
  have h : lookup table "putchar" LibcPutchar.putcharSig = none := by
    simp [lookup, table, LibcStrlen.strlenSpec, LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec,
      LibcMemset.memsetSpec, LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec,
      LibcCalloc.callocSpec, LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec,
      LibcMemchr.memchrSpec, LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec,
      LibcCtype.tolowerSpec, LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec,
      LibcByteOrder.ntohsSpec, LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]
  have h' : lookup ioTable "putchar" LibcPutchar.putcharSig = some LibcPutchar.putcharSpec := by
    simp [lookup, ioTable, LibcPuts.putsSpec, LibcPutchar.putcharSpec]
  rw [libc_eq_noInput (by decide)]
  simp only [libcNoInput, ioLibc, ofTableFamStrict, ofTable, h, h']
  rfl

/-- `printf` at every accepted signature has the `printf` semantics in
`libc`. -/
theorem libc_printf {sg : Signature} (hacc : LibcPrintf.printfAccepts sg = true) :
    libc.externalFunctionsSem "printf" sg = LibcPrintf.PrintfSem := by
  have h : lookup table "printf" sg = none := by
    simp [lookup, table, LibcStrlen.strlenSpec, LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec,
      LibcMemset.memsetSpec, LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec,
      LibcCalloc.callocSpec, LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec,
      LibcMemchr.memchrSpec, LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec,
      LibcCtype.tolowerSpec, LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec,
      LibcByteOrder.ntohsSpec, LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]
  have h' : lookup ioTable "printf" sg = none := by
    simp [lookup, ioTable, LibcPuts.putsSpec, LibcPutchar.putcharSpec]
  have h'' : lookupFam families "printf" sg = some LibcPrintf.printfFam := by
    simp [lookupFam, families, LibcPrintf.printfFam, hacc]
  rw [libc_eq_noInput (fun h => absurd h.1 (by decide))]
  simp only [libcNoInput, ioLibc, ofTableFamStrict, ofTable, ofFamilies, h, h', h'']
  rfl

/-- A call to `printf` at a signature outside the family has no transition
in `libc`. -/
theorem libc_printf_unaccepted {sg : Signature} (hacc : LibcPrintf.printfAccepts sg = false)
    (ge : Senv) (vargs : List Val) (m : Mem) (t : Trace) (v : Val) (m' : Mem) :
    ¬ libc.externalFunctionsSem "printf" sg ge vargs m t v m' := by
  have h : lookup table "printf" sg = none := by
    simp [lookup, table, LibcStrlen.strlenSpec, LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec,
      LibcMemset.memsetSpec, LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec,
      LibcCalloc.callocSpec, LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec,
      LibcMemchr.memchrSpec, LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec,
      LibcCtype.tolowerSpec, LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec,
      LibcByteOrder.ntohsSpec, LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]
  have h' : lookup ioTable "printf" sg = none := by
    simp [lookup, ioTable, LibcPuts.putsSpec, LibcPutchar.putcharSpec]
  have h'' : lookupFam families "printf" sg = none := by
    simp [lookupFam, families, LibcPrintf.printfFam, hacc]
  rw [libc_eq_noInput (fun h => absurd h.1 (by decide))]
  simp only [libcNoInput, ioLibc, ofTableFamStrict, ofTable, ofFamilies, h, h', h'']
  exact id

/-- `strlen` at its exporter signature has the `strlen` semantics in `libc`. -/
theorem libc_strlen :
    libc.externalFunctionsSem "strlen" LibcStrlen.strlenSig = LibcStrlen.StrlenSem := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec]

/-- `memcpy` at its exporter signature has the `memcpy` semantics in `libc`. -/
theorem libc_memcpy :
    libc.externalFunctionsSem "memcpy" LibcMemcpy.memcpySig = LibcMemcpy.MemcpySem := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec]

/-- `realloc` at its exporter signature has the `realloc` semantics in
`libc`. -/
theorem libc_realloc :
    libc.externalFunctionsSem "realloc" LibcRealloc.reallocSig = LibcRealloc.ReallocSem := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec]

/-- `memset` at its exporter signature has the `memset` semantics in `libc`. -/
theorem libc_memset :
    libc.externalFunctionsSem "memset" LibcMemset.memsetSig = LibcMemset.MemsetSem := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec, LibcMemset.memsetSpec,
    LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec, LibcCalloc.callocSpec]

/-- `memmove` at its exporter signature has the `memmove` semantics in `libc`. -/
theorem libc_memmove :
    libc.externalFunctionsSem "memmove" LibcMemmove.memmoveSig = LibcMemmove.MemmoveSem := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec, LibcMemset.memsetSpec,
    LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec, LibcCalloc.callocSpec]

/-- `memcmp` at its exporter signature has the `memcmp` semantics in `libc`. -/
theorem libc_memcmp :
    libc.externalFunctionsSem "memcmp" LibcMemcmp.memcmpSig = LibcMemcmp.MemcmpSem := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec, LibcMemset.memsetSpec,
    LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec, LibcCalloc.callocSpec]

/-- `calloc` at its exporter signature has the `calloc` semantics in `libc`. -/
theorem libc_calloc :
    libc.externalFunctionsSem "calloc" LibcCalloc.callocSig = LibcCalloc.CallocSem := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec, LibcMemset.memsetSpec,
    LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec, LibcCalloc.callocSpec]

/-- `strchr` at its exporter signature has the `strchr` semantics in `libc`. -/
theorem libc_strchr :
    libc.externalFunctionsSem "strchr" LibcStrchr.strchrSig = LibcStrchr.StrchrSem := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec, LibcMemset.memsetSpec,
    LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec, LibcCalloc.callocSpec,
    LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec, LibcMemchr.memchrSpec,
    LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec, LibcCtype.tolowerSpec,
    LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec, LibcByteOrder.ntohsSpec,
    LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]

/-- `strncmp` at its exporter signature has the `strncmp` semantics in `libc`. -/
theorem libc_strncmp :
    libc.externalFunctionsSem "strncmp" LibcStrncmp.strncmpSig = LibcStrncmp.StrncmpSem := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec, LibcMemset.memsetSpec,
    LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec, LibcCalloc.callocSpec,
    LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec, LibcMemchr.memchrSpec,
    LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec, LibcCtype.tolowerSpec,
    LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec, LibcByteOrder.ntohsSpec,
    LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]

/-- `memchr` at its exporter signature has the `memchr` semantics in `libc`. -/
theorem libc_memchr :
    libc.externalFunctionsSem "memchr" LibcMemchr.memchrSig = LibcMemchr.MemchrSem := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec, LibcMemset.memsetSpec,
    LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec, LibcCalloc.callocSpec,
    LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec, LibcMemchr.memchrSpec,
    LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec, LibcCtype.tolowerSpec,
    LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec, LibcByteOrder.ntohsSpec,
    LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]

/-- `strcspn` at its exporter signature has the `strcspn` semantics in `libc`. -/
theorem libc_strcspn :
    libc.externalFunctionsSem "strcspn" LibcStrcspn.strcspnSig = LibcStrcspn.StrcspnSem := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec, LibcMemset.memsetSpec,
    LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec, LibcCalloc.callocSpec,
    LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec, LibcMemchr.memchrSpec,
    LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec, LibcCtype.tolowerSpec,
    LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec, LibcByteOrder.ntohsSpec,
    LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]

/-- `strcmp` at its exporter signature has the `strcmp` semantics in `libc`. -/
theorem libc_strcmp :
    libc.externalFunctionsSem "strcmp" LibcStrcmp.strcmpSig = LibcStrcmp.StrcmpSem := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec, LibcMemset.memsetSpec,
    LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec, LibcCalloc.callocSpec,
    LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec, LibcMemchr.memchrSpec,
    LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec, LibcCtype.tolowerSpec,
    LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec, LibcByteOrder.ntohsSpec,
    LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]

/-- `tolower` at its exporter signature has the `tolower` semantics in `libc`. -/
theorem libc_tolower :
    libc.externalFunctionsSem "tolower" LibcCtype.ctypeSig = LibcPure.PureSem LibcCtype.tolowerFn := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec, LibcMemset.memsetSpec,
    LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec, LibcCalloc.callocSpec,
    LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec, LibcMemchr.memchrSpec,
    LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec, LibcCtype.tolowerSpec,
    LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec, LibcByteOrder.ntohsSpec,
    LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]

/-- `toupper` at its exporter signature has the `toupper` semantics in `libc`. -/
theorem libc_toupper :
    libc.externalFunctionsSem "toupper" LibcCtype.ctypeSig = LibcPure.PureSem LibcCtype.toupperFn := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec, LibcMemset.memsetSpec,
    LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec, LibcCalloc.callocSpec,
    LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec, LibcMemchr.memchrSpec,
    LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec, LibcCtype.tolowerSpec,
    LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec, LibcByteOrder.ntohsSpec,
    LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]

/-- `ntohl` at its exporter signature has the `ntohl` semantics in `libc`. -/
theorem libc_ntohl :
    libc.externalFunctionsSem "ntohl" LibcByteOrder.sig32 = LibcPure.PureSem LibcByteOrder.fn32 := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec, LibcMemset.memsetSpec,
    LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec, LibcCalloc.callocSpec,
    LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec, LibcMemchr.memchrSpec,
    LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec, LibcCtype.tolowerSpec,
    LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec, LibcByteOrder.ntohsSpec,
    LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]

/-- `ntohs` at its exporter signature has the `ntohs` semantics in `libc`. -/
theorem libc_ntohs :
    libc.externalFunctionsSem "ntohs" LibcByteOrder.sig16 = LibcPure.PureSem LibcByteOrder.fn16 := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec, LibcMemset.memsetSpec,
    LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec, LibcCalloc.callocSpec,
    LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec, LibcMemchr.memchrSpec,
    LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec, LibcCtype.tolowerSpec,
    LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec, LibcByteOrder.ntohsSpec,
    LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]

/-- `htonl` at its exporter signature has the `htonl` semantics in `libc`. -/
theorem libc_htonl :
    libc.externalFunctionsSem "htonl" LibcByteOrder.sig32 = LibcPure.PureSem LibcByteOrder.fn32 := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec, LibcMemset.memsetSpec,
    LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec, LibcCalloc.callocSpec,
    LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec, LibcMemchr.memchrSpec,
    LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec, LibcCtype.tolowerSpec,
    LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec, LibcByteOrder.ntohsSpec,
    LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]

/-- `htons` at its exporter signature has the `htons` semantics in `libc`. -/
theorem libc_htons :
    libc.externalFunctionsSem "htons" LibcByteOrder.sig16 = LibcPure.PureSem LibcByteOrder.fn16 := by
  rw [libc_eq_noInput (by decide)]
  simp [libcNoInput, ofTable, lookup, table, LibcStrlen.strlenSpec,
    LibcMemcpy.memcpySpec, LibcRealloc.reallocSpec, LibcMemset.memsetSpec,
    LibcMemmove.memmoveSpec, LibcMemcmp.memcmpSpec, LibcCalloc.callocSpec,
    LibcStrchr.strchrSpec, LibcStrncmp.strncmpSpec, LibcMemchr.memchrSpec,
    LibcStrcspn.strcspnSpec, LibcStrcmp.strcmpSpec, LibcCtype.tolowerSpec,
    LibcCtype.toupperSpec, LibcByteOrder.ntohlSpec, LibcByteOrder.ntohsSpec,
    LibcByteOrder.htonlSpec, LibcByteOrder.htonsSpec]

/-- **Non-vacuity of the external hypotheses with a callable `strlen`, a
`memcpy` that overwrites a byte of a well-formed memory, a `realloc` that
moves a block returned by `EF_malloc` to a fresh block accepted by
`EF_free`, a `memset` that overwrites bytes, a `memmove` on overlapping
ranges, a `memcmp` with a non-zero result, a `calloc` that returns a
zeroed block accepted by `EF_free`, and, for each of `strchr`, `strncmp`,
`memchr`, `strcspn`, `strcmp`, `tolower`, `toupper`, `ntohl`, `ntohs`, `htonl`
and `htons`, two calls with a result and one stuck call.** -/
theorem libc_nonvacuous :
    (libc.Properties ∧ libc.SingleEvents ∧ ExternalDeterminacy.ExtSpecTraceDeterminate libc) ∧
      (∀ ge, libc.externalFunctionsSem "strlen" LibcStrlen.strlenSig ge
        [.Vptr 1 0] LibcStrlen.memA E0 (.Vlong (Wrd.repr 64 1)) LibcStrlen.memA) ∧
      (∀ ge, Mem.Wf LibcMemcpy.memB ∧ Mem.loadbytes LibcMemcpy.memB 1 0 1 = some [.Byte 0] ∧
        ∃ m', libc.externalFunctionsSem "memcpy" LibcMemcpy.memcpySig ge LibcMemcpy.argsB
          LibcMemcpy.memB E0 (.Vptr 1 0) m' ∧ Mem.loadbytes m' 1 0 1 = some [.Byte 1]) ∧
      (∀ ge, ExtcallMallocSem ge [.Vlong 2] Mem.empty E0 (.Vptr 1 0) LibcRealloc.mem1 ∧
        Mem.storebytes LibcRealloc.mem1 1 0 LibcRealloc.bytesXY = some LibcRealloc.mem2 ∧
        Mem.Wf LibcRealloc.mem2 ∧
        libc.externalFunctionsSem "realloc" LibcRealloc.reallocSig ge [.Vptr 1 0, .Vlong 4]
          LibcRealloc.mem2 E0 (.Vptr 2 0) LibcRealloc.mem3 ∧
        Mem.loadbytes LibcRealloc.mem3 2 0 2 = some LibcRealloc.bytesXY ∧
        Mem.validPointer LibcRealloc.mem3 1 0 = false ∧
        ∃ m₄, ExtcallFreeSem ge [.Vptr 2 0] LibcRealloc.mem3 E0 .Vundef m₄) ∧
      (∀ ge, Mem.Wf LibcStore.mem012 ∧
        Mem.loadbytes LibcStore.mem012 1 0 3 = some [.Byte 0, .Byte 1, .Byte 2] ∧
        ∃ m', libc.externalFunctionsSem "memset" LibcMemset.memsetSig ge LibcMemset.argsS
          LibcStore.mem012 E0 (.Vptr 1 0) m' ∧
          Mem.loadbytes m' 1 0 3 = some [.Byte 7, .Byte 7, .Byte 2]) ∧
      (∀ ge, ∃ m', libc.externalFunctionsSem "memmove" LibcMemmove.memmoveSig ge
          LibcMemmove.argsC LibcStore.mem012 E0 (.Vptr 1 1) m' ∧
          Mem.loadbytes m' 1 0 3 = some [.Byte 0, .Byte 0, .Byte 1]) ∧
      (∀ ge, libc.externalFunctionsSem "memcmp" LibcMemcmp.memcmpSig ge LibcMemcmp.argsC
          LibcStore.mem012 E0 (.Vint (Wrd.repr 32 (-1))) LibcStore.mem012) ∧
      (∀ ge, libc.externalFunctionsSem "calloc" LibcCalloc.callocSig ge [.Vlong 2, .Vlong 3]
          LibcStore.mem012 E0 (.Vptr 2 0) LibcCalloc.mem1 ∧
        Mem.Wf LibcCalloc.mem1 ∧
        Mem.loadbytes LibcCalloc.mem1 2 0 6 = some (LibcCalloc.zeros 6) ∧
        ∃ m₂, ExtcallFreeSem ge [.Vptr 2 0] LibcCalloc.mem1 E0 .Vundef m₂) ∧
      (∀ ge, Mem.Wf LibcScan.memAB ∧
        libc.externalFunctionsSem "strchr" LibcStrchr.strchrSig ge [.Vptr 1 0, .Vint 98]
          LibcScan.memAB E0 (.Vptr 1 1) LibcScan.memAB ∧
        libc.externalFunctionsSem "strchr" LibcStrchr.strchrSig ge [.Vptr 1 0, .Vint 122]
          LibcScan.memAB E0 Val.Vnullptr LibcScan.memAB ∧
        ∀ v m', ¬ libc.externalFunctionsSem "strchr" LibcStrchr.strchrSig ge
          [.Vptr 1 3, .Vint 122] LibcScan.memAB E0 v m') ∧
      (∀ ge, Mem.Wf LibcScan.memAB ∧
        libc.externalFunctionsSem "strncmp" LibcStrncmp.strncmpSig ge
          [.Vptr 1 1, .Vptr 1 3, .Vlong 1] LibcScan.memAB E0 (.Vint 0) LibcScan.memAB ∧
        libc.externalFunctionsSem "strncmp" LibcStrncmp.strncmpSig ge
          [.Vptr 1 0, .Vptr 1 3, .Vlong 2] LibcScan.memAB E0
          (.Vint (Wrd.repr 32 (-1))) LibcScan.memAB ∧
        ∀ v m', ¬ libc.externalFunctionsSem "strncmp" LibcStrncmp.strncmpSig ge
          [.Vptr 1 1, .Vptr 1 3, .Vlong 2] LibcScan.memAB E0 v m') ∧
      (∀ ge, Mem.Wf LibcScan.memAB ∧
        libc.externalFunctionsSem "memchr" LibcMemchr.memchrSig ge
          [.Vptr 1 0, .Vint 98, .Vlong 4] LibcScan.memAB E0 (.Vptr 1 1) LibcScan.memAB ∧
        libc.externalFunctionsSem "memchr" LibcMemchr.memchrSig ge
          [.Vptr 1 0, .Vint 122, .Vlong 4] LibcScan.memAB E0 Val.Vnullptr LibcScan.memAB ∧
        ∀ v m', ¬ libc.externalFunctionsSem "memchr" LibcMemchr.memchrSig ge
          [.Vptr 1 0, .Vint 122, .Vlong 5] LibcScan.memAB E0 v m') ∧
      (∀ ge, Mem.Wf LibcScan.memAB ∧
        libc.externalFunctionsSem "strcspn" LibcStrcspn.strcspnSig ge [.Vptr 1 0, .Vptr 1 1]
          LibcScan.memAB E0 (.Vlong 1) LibcScan.memAB ∧
        libc.externalFunctionsSem "strcspn" LibcStrcspn.strcspnSig ge [.Vptr 1 0, .Vptr 1 2]
          LibcScan.memAB E0 (.Vlong 2) LibcScan.memAB ∧
        ∀ v m', ¬ libc.externalFunctionsSem "strcspn" LibcStrcspn.strcspnSig ge
          [.Vptr 1 0, .Vptr 1 3] LibcScan.memAB E0 v m') ∧
      (∀ ge, Mem.Wf LibcScan.memAB ∧
        libc.externalFunctionsSem "strcmp" LibcStrcmp.strcmpSig ge [.Vptr 1 0, .Vptr 1 1]
          LibcScan.memAB E0 (.Vint (Wrd.repr 32 (-1))) LibcScan.memAB ∧
        libc.externalFunctionsSem "strcmp" LibcStrcmp.strcmpSig ge [.Vptr 1 2, .Vptr 1 2]
          LibcScan.memAB E0 (.Vint 0) LibcScan.memAB ∧
        ∀ v m', ¬ libc.externalFunctionsSem "strcmp" LibcStrcmp.strcmpSig ge
          [.Vptr 1 1, .Vptr 1 3] LibcScan.memAB E0 v m') ∧
      (∀ ge, Mem.Wf Mem.empty ∧
        libc.externalFunctionsSem "tolower" LibcCtype.ctypeSig ge [.Vint 65] Mem.empty E0
          (.Vint 97) Mem.empty ∧
        libc.externalFunctionsSem "tolower" LibcCtype.ctypeSig ge [.Vint (-1)] Mem.empty E0
          (.Vint (-1)) Mem.empty ∧
        ∀ v m', ¬ libc.externalFunctionsSem "tolower" LibcCtype.ctypeSig ge [.Vint 256]
          Mem.empty E0 v m') ∧
      (∀ ge, Mem.Wf Mem.empty ∧
        libc.externalFunctionsSem "toupper" LibcCtype.ctypeSig ge [.Vint 97] Mem.empty E0
          (.Vint 65) Mem.empty ∧
        libc.externalFunctionsSem "toupper" LibcCtype.ctypeSig ge [.Vint 49] Mem.empty E0
          (.Vint 49) Mem.empty ∧
        ∀ v m', ¬ libc.externalFunctionsSem "toupper" LibcCtype.ctypeSig ge [.Vint (-2)]
          Mem.empty E0 v m') ∧
      (∀ ge, libc.externalFunctionsSem "ntohl" LibcByteOrder.sig32 ge [.Vint 0x01020304]
          Mem.empty E0 (.Vint 0x04030201) Mem.empty ∧
        libc.externalFunctionsSem "htonl" LibcByteOrder.sig32 ge [.Vint 0x04030201]
          Mem.empty E0 (.Vint 0x01020304) Mem.empty ∧
        libc.externalFunctionsSem "ntohs" LibcByteOrder.sig16 ge [.Vint 0x0102]
          Mem.empty E0 (.Vint 0x0201) Mem.empty ∧
        libc.externalFunctionsSem "htons" LibcByteOrder.sig16 ge [.Vint 0x0201]
          Mem.empty E0 (.Vint 0x0102) Mem.empty ∧
        (∀ v m', ¬ libc.externalFunctionsSem "ntohl" LibcByteOrder.sig32 ge [.Vundef]
          Mem.empty E0 v m') ∧
        (∀ v m', ¬ libc.externalFunctionsSem "htonl" LibcByteOrder.sig32 ge [.Vundef]
          Mem.empty E0 v m') ∧
        (∀ v m', ¬ libc.externalFunctionsSem "ntohs" LibcByteOrder.sig16 ge [.Vundef]
          Mem.empty E0 v m') ∧
        (∀ v m', ¬ libc.externalFunctionsSem "htons" LibcByteOrder.sig16 ge [.Vundef]
          Mem.empty E0 v m')) :=
  ⟨libc_hypotheses, fun ge => by rw [libc_strlen]; exact LibcStrlen.strlen_nonvacuous ge,
    fun ge => by rw [libc_memcpy]; exact LibcMemcpy.memcpy_nonvacuous ge,
    fun ge => by
      rw [libc_realloc]
      obtain ⟨h1, h2, h3, _, h5, _, h7, h8, h9, _⟩ := LibcRealloc.realloc_nonvacuous ge
      exact ⟨h1, h2, h3, h5, h7, h8, h9⟩,
    fun ge => by rw [libc_memset]; exact LibcMemset.memset_nonvacuous ge,
    fun ge => by
      rw [libc_memmove]
      obtain ⟨_, _, _, h⟩ := LibcMemmove.memmove_nonvacuous ge
      exact h,
    fun ge => by rw [libc_memcmp]; exact (LibcMemcmp.memcmp_nonvacuous ge).2.2,
    fun ge => by
      rw [libc_calloc]
      obtain ⟨_, h2, h3, h4, h5, _, _⟩ := LibcCalloc.calloc_nonvacuous ge
      exact ⟨h2, h3, h4, h5⟩,
    fun ge => by rw [libc_strchr]; exact LibcStrchr.strchr_nonvacuous ge,
    fun ge => by rw [libc_strncmp]; exact LibcStrncmp.strncmp_nonvacuous ge,
    fun ge => by rw [libc_memchr]; exact LibcMemchr.memchr_nonvacuous ge,
    fun ge => by rw [libc_strcspn]; exact LibcStrcspn.strcspn_nonvacuous ge,
    fun ge => by rw [libc_strcmp]; exact LibcStrcmp.strcmp_nonvacuous ge,
    fun ge => by rw [libc_tolower]; exact LibcCtype.tolower_nonvacuous ge,
    fun ge => by rw [libc_toupper]; exact LibcCtype.toupper_nonvacuous ge,
    fun ge => by
      rw [libc_ntohl, libc_htonl, libc_ntohs, libc_htons]
      obtain ⟨_, h32, h16, u32, u16⟩ := LibcByteOrder.byteOrder_nonvacuous ge
      exact ⟨h32, .intro _ _ _ (by decide +kernel), h16, .intro _ _ _ (by decide +kernel),
        u32, u32, u16, u16⟩⟩

/-- **Undefined behaviour in the string functions is stuck under `libc`**:
with `q = {'b'}` the one-byte unterminated array of block 2 of
`LibcScan.memAB` and `p` the string `"ab"` of its block 1, `strchr(q, 'b')`,
`strcmp(q, p)`, `strcmp(p, q)` and `strcspn(q, p + 1)` (an unterminated
argument, although the result would be decided before its end),
`strncmp(q, p + 1, 2)` and `memchr(q, 'z', 2)` (a read out of bounds), and
each function with a null pointer have no transition. -/
theorem libc_strings_ub_stuck (ge : Senv) :
    (∀ v m', ¬ libc.externalFunctionsSem "strchr" LibcStrchr.strchrSig ge
      [.Vptr 2 0, .Vint 98] LibcScan.memAB E0 v m') ∧
    (∀ m v m', ¬ libc.externalFunctionsSem "strchr" LibcStrchr.strchrSig ge
      [Val.Vnullptr, .Vint 98] m E0 v m') ∧
    (∀ v m', ¬ libc.externalFunctionsSem "strcmp" LibcStrcmp.strcmpSig ge
      [.Vptr 2 0, .Vptr 1 0] LibcScan.memAB E0 v m') ∧
    (∀ v m', ¬ libc.externalFunctionsSem "strcmp" LibcStrcmp.strcmpSig ge
      [.Vptr 1 0, .Vptr 2 0] LibcScan.memAB E0 v m') ∧
    (∀ m v m', ¬ libc.externalFunctionsSem "strcmp" LibcStrcmp.strcmpSig ge
      [Val.Vnullptr, .Vptr 1 0] m E0 v m') ∧
    (∀ v m', ¬ libc.externalFunctionsSem "strcspn" LibcStrcspn.strcspnSig ge
      [.Vptr 2 0, .Vptr 1 1] LibcScan.memAB E0 v m') ∧
    (∀ m v m', ¬ libc.externalFunctionsSem "strcspn" LibcStrcspn.strcspnSig ge
      [Val.Vnullptr, .Vptr 1 1] m E0 v m') ∧
    (∀ v m', ¬ libc.externalFunctionsSem "strncmp" LibcStrncmp.strncmpSig ge
      [.Vptr 2 0, .Vptr 1 1, .Vlong 2] LibcScan.memAB E0 v m') ∧
    (∀ m v m', ¬ libc.externalFunctionsSem "strncmp" LibcStrncmp.strncmpSig ge
      [Val.Vnullptr, .Vptr 1 0, .Vlong 0] m E0 v m') ∧
    (∀ v m', ¬ libc.externalFunctionsSem "memchr" LibcMemchr.memchrSig ge
      [.Vptr 2 0, .Vint 122, .Vlong 2] LibcScan.memAB E0 v m') ∧
    (∀ m v m', ¬ libc.externalFunctionsSem "memchr" LibcMemchr.memchrSig ge
      [Val.Vnullptr, .Vint 122, .Vlong 0] m E0 v m') := by
  rw [libc_strchr, libc_strcmp, libc_strcspn, libc_strncmp, libc_memchr]
  obtain ⟨a₁, a₂⟩ := LibcStrchr.strchr_ub_stuck ge
  obtain ⟨b₁, b₂, b₃⟩ := LibcStrcmp.strcmp_ub_stuck ge
  obtain ⟨c₁, c₂⟩ := LibcStrcspn.strcspn_ub_stuck ge
  obtain ⟨d₁, d₂⟩ := LibcStrncmp.strncmp_ub_stuck ge
  obtain ⟨e₁, e₂⟩ := LibcMemchr.memchr_ub_stuck ge
  exact ⟨a₁, a₂, b₁, b₂, b₃, c₁, c₂, d₁, d₂, e₁, e₂⟩

end LibcSpec
end SafeCompCert
