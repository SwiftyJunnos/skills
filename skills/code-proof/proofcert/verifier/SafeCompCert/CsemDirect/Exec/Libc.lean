/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Exec.Basic
import SafeCompCert.LibcStrlen
import SafeCompCert.LibcMallocMay

/-!
# Executable Cstrategy, part 4: a libc execution context

Track `csd-exec` (plan `docs/PLAN_CSEM_DIRECT.md`, §2.4, M6).

`libcExt fuel` executes the external functions used by the programs run so far, with
executable versions of their specifications: `strlen` (the only external function of
`tests/e2e/vec.c`; `LibcStrlen.strlenExec`, at most `fuel` characters) and the allocation
builtins `EF_malloc` / `EF_free`, whose semantics the port fixes (`ExtcallMallocSem`,
`ExtcallFreeSem`, the same for every `ExtSpec`).  `libcMayExt fuel` adds the ordinary external
`malloc` of programs exported with `-malloc-may-fail` (`LibcMallocMay.mallocMaySpec`), executed
in its success branch (`MayFail.ok`).  Every other external function is not executed (`none`).

* `libcExt_sound`: `libcExt fuel` is sound (`ExtSound`) against every `S : ExtSpec` that gives
  `strlen` (at its exact signature `LibcStrlen.strlenSig`) the semantics `LibcStrlen.StrlenSem`
  (`HasStrlen S`).
* `libcMayExt_sound`: `libcMayExt fuel` is sound against every `S` with `HasStrlen S` and
  `HasMallocMay S` (`malloc` at `LibcMallocMay.mallocSig` is `LibcMallocMay.MallocMaySem`).

These are hypotheses on `S` rather than statements about `LibcSpec.libc` / `LibcSpecMay.libcMay`
.  They hold
for those specifications (checked by the reviewers in scratch files importing `LibcSpec`, not
committed): `HasStrlen LibcSpec.libc` is exactly the existing lemma `LibcSpec.libc_strlen`;
`HasStrlen LibcSpecMay.libcMay` follows by `simp` through `withMayFail` / `mayTable`, and
`HasMallocMay LibcSpecMay.libcMay` by `mallocMay_ofTable` (`simp [lookup, mayTable,
mallocMaySpec]`).  The table shape is `libc = ofTable inputTable libcNoInput`, with
`libcNoInput = ofTable table (ofTableFamStrict ioTable families)`, which `strlen_ofTable₂`
matches.  `hasStrlen_witness` and `hasMallocMay_witness` show the hypotheses satisfiable.
-/

namespace SafeCompCert.CsemDirect.Exec

open CompCert LibcExtSpec

/-- `Val.Vptrofs` is `Vlong` on x86-64. -/
theorem vptrofs_eq (n : Ptrofs) : Val.Vptrofs n = .Vlong n := by
  simp [Val.Vptrofs, Ptrofs.toInt64, Wrd.repr, Archi.ptr64, Ptrofs.unsigned, Wrd.unsigned]

/-- Executable `ExtcallMallocSem` (the builtin `EF_malloc`; never fails). -/
def mallocExec (vargs : List Val) (m : Mem) : Option (Val × Mem) :=
  match vargs with
  | [.Vlong n] =>
      match Mem.alloc m (-MemoryChunk.Mptr.size) (Ptrofs.unsigned n) with
      | (m', b) =>
          match Mem.store MemoryChunk.Mptr m' b (-MemoryChunk.Mptr.size) (Val.Vptrofs n) with
          | some m'' => some (.Vptr b Ptrofs.zero, m'')
          | none => none
  | _ => none

theorem mallocExec_sound {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : mallocExec vargs m = some (v, m')) (ge : Senv) :
    ExtcallMallocSem ge vargs m E0 v m' := by
  unfold mallocExec at h
  split at h
  · rename_i n
    split at h
    · rename_i m₁ b ha
      split at h
      · rename_i m₂ hs
        cases h
        rw [← vptrofs_eq n]
        exact .extcall_malloc_sem_intro n m m₁ b _ ha hs
      · cases h
  · cases h

/-- Executable `ExtcallFreeSem` (the builtin `EF_free`). -/
def freeExec (vargs : List Val) (m : Mem) : Option (Val × Mem) :=
  match vargs with
  | [.Vptr b lo] =>
      match Mem.load MemoryChunk.Mptr m b (Ptrofs.unsigned lo - MemoryChunk.Mptr.size) with
      | some (.Vlong sz) =>
          match Mem.free m b (Ptrofs.unsigned lo - MemoryChunk.Mptr.size)
              (Ptrofs.unsigned lo + Ptrofs.unsigned sz) with
          | some m' => some (.Vundef, m')
          | none => none
      | _ => none
  | [.Vlong n] => if n = 0 then some (.Vundef, m) else none
  | _ => none

theorem freeExec_sound {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : freeExec vargs m = some (v, m')) (ge : Senv) :
    ExtcallFreeSem ge vargs m E0 v m' := by
  unfold freeExec at h
  split at h
  · rename_i b lo
    split at h
    · rename_i sz hl
      split at h
      · rename_i m₁ hf
        cases h
        rw [← vptrofs_eq sz] at hl
        exact .extcall_free_sem_ptr b lo sz m _ hl hf
      · cases h
    · cases h
  · rename_i n
    by_cases hn : n = 0
    · rw [if_pos hn] at h
      cases h
      subst hn
      exact .extcall_free_sem_null m
    · rw [if_neg hn] at h; cases h
  · cases h

/-- The executable allocation builtins run (one kernel evaluation): `malloc(16)` then `free` of
its result, from the empty memory. -/
theorem malloc_free_run :
    (match mallocExec [.Vlong 16] Mem.empty with
      | some (v, m₁) => (freeExec [v] m₁).isSome
      | none => false) = true := by
  decide +kernel

/-- Non-vacuity of the allocation relations through their executable versions. -/
theorem malloc_free_witness (ge : Senv) :
    ∃ v m₁ m₂, ExtcallMallocSem ge [.Vlong 16] Mem.empty E0 v m₁ ∧
      ExtcallFreeSem ge [v] m₁ E0 .Vundef m₂ := by
  have h := malloc_free_run
  split at h
  · rename_i v m₁ hm
    cases hf : freeExec [v] m₁ with
    | none => simp [hf] at h
    | some r =>
        obtain ⟨v', m₂⟩ := r
        have hf' := freeExec_sound hf ge
        have hv' : v' = .Vundef := by cases hf' <;> rfl
        subst hv'
        exact ⟨v, m₁, m₂, mallocExec_sound hm ge, hf'⟩
  · cases h

/-- The libc execution context: `strlen` (within `fuel` characters), `EF_malloc`, `EF_free`. -/
def libcExt (fuel : Nat) : ExtExec := fun ef vargs m =>
  match ef with
  | .EF_external name sg =>
      if name = "strlen" ∧ sg = LibcStrlen.strlenSig then
        match LibcStrlen.strlenExec fuel vargs m with
        | some (v, m') => some (E0, v, m')
        | none => none
      else none
  | .EF_malloc =>
      match mallocExec vargs m with
      | some (v, m') => some (E0, v, m')
      | none => none
  | .EF_free =>
      match freeExec vargs m with
      | some (v, m') => some (E0, v, m')
      | none => none
  | _ => none

/-- `libcExt` plus the may-fail `malloc` (`-malloc-may-fail` programs), in its success branch. -/
def libcMayExt (fuel : Nat) : ExtExec := fun ef vargs m =>
  match ef with
  | .EF_external name sg =>
      if name = "malloc" ∧ sg = LibcMallocMay.mallocSig then
        match mallocExec vargs m with
        | some (v, m') => some (E0, v, m')
        | none => none
      else libcExt fuel ef vargs m
  | _ => libcExt fuel ef vargs m

/-- `S` gives `strlen` the specification of `LibcStrlen`. -/
def HasStrlen (S : ExtSpec) : Prop :=
  S.externalFunctionsSem "strlen" LibcStrlen.strlenSig = LibcStrlen.StrlenSem

theorem libcExt_sound {S : ExtSpec} (hS : HasStrlen S) (fuel : Nat) :
    ExtSound S (libcExt fuel) := by
  intro ge ef vargs m t v m' h
  unfold libcExt at h
  split at h
  · rename_i name sg
    by_cases hc : name = "strlen" ∧ sg = LibcStrlen.strlenSig
    · rw [if_pos hc] at h
      obtain ⟨rfl, rfl⟩ := hc
      cases hx : LibcStrlen.strlenExec fuel vargs m with
      | none => simp [hx] at h
      | some r =>
          obtain ⟨v', m''⟩ := r
          simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          show S.externalFunctionsSem "strlen" LibcStrlen.strlenSig ge vargs m E0 v' m''
          rw [hS]
          exact LibcStrlen.strlenExec_sound hx ge
    · rw [if_neg hc] at h; cases h
  · cases hx : mallocExec vargs m with
    | none => simp [hx] at h
    | some r =>
        obtain ⟨v', m''⟩ := r
        simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact mallocExec_sound hx ge
  · cases hx : freeExec vargs m with
    | none => simp [hx] at h
    | some r =>
        obtain ⟨v', m''⟩ := r
        simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact freeExec_sound hx ge
  · cases h

/-- `S` gives the ordinary external `malloc` (of `-malloc-may-fail` programs) the may-fail
specification of `LibcMallocMay`. -/
def HasMallocMay (S : ExtSpec) : Prop :=
  S.externalFunctionsSem "malloc" LibcMallocMay.mallocSig = LibcMallocMay.MallocMaySem

theorem libcMayExt_sound {S : ExtSpec} (hS : HasStrlen S) (hM : HasMallocMay S) (fuel : Nat) :
    ExtSound S (libcMayExt fuel) := by
  intro ge ef vargs m t v m' h
  unfold libcMayExt at h
  split at h
  · rename_i name sg
    by_cases hc : name = "malloc" ∧ sg = LibcMallocMay.mallocSig
    · rw [if_pos hc] at h
      obtain ⟨rfl, rfl⟩ := hc
      cases hx : mallocExec vargs m with
      | none => simp [hx] at h
      | some r =>
          obtain ⟨v', m''⟩ := r
          simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          show S.externalFunctionsSem "malloc" LibcMallocMay.mallocSig ge vargs m E0 v' m''
          rw [hM]
          exact .ok _ _ _ _ _ (mallocExec_sound hx ge)
    · rw [if_neg hc] at h
      exact libcExt_sound hS fuel ge _ vargs m t v m' h
  · exact libcExt_sound hS fuel ge _ vargs m t v m' h

/-- `HasStrlen` for a table whose first `strlen` entry at that signature is
`LibcStrlen.strlenSpec`. -/
theorem strlen_ofTable {tbl : List FunSpec} {fb : ExtSpec}
    (h : lookup tbl "strlen" LibcStrlen.strlenSig = some LibcStrlen.strlenSpec) :
    HasStrlen (ofTable tbl fb) := by
  unfold HasStrlen ofTable
  simp only [h]
  rfl

/-- `HasStrlen` through two table levels (the shape of `LibcSpec.libc`). -/
theorem strlen_ofTable₂ {tbl₁ tbl₂ : List FunSpec} {fb : ExtSpec}
    (h₁ : lookup tbl₁ "strlen" LibcStrlen.strlenSig = none)
    (h₂ : lookup tbl₂ "strlen" LibcStrlen.strlenSig = some LibcStrlen.strlenSpec) :
    HasStrlen (ofTable tbl₁ (ofTable tbl₂ fb)) := by
  unfold HasStrlen ofTable
  simp only [h₁, h₂]
  rfl

/-- `HasMallocMay` for a table whose first `malloc` entry at that signature is
`LibcMallocMay.mallocMaySpec`. -/
theorem mallocMay_ofTable {tbl : List FunSpec} {fb : ExtSpec}
    (h : lookup tbl "malloc" LibcMallocMay.mallocSig = some LibcMallocMay.mallocMaySpec) :
    HasMallocMay (ofTable tbl fb) := by
  unfold HasMallocMay ofTable
  simp only [h]
  rfl

/-- Non-vacuity of the hypothesis: the one-entry table. -/
theorem hasStrlen_witness (fb : ExtSpec) : HasStrlen (ofTable [LibcStrlen.strlenSpec] fb) :=
  strlen_ofTable rfl

/-- Non-vacuity of the hypotheses of `libcMayExt_sound`: a two-entry table satisfies both. -/
theorem hasMallocMay_witness (fb : ExtSpec) :
    HasStrlen (ofTable [LibcStrlen.strlenSpec, LibcMallocMay.mallocMaySpec] fb) ∧
      HasMallocMay (ofTable [LibcStrlen.strlenSpec, LibcMallocMay.mallocMaySpec] fb) :=
  ⟨strlen_ofTable rfl, mallocMay_ofTable rfl⟩

end SafeCompCert.CsemDirect.Exec
