/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcStore
import SafeCompCert.LibcMemcpy

/-!
# `memmove` as an external-call specification

C11 7.24.2.2: `void *memmove(void *s1, const void *s2, size_t n)` copies `n`
characters from the object pointed to by `s2` into the object pointed to by
`s1`, as if the `n` characters were first copied into a temporary array that
does not overlap `s1` or `s2`; it returns `s1`.  Unlike `memcpy`, the two
objects may overlap.  C11 7.24.1p2: even when `n` is zero, the pointer
arguments must have valid values.

The exporter compiles a call to `memmove` declared by `<string.h>` on x86-64
to `EF_external "memmove" (sig (xptr xptr xlong) xptr (cc none f f))`
(`memmoveSig`).

`MemmoveSem` is `LibcMemcpy.MemcpySem` without the no-overlap premise:

* the arguments are `Vptr bd od` (destination), `Vptr bs os` (source),
  `Vlong n` (size, read as `unsigned n`);
* both pointers are weakly valid, also when `n = 0`;
* the `n` source memvals are read with `Mem.loadbytes` (readable range), then
  written at the destination with `Mem.storebytes` (writable range); reading
  the whole source before writing is the "temporary array" of the standard,
  so overlapping ranges get the C result;
* the result is `Vptr bd od`, no event.

Memvals are copied as they are (`Undef`, pointer fragments included).  When a
premise fails there is no transition: the call is stuck, which counts as
unsafe.  The same simplifications as for `memcpy` apply (weakly valid
read-only or one-past-the-end pointers accepted when `n = 0`; bounds are those
of CompCert blocks).

The builtin `ExtcallMemcpySem` requires the ranges not to overlap (or to be
equal), so its proofs cannot be reused for overlapping calls; the obligations
are proved directly from the `loadbytes`/`storebytes` lemmas
(`LibcStore.storebytes_injPost`, `LibcStore.storeStep`).

Results:

* `memmoveSem_props : LibcExtSpec.FunPropsDet MemmoveSem memmoveSig`;
* `memmoveExec` with `memmoveExec_sound` / `memmoveExec_complete`;
* `memmove_nonvacuous`: on a well-formed memory holding `0, 1, 2`,
  `memmove(p + 1, p, 2)` (overlapping ranges) gives `0, 0, 1`.
-/

namespace SafeCompCert
namespace LibcMemmove

open CompCert
open ExternalDeterminacy
open LibcExtSpec
open LibcRealloc (MemStep InjPost)

/-- The CompCert signature of `void *memmove(void *, const void *, size_t)` on
x86-64, as produced by the exporter: `(sig (xptr xptr xlong) xptr (cc none f f))`. -/
def memmoveSig : Signature := ⟨[.Xptr, .Xptr, .Xlong], .Xptr, ccDefault⟩

/-- The relational specification of `memmove`. -/
inductive MemmoveSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | intro (bd : Block) (od : Ptrofs) (bs : Block) (os : Ptrofs) (n : I64) (m : Mem)
      (bytes : List Memval) (m' : Mem) :
      Mem.weakValidPointer m bd (Ptrofs.unsigned od) = true →
      Mem.weakValidPointer m bs (Ptrofs.unsigned os) = true →
      Mem.loadbytes m bs (Ptrofs.unsigned os) (Wrd.unsigned n) = some bytes →
      Mem.storebytes m bd (Ptrofs.unsigned od) bytes = some m' →
      MemmoveSem ge [.Vptr bd od, .Vptr bs os, .Vlong n] m E0 (.Vptr bd od) m'

/-- The table entry. -/
def memmoveSpec : FunSpec := ⟨"memmove", memmoveSig, MemmoveSem⟩

/-! ## The obligations -/

theorem memmoveStep {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val} {m' : Mem}
    (h : MemmoveSem ge vargs m t v m') : MemStep m m' := by
  cases h with
  | intro bd od bs os n m bytes m' hvd _ _ hs =>
      exact LibcStore.storeStep (fun hw => LibcStore.weakValid_pos hw hvd) hs

theorem memmove_injectWf : ExtcallInjectWf MemmoveSem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ _ hcall hm hargs hwf hwf'
  cases hcall with
  | intro bd od bs os n m bytes m' hvd hvs hl hst =>
  cases hargs with
  | cons hd ht =>
  cases ht with
  | cons hsrc ht =>
  cases ht with
  | cons hn hnil =>
  cases hnil
  cases hn
  cases hd with
  | ptr _ _ tbd tod dd hmd hod =>
  cases hsrc with
  | ptr _ _ tbs tos ds hms hos =>
  have hvd' := Mem.weakValidPointer_inject hwf hm hmd hod hvd
  have hvs' := Mem.weakValidPointer_inject hwf hm hms hos hvs
  have had := LibcStore.weakValid_addr hwf hm od tod hmd hod hvd
  have has := LibcStore.weakValid_addr hwf hm os tos hms hos hvs
  obtain ⟨tbytes, htl, hbytes⟩ := Mem.loadbytes_inject hm hms hl
  obtain ⟨tm₂, hts, hpost⟩ := LibcStore.storebytes_injPost hm hwf hwf'
    (LibcStore.weakValid_pos hwf hvd) (LibcStore.weakValid_pos hwf' hvd') hmd hst hbytes
  rw [← has] at htl
  rw [← had] at hts
  exact ⟨f, _, tm₂, .intro tbd tod tbs tos n m₁' tbytes tm₂ hvd' hvs' htl hts,
    .ptr _ _ _ _ _ hmd hod, hpost⟩

theorem memmove_memExtends : ExtcallMemExtends MemmoveSem := by
  intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
  cases hcall with
  | intro bd od bs os n m bytes m' hvd hvs hl hst =>
  cases hargs with
  | cons hd ht =>
  cases ht with
  | cons hsrc ht =>
  cases ht with
  | cons hn hnil =>
  cases hnil
  cases hd
  cases hsrc
  cases hn
  obtain ⟨tbytes, htl, hbytes⟩ := Mem.loadbytesExtends hext hl
  obtain ⟨tm₂, hts, hext'⟩ := Mem.storebytesExtends hext hst hbytes
  exact ⟨_, tm₂, .intro bd od bs os n m₁' tbytes tm₂
    (LibcMemcpy.weakValidPointer_extends hext hvd) (LibcMemcpy.weakValidPointer_extends hext hvs)
    htl hts, .refl _, hext'⟩

theorem memmoveSem_props : FunPropsDet MemmoveSem memmoveSig where
  nextblock _ _ _ _ _ _ h := (memmoveStep h).nextblock
  inject := memmove_injectWf
  preservesWf _ _ _ _ _ _ h := (memmoveStep h).wf
  wellTyped := by
    intro _ _ _ _ _ _ h; cases h; rfl
  maxPerm _ _ _ _ _ _ h := (memmoveStep h).maxPerm
  readonly _ _ _ _ _ _ b ofs size bytes h := (memmoveStep h).readonly b ofs size bytes
  memExtends := memmove_memExtends
  singleEvents := by
    intro _ _ _ _ _ _ h; cases h; simp [E0]
  determinate := by
    intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁ with
    | intro bd od bs os n m bytes m' _ _ hl hs =>
    cases h₂ with
    | intro _ _ _ _ _ _ bytes₂ m₂ _ _ hl₂ hs₂ =>
    rw [hl] at hl₂
    cases hl₂
    rw [hs] at hs₂
    cases hs₂
    exact ⟨rfl, rfl, rfl⟩

/-! ## Executable version -/

/-- The executable `memmove`: result value and memory, or `none` when the
relation has no transition. -/
def memmoveExec (vargs : List Val) (m : Mem) : Option (Val × Mem) :=
  match vargs with
  | [.Vptr bd od, .Vptr bs os, .Vlong n] =>
      if Mem.weakValidPointer m bd (Ptrofs.unsigned od) &&
          Mem.weakValidPointer m bs (Ptrofs.unsigned os) then
        match Mem.loadbytes m bs (Ptrofs.unsigned os) (Wrd.unsigned n) with
        | some bytes =>
            match Mem.storebytes m bd (Ptrofs.unsigned od) bytes with
            | some m' => some (.Vptr bd od, m')
            | none => none
        | none => none
      else none
  | _ => none

/-- Soundness of the executable version. -/
theorem memmoveExec_sound {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : memmoveExec vargs m = some (v, m')) (ge : Senv) :
    MemmoveSem ge vargs m E0 v m' := by
  unfold memmoveExec at h
  split at h
  · rename_i bd od bs os n
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hvd, hvs⟩ := hc
      cases hl : Mem.loadbytes m bs (Ptrofs.unsigned os) (Wrd.unsigned n) with
      | none => simp [hl] at h
      | some bytes =>
          cases hs : Mem.storebytes m bd (Ptrofs.unsigned od) bytes with
          | none => simp [hl, hs] at h
          | some m'' =>
              simp only [hl, hs, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .intro bd od bs os n m bytes m'' hvd hvs hl hs
    · cases h
  · cases h

/-- Completeness of the executable version. -/
theorem memmoveExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : MemmoveSem ge vargs m t v m') :
    t = E0 ∧ memmoveExec vargs m = some (v, m') := by
  cases h with
  | intro bd od bs os n m bytes m' hvd hvs hl hs =>
      refine ⟨rfl, ?_⟩
      simp only [memmoveExec, hvd, hvs, Bool.true_and, if_true, hl, hs]

/-! ## Non-vacuity -/

/-- The call `memmove(p + 1, p, 2)` with `p` the start of block `1`: the
source `[0, 2)` and the destination `[1, 3)` overlap. -/
def argsC : List Val := [.Vptr 1 1, .Vptr 1 0, .Vlong 2]

theorem mem012_run : (match memmoveExec argsC LibcStore.mem012 with
    | some (_, m') => LibcStore.threeBytes m' == some (0, 0, 1)
    | none => false) = true := by
  decide +kernel

theorem mem012_before : LibcStore.threeBytes LibcStore.mem012 = some (0, 1, 2) := by
  decide +kernel

/-- **Non-vacuity**: on a well-formed memory holding `0, 1, 2`,
`memmove(p + 1, p, 2)`, whose source and destination ranges overlap, returns
`p + 1` and leaves `0, 0, 1`: the byte `1` at `p + 1` is replaced with `0` and
the byte `2` at `p + 2` with `1`, as if copied through a temporary. -/
theorem memmove_nonvacuous (ge : Senv) :
    Mem.Wf LibcStore.mem012 ∧
      Mem.loadbytes LibcStore.mem012 1 0 3 = some [.Byte 0, .Byte 1, .Byte 2] ∧
      ¬ LibcMemcpy.NoOverlap 1 1 1 0 2 ∧
      ∃ m', MemmoveSem ge argsC LibcStore.mem012 E0 (.Vptr 1 1) m' ∧
        Mem.loadbytes m' 1 0 3 = some [.Byte 0, .Byte 0, .Byte 1] := by
  refine ⟨LibcStore.mem012_wf, LibcStore.threeBytes_spec mem012_before, by decide, ?_⟩
  have h := mem012_run
  split at h
  · rename_i v m' hex
    have hsem := memmoveExec_sound hex ge
    have hv : v = .Vptr 1 1 := by
      cases hsem; rfl
    subst hv
    simp only [beq_iff_eq] at h
    exact ⟨m', hsem, LibcStore.threeBytes_spec h⟩
  · cases h

end LibcMemmove
end SafeCompCert
