/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcStore
import SafeCompCert.LibcMemcpy

/-!
# `memset` as an external-call specification

C11 7.24.6.1: `void *memset(void *s, int c, size_t n)` copies the value of
`c` (converted to an `unsigned char`) into each of the first `n` characters of
the object pointed to by `s`, and returns `s`.  C11 7.24.1p2: even when `n` is
zero, the pointer argument must have a valid value.

The exporter compiles a call to `memset` declared by `<string.h>` on x86-64 to
`EF_external "memset" (sig (xptr xint xlong) xptr (cc none f f))`
(`memsetSig`).

`MemsetSem`:

* the arguments are `Vptr bd od` (destination), `Vint c` and `Vlong n` (size,
  read as `unsigned n`);
* the pointer is weakly valid, also when `n = 0`;
* the `n` memvals `Byte (c mod 256)` are written at the destination with
  `Mem.storebytes`, so the whole range `[od, od + n)` must be writable;
* the result is `Vptr bd od`, no event.

When a premise fails there is no transition: the call is stuck, which counts
as unsafe.  As for `memcpy`, a weakly valid pointer (one past the end of a
block, or into a read-only block) is accepted when `n = 0`.

Limitation (it comes from `EF_free`, not from `memset`): `free` reads the
block size from the 8 bytes before the pointer, and zero bytes read as the
size `0`.  After `memset(p, 0, 16)` on a block returned by `malloc`, every
8-aligned interior pointer passes that check, so `free(p + 8)` has a
transition that frees bytes `[0, 8)` of the block, although C11 7.22.3.3p2
makes the call undefined.  See `LibcCalloc.calloc_interior_free` and
`LibcCalloc.store_interior_free` (the same with ordinary stores of zero).

Results:

* `memsetSem_props : LibcExtSpec.FunPropsDet MemsetSem memsetSig`;
* `memsetExec` with `memsetExec_sound` / `memsetExec_complete`;
* `memset_nonvacuous`: on a well-formed memory holding `0, 1, 2`,
  `memset(p, 263, 2)` gives `7, 7, 2` (`263 mod 256 = 7`).
-/

namespace SafeCompCert
namespace LibcMemset

open CompCert
open ExternalDeterminacy
open LibcExtSpec
open LibcRealloc (MemStep InjPost)

/-- The CompCert signature of `void *memset(void *, int, size_t)` on x86-64,
as produced by the exporter: `(sig (xptr xint xlong) xptr (cc none f f))`. -/
def memsetSig : Signature := ⟨[.Xptr, .Xint, .Xlong], .Xptr, ccDefault⟩

/-- `c` converted to an `unsigned char`. -/
def fillByte (c : I32) : Byte := Wrd.repr 8 (Wrd.unsigned c)

/-- The memvals written by `memset(s, c, n)`. -/
def fillBytes (c : I32) (n : I64) : List Memval :=
  (List.replicate (Wrd.unsigned n).toNat (fillByte c)).map Memval.Byte

/-- The relational specification of `memset`. -/
inductive MemsetSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | intro (bd : Block) (od : Ptrofs) (c : I32) (n : I64) (m m' : Mem) :
      Mem.weakValidPointer m bd (Ptrofs.unsigned od) = true →
      Mem.storebytes m bd (Ptrofs.unsigned od) (fillBytes c n) = some m' →
      MemsetSem ge [.Vptr bd od, .Vint c, .Vlong n] m E0 (.Vptr bd od) m'

/-- The table entry. -/
def memsetSpec : FunSpec := ⟨"memset", memsetSig, MemsetSem⟩

/-! ## The obligations -/

theorem memsetStep {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val} {m' : Mem}
    (h : MemsetSem ge vargs m t v m') : MemStep m m' := by
  cases h with
  | intro bd od c n m m' hvd hs =>
      exact LibcStore.storeStep (fun hw => LibcStore.weakValid_pos hw hvd) hs

theorem memset_injectWf : ExtcallInjectWf MemsetSem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ _ hcall hm hargs hwf hwf'
  cases hcall with
  | intro bd od c n m m' hvd hst =>
  cases hargs with
  | cons hd ht =>
  cases ht with
  | cons hc ht =>
  cases ht with
  | cons hn hnil =>
  cases hnil
  cases hn
  cases hc
  cases hd with
  | ptr _ _ tbd tod dd hmd hod =>
  have hvd' := Mem.weakValidPointer_inject hwf hm hmd hod hvd
  have had := LibcStore.weakValid_addr hwf hm od tod hmd hod hvd
  obtain ⟨tm₂, hts, hpost⟩ := LibcStore.storebytes_injPost hm hwf hwf'
    (LibcStore.weakValid_pos hwf hvd) (LibcStore.weakValid_pos hwf' hvd') hmd hst
    (LibcStore.injectList_bytes f _)
  rw [← had] at hts
  exact ⟨f, _, tm₂, .intro tbd tod c n m₁' tm₂ hvd' hts, .ptr _ _ _ _ _ hmd hod, hpost⟩

theorem memset_memExtends : ExtcallMemExtends MemsetSem := by
  intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
  cases hcall with
  | intro bd od c n m m' hvd hst =>
  cases hargs with
  | cons hd ht =>
  cases ht with
  | cons hc ht =>
  cases ht with
  | cons hn hnil =>
  cases hnil
  cases hd
  cases hc
  cases hn
  obtain ⟨tm₂, hts, hext'⟩ :=
    Mem.storebytesExtends hext hst (LibcStore.injectList_bytes MemInj.id _)
  exact ⟨_, tm₂, .intro bd od c n m₁' tm₂ (LibcMemcpy.weakValidPointer_extends hext hvd) hts,
    .refl _, hext'⟩

theorem memsetSem_props : FunPropsDet MemsetSem memsetSig where
  nextblock _ _ _ _ _ _ h := (memsetStep h).nextblock
  inject := memset_injectWf
  preservesWf _ _ _ _ _ _ h := (memsetStep h).wf
  wellTyped := by
    intro _ _ _ _ _ _ h; cases h; rfl
  maxPerm _ _ _ _ _ _ h := (memsetStep h).maxPerm
  readonly _ _ _ _ _ _ b ofs size bytes h := (memsetStep h).readonly b ofs size bytes
  memExtends := memset_memExtends
  singleEvents := by
    intro _ _ _ _ _ _ h; cases h; simp [E0]
  determinate := by
    intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁ with
    | intro bd od c n m m' _ hs =>
    cases h₂ with
    | intro _ _ _ _ _ m₂ _ hs₂ =>
    rw [hs] at hs₂
    cases hs₂
    exact ⟨rfl, rfl, rfl⟩

/-! ## Executable version -/

/-- The executable `memset`: result value and memory, or `none` when the
relation has no transition. -/
def memsetExec (vargs : List Val) (m : Mem) : Option (Val × Mem) :=
  match vargs with
  | [.Vptr bd od, .Vint c, .Vlong n] =>
      if Mem.weakValidPointer m bd (Ptrofs.unsigned od) then
        match Mem.storebytes m bd (Ptrofs.unsigned od) (fillBytes c n) with
        | some m' => some (.Vptr bd od, m')
        | none => none
      else none
  | _ => none

/-- Soundness of the executable version. -/
theorem memsetExec_sound {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : memsetExec vargs m = some (v, m')) (ge : Senv) :
    MemsetSem ge vargs m E0 v m' := by
  unfold memsetExec at h
  split at h
  · rename_i bd od c n
    split at h
    · rename_i hvd
      cases hs : Mem.storebytes m bd (Ptrofs.unsigned od) (fillBytes c n) with
      | none => simp [hs] at h
      | some m'' =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .intro bd od c n m m'' hvd hs
    · cases h
  · cases h

/-- Completeness of the executable version. -/
theorem memsetExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : MemsetSem ge vargs m t v m') :
    t = E0 ∧ memsetExec vargs m = some (v, m') := by
  cases h with
  | intro bd od c n m m' hvd hs =>
      refine ⟨rfl, ?_⟩
      simp only [memsetExec, hvd, if_true, hs]

/-! ## Non-vacuity -/

/-- The call `memset(p, 263, 2)` with `p` the start of block `1`. -/
def argsS : List Val := [.Vptr 1 0, .Vint (Wrd.repr 32 263), .Vlong 2]

theorem mem012_run : (match memsetExec argsS LibcStore.mem012 with
    | some (_, m') => LibcStore.threeBytes m' == some (7, 7, 2)
    | none => false) = true := by
  decide +kernel

theorem mem012_before : LibcStore.threeBytes LibcStore.mem012 = some (0, 1, 2) := by
  decide +kernel

/-- **Non-vacuity**: on a well-formed memory holding `0, 1, 2`,
`memset(p, 263, 2)` returns `p` and leaves `7, 7, 2`: the first two bytes are
replaced with `263` converted to an `unsigned char`, the third is unchanged. -/
theorem memset_nonvacuous (ge : Senv) :
    Mem.Wf LibcStore.mem012 ∧
      Mem.loadbytes LibcStore.mem012 1 0 3 = some [.Byte 0, .Byte 1, .Byte 2] ∧
      ∃ m', MemsetSem ge argsS LibcStore.mem012 E0 (.Vptr 1 0) m' ∧
        Mem.loadbytes m' 1 0 3 = some [.Byte 7, .Byte 7, .Byte 2] := by
  refine ⟨LibcStore.mem012_wf, LibcStore.threeBytes_spec mem012_before, ?_⟩
  have h := mem012_run
  split at h
  · rename_i v m' hex
    have hsem := memsetExec_sound hex ge
    have hv : v = .Vptr 1 0 := by
      cases hsem; rfl
    subst hv
    simp only [beq_iff_eq] at h
    exact ⟨m', hsem, LibcStore.threeBytes_spec h⟩
  · cases h

end LibcMemset
end SafeCompCert
