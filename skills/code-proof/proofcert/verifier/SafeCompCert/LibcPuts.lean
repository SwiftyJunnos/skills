/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcOutput

/-!
# `puts` as an external-call specification

C11 7.21.7.9: `int puts(const char *s)` writes the string `s` and a
new-line character to `stdout`; the terminating null character is not
written.  It returns a non-negative value on success.

The exporter compiles a call to `puts` declared by `<stdio.h>` on x86-64 to
`EF_external "puts" (sig (xptr) xint (cc none f f))` (`putsSig`); `puts` is
not variadic, so it is an ordinary exact table entry.

`PutsSem = LibcOutput.OutputSem byteCount PutsOut`:

* the argument is `Vptr b ofs` and `s` is a C string there (`CStr`: readable
  non-zero `Byte`s up to a readable `Byte 0`, the precondition of `strlen`);
* the written bytes are the bytes of `s` followed by `'\n'` (10);
* one event `Event_syscall "stdout" (written bytes as EVint) (EVint n)`, result
  `Vint n` with `n` the number of bytes written (`strlen(s) + 1`; glibc's
  value), memory unchanged.

Otherwise (non-pointer argument, unreadable byte, `Undef` or pointer
fragment before the terminator, more than `INT_MAX` bytes) there is no
transition: the call is stuck.

* `putsSem_props : FunPropsDet PutsSem putsSig`;
* `putsExec` with `putsExec_sound` / `putsExec_complete`;
* `puts_nonvacuous`: on a well-formed memory holding `"hi"`, `puts` emits the
  bytes `h i \n` and returns 3.
-/

namespace SafeCompCert
namespace LibcPuts

open CompCert
open ExternalDeterminacy
open LibcExtSpec
open LibcOutput

/-- `(sig (xptr) xint (cc none f f))`. -/
def putsSig : Signature := ⟨[.Xptr], .Xint, ccDefault⟩

/-- What `puts` writes. -/
inductive PutsOut : List Val → Mem → List Byte → Prop where
  | intro (b : Block) (ofs : Ptrofs) (m : Mem) (cs : List Byte) :
      CStr m b (Ptrofs.unsigned ofs) cs → PutsOut [.Vptr b ofs] m (cs ++ [10])

/-- The relational specification of `puts`. -/
abbrev PutsSem : ExtcallSem := OutputSem byteCount PutsOut

/-- The table entry. -/
def putsSpec : FunSpec := ⟨"puts", putsSig, PutsSem⟩

theorem puts_outProps : OutProps PutsOut where
  det := by
    intro _ _ _ _ h h'
    cases h with
    | intro b ofs m cs hs =>
    cases h' with
    | intro _ _ _ cs' hs' =>
    rw [cstr_unique hs hs']
  inject := by
    intro f vargs m m' vargs' bs hm hwf hargs h
    cases h with
    | intro b ofs m cs hs =>
    cases hargs with
    | cons hv hnil =>
    cases hnil
    cases hv with
    | ptr _ _ b' ofs' δ hmap hofs =>
    exact .intro b' ofs' m' cs (cstr_inject hm hwf (.ptr _ _ _ _ δ hmap hofs) hs)
  memExtends := by
    intro vargs m m' vargs' bs hext hargs h
    cases h with
    | intro b ofs m cs hs =>
    cases hargs with
    | cons hv hnil =>
    cases hnil
    cases hv
    exact .intro b ofs m' cs (cstr_extends hext hs)

theorem putsSem_props : FunPropsDet PutsSem putsSig := outputSem_props puts_outProps rfl

/-! ## Executable version -/

/-- The executable output relation of `puts`. -/
def putsOut (fuel : Nat) (vargs : List Val) (m : Mem) : Option (List Byte) :=
  match vargs with
  | [.Vptr b ofs] => (readStr m b fuel (Ptrofs.unsigned ofs)).map (· ++ [10])
  | _ => none

/-- The executable `puts`: trace, result and memory, or `none` when the
relation has no transition (within `fuel` bytes). -/
def putsExec : Nat → List Val → Mem → Option (Trace × Val × Mem) :=
  outputExec byteCount putsOut

theorem putsOut_sound {fuel : Nat} {vargs : List Val} {m : Mem} {bs : List Byte}
    (h : putsOut fuel vargs m = some bs) : PutsOut vargs m bs := by
  unfold putsOut at h
  split at h
  · rename_i b ofs
    cases hr : readStr m b fuel (Ptrofs.unsigned ofs) with
    | none => rw [hr] at h; cases h
    | some cs =>
        rw [hr] at h; cases h
        exact .intro b ofs m cs ((readStr_iff _ _ _ _ _).mp hr).1
  · cases h

theorem putsOut_complete {vargs : List Val} {m : Mem} {bs : List Byte}
    (h : PutsOut vargs m bs) : ∃ N : Nat, ∀ fuel, N < fuel → putsOut fuel vargs m = some bs := by
  cases h with
  | intro b ofs m cs hs =>
      refine ⟨cs.length, fun fuel hf => ?_⟩
      simp only [putsOut, (readStr_iff _ _ _ _ _).mpr ⟨hs, hf⟩, Option.map_some]

theorem putsExec_sound {fuel : Nat} {vargs : List Val} {m : Mem} {t : Trace} {v : Val}
    {m' : Mem} (h : putsExec fuel vargs m = some (t, v, m')) (ge : Senv) :
    PutsSem ge vargs m t v m' :=
  outputExec_sound (Out := PutsOut) (fun _ _ _ _ h => putsOut_sound h) h ge

theorem putsExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val}
    {m' : Mem} (h : PutsSem ge vargs m t v m') :
    ∃ N : Nat, ∀ fuel, N < fuel → putsExec fuel vargs m = some (t, v, m') :=
  outputExec_complete (Out := PutsOut) (fun _ _ _ h => putsOut_complete h) h

/-! ## Non-vacuity -/

/-- Block 1 holds `"hi"`: bytes 104, 105, 0. -/
def memHi : Mem := memOf [104, 105, 0]

theorem memHi_wf : Mem.Wf memHi := memOf_wf _ (by decide +kernel)

theorem memHi_puts : putsExec 4 [.Vptr 1 0] memHi =
    some ([outEvent [104, 105, 10]], .Vint (Wrd.repr 32 3), memHi) := by
  have h : putsOut 4 [.Vptr 1 0] memHi = some [104, 105, 10] := by decide +kernel
  simp only [putsExec, outputExec, h]
  rfl

/-- **Non-vacuity**: on a well-formed memory, `puts("hi")` writes `h i \n`
and returns 3. -/
theorem puts_nonvacuous (ge : Senv) :
    Mem.Wf memHi ∧
      PutsSem ge [.Vptr 1 0] memHi [outEvent [104, 105, 10]] (.Vint (Wrd.repr 32 3))
        memHi :=
  ⟨memHi_wf, putsExec_sound memHi_puts ge⟩

end LibcPuts
end SafeCompCert
