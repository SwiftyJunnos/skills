/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcOutput

/-!
# `putchar` as an external-call specification

C11 7.21.7.8 / 7.21.7.3: `int putchar(int c)` writes the character `c`,
converted to `unsigned char`, to `stdout`, and returns the character
written.

The exporter compiles a call to `putchar` declared by `<stdio.h>` on x86-64
to `EF_external "putchar" (sig (xint) xint (cc none f f))` (`putcharSig`):
an ordinary exact table entry.

`PutcharSem = LibcOutput.OutputSem putcharRet PutcharOut`:

* the argument is `Vint c`; the written byte is `(unsigned char) c`, the low
  8 bits of `c`;
* one event `Event_syscall "stdout" [EVint byte] (EVint 1)` (the common output
  event), result `Vint byte`: the written character as an `unsigned char`
  converted to `int` (`0 … 255`), memory unchanged.

Otherwise (an argument that is not a `Vint`, e.g. `Vundef`) there is no
transition: the call is stuck.  Output errors (`EOF`) are not modelled.

* `putcharSem_props : FunPropsDet PutcharSem putcharSig`;
* `putcharExec` with `putcharExec_sound` / `putcharExec_complete`;
* `putchar_nonvacuous`: `putchar(0x141)` writes `A` (65) and returns 65;
  `putchar(-1)` writes the byte 255 and returns 255; `putchar` on a `long`
  value is stuck.
-/

namespace SafeCompCert
namespace LibcPutchar

open CompCert
open ExternalDeterminacy
open LibcExtSpec
open LibcOutput

/-- `(sig (xint) xint (cc none f f))`. -/
def putcharSig : Signature := ⟨[.Xint], .Xint, ccDefault⟩

/-- `(unsigned char) c`. -/
def toUChar (c : Wrd 32) : Byte := Wrd.repr 8 (Wrd.unsigned c)

/-- What `putchar` writes. -/
inductive PutcharOut : List Val → Mem → List Byte → Prop where
  | intro (c : Wrd 32) (m : Mem) : PutcharOut [.Vint c] m [toUChar c]

/-- The result of `putchar`: the written character, as an `unsigned char`
converted to `int`. -/
def putcharRet : List Byte → Int
  | [c] => Wrd.unsigned c
  | _ => 0

/-- The relational specification of `putchar`. -/
abbrev PutcharSem : ExtcallSem := OutputSem putcharRet PutcharOut

/-- The table entry. -/
def putcharSpec : FunSpec := ⟨"putchar", putcharSig, PutcharSem⟩

theorem putchar_outProps : OutProps PutcharOut where
  det := by
    intro _ _ _ _ h h'
    cases h; cases h'; rfl
  inject := by
    intro f vargs m m' vargs' bs _ _ hargs h
    cases h with
    | intro c m =>
    cases hargs with
    | cons hv hnil =>
    cases hnil
    cases hv
    exact .intro c m'
  memExtends := by
    intro vargs m m' vargs' bs _ hargs h
    cases h with
    | intro c m =>
    cases hargs with
    | cons hv hnil =>
    cases hnil
    cases hv
    exact .intro c m'

theorem putcharSem_props : FunPropsDet PutcharSem putcharSig :=
  outputSem_props putchar_outProps rfl

/-! ## Executable version -/

/-- The executable output relation of `putchar` (`fuel` is not used). -/
def putcharOut (_fuel : Nat) (vargs : List Val) (_m : Mem) : Option (List Byte) :=
  match vargs with
  | [.Vint c] => some [toUChar c]
  | _ => none

/-- The executable `putchar`. -/
def putcharExec : Nat → List Val → Mem → Option (Trace × Val × Mem) :=
  outputExec putcharRet putcharOut

theorem putcharOut_sound {fuel : Nat} {vargs : List Val} {m : Mem} {bs : List Byte}
    (h : putcharOut fuel vargs m = some bs) : PutcharOut vargs m bs := by
  unfold putcharOut at h
  split at h
  · cases h; exact .intro _ m
  · cases h

theorem putcharOut_complete {vargs : List Val} {m : Mem} {bs : List Byte}
    (h : PutcharOut vargs m bs) :
    ∃ N : Nat, ∀ fuel, N < fuel → putcharOut fuel vargs m = some bs := by
  cases h with
  | intro c m => exact ⟨0, fun _ _ => rfl⟩

theorem putcharExec_sound {fuel : Nat} {vargs : List Val} {m : Mem} {t : Trace} {v : Val}
    {m' : Mem} (h : putcharExec fuel vargs m = some (t, v, m')) (ge : Senv) :
    PutcharSem ge vargs m t v m' :=
  outputExec_sound (Out := PutcharOut) (fun _ _ _ _ h => putcharOut_sound h) h ge

theorem putcharExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val}
    {m' : Mem} (h : PutcharSem ge vargs m t v m') :
    ∃ N : Nat, ∀ fuel, N < fuel → putcharExec fuel vargs m = some (t, v, m') :=
  outputExec_complete (Out := PutcharOut) (fun _ _ _ h => putcharOut_complete h) h

/-! ## Non-vacuity -/

theorem putchar_A : putcharExec 1 [.Vint (Wrd.repr 32 0x141)] Mem.empty =
    some ([outEvent [65]], .Vint (Wrd.repr 32 65), Mem.empty) := by
  simp only [putcharExec, outputExec, putcharOut]
  rfl

theorem putchar_m1 : putcharExec 1 [.Vint (Wrd.repr 32 (-1))] Mem.empty =
    some ([outEvent [255]], .Vint (Wrd.repr 32 255), Mem.empty) := by
  simp only [putcharExec, outputExec, putcharOut]
  rfl

/-- **Non-vacuity**: on the (well-formed) empty memory, `putchar(0x141)`
writes `A` and returns 65, `putchar(-1)` writes the byte 255 and returns 255,
and `putchar` on a `long` value has no transition. -/
theorem putchar_nonvacuous (ge : Senv) :
    Mem.Wf Mem.empty ∧
      PutcharSem ge [.Vint (Wrd.repr 32 0x141)] Mem.empty [outEvent [65]]
        (.Vint (Wrd.repr 32 65)) Mem.empty ∧
      PutcharSem ge [.Vint (Wrd.repr 32 (-1))] Mem.empty [outEvent [255]]
        (.Vint (Wrd.repr 32 255)) Mem.empty ∧
      ∀ t v m', ¬ PutcharSem ge [.Vlong (Wrd.repr 64 65)] Mem.empty t v m' :=
  ⟨Mem.wf_empty, putcharExec_sound putchar_A ge, putcharExec_sound putchar_m1 ge,
    fun _ _ _ h => by cases h with | intro _ hout _ => cases hout⟩

end LibcPutchar
end SafeCompCert
