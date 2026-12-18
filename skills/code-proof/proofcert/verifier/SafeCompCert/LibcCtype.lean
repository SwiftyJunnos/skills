/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcPure

/-!
# `tolower` and `toupper` as external-call specifications

C11 7.4p1: the argument of the `<ctype.h>` functions is an `int` whose value
is representable as an `unsigned char` or equals `EOF`; for any other value
the behaviour is undefined.  C11 7.4.2.1 / 7.4.2.2: `tolower` converts an
uppercase letter to the corresponding lowercase letter, `toupper` the
reverse; any other argument is returned unchanged.  In the `"C"` locale the
uppercase letters are `'A' … 'Z'` (65 … 90) and the lowercase letters
`'a' … 'z'` (97 … 122); `EOF` is `-1` with glibc.

The exporter compiles a call to `tolower` / `toupper` declared by
`<ctype.h>` on x86-64 to `EF_external "tolower" (sig (xint) xint (cc none f
f))` (`ctypeSig`, the same for both).

`tolowerFn` / `toupperFn`, used with `LibcPure.PureSem`:

* defined on `-1` (`EOF`) and on `0 … 255` (`inDomain`);
* `tolower` adds 32 to `65 … 90`, `toupper` subtracts 32 from `97 … 122`;
  every other value of the domain is returned unchanged (`EOF` included);
* outside the domain (C undefined behaviour) there is no transition: the
  call is stuck.

The `"C"` locale is the one a program is in until it calls `setlocale`;
`setlocale` is not specified, so no other locale can be reached.  Memory is
unchanged and no event is emitted.

Results: `tolowerSem_props`, `toupperSem_props`; the executable versions are
`LibcPure.pureExec tolowerFn` / `toupperFn` (`tolowerExec_sound`, …);
`tolower_nonvacuous`, `toupper_nonvacuous` (two results, one stuck call each).
-/

namespace SafeCompCert
namespace LibcCtype

open CompCert
open LibcExtSpec
open LibcPure

/-- The CompCert signature of `int tolower(int)` and `int toupper(int)` on
x86-64, as produced by the exporter: `(sig (xint) xint (cc none f f))`. -/
def ctypeSig : Signature := ⟨[.Xint], .Xint, ccDefault⟩

/-- The arguments C defines: `EOF` (`-1`) and the values of an
`unsigned char`. -/
def inDomain (a : I32) : Bool :=
  decide (Wrd.signed a = -1) || decide (0 ≤ Wrd.signed a ∧ Wrd.signed a ≤ 255)

/-- `tolower` in the `"C"` locale. -/
def tolowerFn (a : I32) : Option I32 :=
  if inDomain a then
    some (if 65 ≤ Wrd.signed a ∧ Wrd.signed a ≤ 90 then a + 32 else a)
  else none

/-- `toupper` in the `"C"` locale. -/
def toupperFn (a : I32) : Option I32 :=
  if inDomain a then
    some (if 97 ≤ Wrd.signed a ∧ Wrd.signed a ≤ 122 then a - 32 else a)
  else none

/-- The table entries. -/
def tolowerSpec : FunSpec := ⟨"tolower", ctypeSig, PureSem tolowerFn⟩
def toupperSpec : FunSpec := ⟨"toupper", ctypeSig, PureSem toupperFn⟩

theorem tolowerSem_props : FunPropsDet (PureSem tolowerFn) ctypeSig :=
  pureSem_props tolowerFn ctypeSig (fun _ _ _ => rfl)

theorem toupperSem_props : FunPropsDet (PureSem toupperFn) ctypeSig :=
  pureSem_props toupperFn ctypeSig (fun _ _ _ => rfl)

theorem tolowerExec_sound {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : pureExec tolowerFn vargs m = some (v, m')) (ge : Senv) :
    PureSem tolowerFn ge vargs m E0 v m' := pureExec_sound h ge

theorem tolowerExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : PureSem tolowerFn ge vargs m t v m') :
    t = E0 ∧ pureExec tolowerFn vargs m = some (v, m') := pureExec_complete h

theorem toupperExec_sound {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : pureExec toupperFn vargs m = some (v, m')) (ge : Senv) :
    PureSem toupperFn ge vargs m E0 v m' := pureExec_sound h ge

theorem toupperExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : PureSem toupperFn ge vargs m t v m') :
    t = E0 ∧ pureExec toupperFn vargs m = some (v, m') := pureExec_complete h

/-! ## Non-vacuity -/

/-- **Non-vacuity** of `tolower`: `tolower('A')` is `'a'`, `tolower(EOF)` is
`EOF`, and `tolower(256)` (undefined in C) has no transition. -/
theorem tolower_nonvacuous (ge : Senv) :
    Mem.Wf Mem.empty ∧
      PureSem tolowerFn ge [.Vint 65] Mem.empty E0 (.Vint 97) Mem.empty ∧
      PureSem tolowerFn ge [.Vint (-1)] Mem.empty E0 (.Vint (-1)) Mem.empty ∧
      ∀ v m', ¬ PureSem tolowerFn ge [.Vint 256] Mem.empty E0 v m' :=
  ⟨Mem.wf_empty, .intro _ _ _ (by decide +kernel), .intro _ _ _ (by decide +kernel),
    fun _ _ => pureSem_stuck (by decide +kernel)⟩

/-- **Non-vacuity** of `toupper`: `toupper('a')` is `'A'`, `toupper('1')` is
`'1'`, and `toupper(-2)` (undefined in C) has no transition. -/
theorem toupper_nonvacuous (ge : Senv) :
    Mem.Wf Mem.empty ∧
      PureSem toupperFn ge [.Vint 97] Mem.empty E0 (.Vint 65) Mem.empty ∧
      PureSem toupperFn ge [.Vint 49] Mem.empty E0 (.Vint 49) Mem.empty ∧
      ∀ v m', ¬ PureSem toupperFn ge [.Vint (-2)] Mem.empty E0 v m' :=
  ⟨Mem.wf_empty, .intro _ _ _ (by decide +kernel), .intro _ _ _ (by decide +kernel),
    fun _ _ => pureSem_stuck (by decide +kernel)⟩

end LibcCtype
end SafeCompCert
