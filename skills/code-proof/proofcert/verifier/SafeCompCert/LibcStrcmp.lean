/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcScan

/-!
# `strcmp` as an external-call specification

C11 7.24.4.2: `int strcmp(const char *s1, const char *s2)` compares the
string pointed to by `s1` to the string pointed to by `s2`, and returns an
integer greater than, equal to, or less than zero.  C11 7.24.4p1: the sign is
that of the difference between the first pair of differing characters, both
interpreted as `unsigned char`.

The exporter compiles a call to `strcmp` declared by `<string.h>` on x86-64
to `EF_external "strcmp" (sig (xptr xptr) xint (cc none f f))` (`strcmpSig`).

`StrcmpSem`:

* the arguments are `Vptr b₁ o₁` and `Vptr b₂ o₂`;
* both arguments must be strings: their characters up to and including the
  terminating `0` must be readable `Byte` memvals (`LibcScan.Terminated`, as
  for `strlen`), even when they differ before the end;
* the pairs of characters at index `0, 1, …` of both strings are compared in
  order until the first pair whose characters differ or are both `0`
  (`LibcScan.Found` with `cmpStop`);
* the result is `Vint (x₁ - x₂)`, where `x₁, x₂` is the last pair read, as
  `unsigned char` (so `0` when both strings are equal);
* the memory is unchanged, no event.

**Value convention.**  The one of `memcmp` (`LibcMemcmp.cmpBytes`): the
difference of the first differing characters as `unsigned char`
(`-255 … 255`), as observed with glibc 2.34 on x86-64.  C fixes only the
sign; other implementations may return other magnitudes, and the guarantee
of the headline theorem holds relative to this convention.

Otherwise (a non-pointer argument such as `NULL`, an unterminated array, an
out-of-bounds or freed location, a non-`Byte` memval in either string
before its terminator) there is no transition: the call is stuck, which
counts as unsafe.  C11 7.24.4.2 requires two strings, so comparing an
unterminated array is undefined even when it differs from the other string
before its end.  The `Byte` requirement is stricter than C, which reads the
object representation.

Results:

* `strcmpSem_props : LibcExtSpec.FunPropsDet StrcmpSem strcmpSig`;
* `strcmpExec` (fuel-bounded) with `strcmpExec_sound` / `strcmpExec_complete`;
* `strcmp_nonvacuous`: on `LibcScan.memAB` (`"ab"`, then `'b'` and an
  uninitialized byte), `strcmp(p, p + 1)` returns `-1` (`'a' - 'b'`),
  `strcmp(p + 2, p + 2)` returns `0`, and `strcmp(p + 1, p + 3)` is stuck (it
  compares `'b'` with `'b'`, then reaches the uninitialized byte: the
  stricter-than-C `Byte` rule);
* `strcmp_ub_stuck`: undefined in C, stuck here: `strcmp(q, p)` and
  `strcmp(p, q)` with `q` the one-byte unterminated array `{'b'}` (block 2
  of `memAB`), although `'b'` and `'a'` differ at index 0, and
  `strcmp(NULL, p)`.
-/

namespace SafeCompCert
namespace LibcStrcmp

open CompCert
open ExternalDeterminacy
open LibcExtSpec
open LibcScan

/-- The CompCert signature of `int strcmp(const char *, const char *)` on
x86-64, as produced by the exporter: `(sig (xptr xptr) xint (cc none f f))`. -/
def strcmpSig : Signature := ⟨[.Xptr, .Xptr], .Xint, ccDefault⟩

/-- The comparison stops on a differing pair or on a common terminator. -/
def cmpStop (p : Byte × Byte) : Bool := p.1 != p.2 || p.1 == 0

/-- The result: the difference of the two characters as `unsigned char`. -/
def diff (p : Byte × Byte) : Val := .Vint (Wrd.repr 32 (Wrd.unsigned p.1 - Wrd.unsigned p.2))

/-- The relational specification of `strcmp`. -/
inductive StrcmpSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | intro (b₁ : Block) (o₁ : Ptrofs) (b₂ : Block) (o₂ : Ptrofs) (m : Mem)
      (xs : List (Byte × Byte)) (p : Byte × Byte) :
      Terminated m b₁ (Ptrofs.unsigned o₁) →
      Terminated m b₂ (Ptrofs.unsigned o₂) →
      Found (readPair m b₁ (Ptrofs.unsigned o₁) b₂ (Ptrofs.unsigned o₂)) cmpStop xs p →
      StrcmpSem ge [.Vptr b₁ o₁, .Vptr b₂ o₂] m E0 (diff p) m

/-- The table entry. -/
def strcmpSpec : FunSpec := ⟨"strcmp", strcmpSig, StrcmpSem⟩

/-! ## The obligations -/

theorem strcmp_injectWf : ExtcallInjectWf StrcmpSem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ _ hcall hm hargs hwf hwf'
  cases hcall with
  | intro b₁ o₁ b₂ o₂ m xs p hs₁ hs₂ hf =>
  cases hargs with
  | cons hp₁ ht =>
  cases ht with
  | cons hp₂ hnil =>
  cases hnil
  cases hp₁ with
  | ptr _ _ tb₁ to₁ d₁ hm₁ ho₁ =>
  cases hp₂ with
  | ptr _ _ tb₂ to₂ d₂ hm₂ ho₂ =>
  obtain ⟨⟨y₁, y₂⟩, hy⟩ := found_rd0 hf
  obtain ⟨hy₁, hy₂⟩ := readPair_iff.mp hy
  have ha₁ := addr_of_perm hwf hm o₁ to₁ hm₁ ho₁ (readByte_perm0 hy₁)
  have ha₂ := addr_of_perm hwf hm o₂ to₂ hm₂ ho₂ (readByte_perm0 hy₂)
  have hf' : Found (readPair m₁' tb₁ (Ptrofs.unsigned to₁) tb₂ (Ptrofs.unsigned to₂))
      cmpStop xs p := by
    rw [ha₁, ha₂]; exact found_mono (readPair_inject hm hm₁ hm₂) hf
  have hs₁' : Terminated m₁' tb₁ (Ptrofs.unsigned to₁) := by
    rw [ha₁]; exact terminated_inject hm hm₁ hs₁
  have hs₂' : Terminated m₁' tb₂ (Ptrofs.unsigned to₂) := by
    rw [ha₂]; exact terminated_inject hm hm₂ hs₂
  exact ⟨f, _, m₁', .intro tb₁ to₁ tb₂ to₂ m₁' xs p hs₁' hs₂' hf', .int _, hm,
    Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _, MemInj.incr_refl f,
    injectSeparated_refl f m₁ m₁', hwf, hwf'⟩

theorem strcmp_memExtends : ExtcallMemExtends StrcmpSem := by
  intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
  cases hcall with
  | intro b₁ o₁ b₂ o₂ m xs p hs₁ hs₂ hf =>
  cases hargs with
  | cons hp₁ ht =>
  cases ht with
  | cons hp₂ hnil =>
  cases hnil
  cases hp₁
  cases hp₂
  exact ⟨_, m₁', .intro b₁ o₁ b₂ o₂ m₁' xs p (terminated_extends hext hs₁)
    (terminated_extends hext hs₂) (found_mono (readPair_extends hext) hf),
    .refl _, hext⟩

theorem strcmpSem_props : FunPropsDet StrcmpSem strcmpSig where
  nextblock := by
    intro _ _ _ _ _ _ h; cases h; exact Nat.le_refl _
  inject := strcmp_injectWf
  preservesWf := by
    intro _ _ _ _ _ _ h hw; cases h; exact hw
  wellTyped := by
    intro _ _ _ _ _ _ h; cases h; rfl
  maxPerm := by
    intro _ _ _ _ _ _ h _ _ _ _ hp; cases h; exact hp
  readonly := by
    intro _ _ _ _ _ _ _ _ _ _ h _ _ hl _; cases h; exact hl
  memExtends := strcmp_memExtends
  singleEvents := by
    intro _ _ _ _ _ _ h; cases h; simp [E0]
  determinate := by
    intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁ with
    | intro b₁ o₁ b₂ o₂ m xs p _ _ hf =>
    cases h₂ with
    | intro _ _ _ _ _ xs' p' _ _ hf' =>
    obtain ⟨rfl, rfl⟩ := found_unique hf hf'
    exact ⟨rfl, rfl, rfl⟩

/-! ## Executable version -/

/-- The executable `strcmp`, comparing at most `fuel` pairs. -/
def strcmpExec (fuel : Nat) (vargs : List Val) (m : Mem) : Option (Val × Mem) :=
  match vargs with
  | [.Vptr b₁ o₁, .Vptr b₂ o₂] =>
      if termCheck m b₁ (Ptrofs.unsigned o₁) fuel && termCheck m b₂ (Ptrofs.unsigned o₂) fuel then
        match scan (readPair m b₁ (Ptrofs.unsigned o₁) b₂ (Ptrofs.unsigned o₂)) cmpStop fuel 0 with
        | some (_, some p) => some (diff p, m)
        | _ => none
      else none
  | _ => none

theorem strcmpExec_sound {fuel : Nat} {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : strcmpExec fuel vargs m = some (v, m')) (ge : Senv) :
    StrcmpSem ge vargs m E0 v m' := by
  unfold strcmpExec at h
  split at h
  · rename_i b₁ o₁ b₂ o₂
    split at h
    · rename_i ht
      obtain ⟨ht₁, ht₂⟩ := Bool.and_eq_true_iff.mp ht
      split at h
      · rename_i xs p hs
        cases h
        exact .intro b₁ o₁ b₂ o₂ m xs p (termCheck_sound ht₁) (termCheck_sound ht₂)
          ((scan_found _ _).mp hs).1
      · cases h
    · cases h
  · cases h

/-- Completeness: every transition is computed, by any fuel larger than the
lengths of both strings. -/
theorem strcmpExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : StrcmpSem ge vargs m t v m') :
    t = E0 ∧ ∃ n : Nat, ∀ fuel, n < fuel → strcmpExec fuel vargs m = some (v, m') := by
  cases h with
  | intro b₁ o₁ b₂ o₂ m xs p hs₁ hs₂ hf =>
      obtain ⟨n₁, hn₁⟩ := termCheck_complete hs₁
      obtain ⟨n₂, hn₂⟩ := termCheck_complete hs₂
      refine ⟨rfl, max xs.length (max n₁ n₂), fun fuel hlt => ?_⟩
      simp only [strcmpExec, hn₁ fuel (by omega), hn₂ fuel (by omega), Bool.and_self,
        ↓reduceIte]
      rw [(scan_found _ _).mpr ⟨hf, by omega⟩]

/-! ## Non-vacuity -/

theorem memAB_lt : (strcmpExec 5 [.Vptr 1 0, .Vptr 1 1] memAB).map
    (fun r => Val.eq r.1 (.Vint (Wrd.repr 32 (-1)))) = some true := by
  decide +kernel

theorem memAB_eq : (strcmpExec 5 [.Vptr 1 2, .Vptr 1 2] memAB).map
    (fun r => Val.eq r.1 (.Vint 0)) = some true := by
  decide +kernel

/-- `strcmp(p + 1, p + 3)` compares `'b'` with `'b'`, then `0` with the
uninitialized byte. -/
theorem memAB_undef : scan (readPair memAB 1 1 1 3) cmpStop 5 0 = none := by
  decide +kernel

theorem sem_of_exec {fuel : Nat} {vargs : List Val} {m : Mem} {v : Val}
    (h : (strcmpExec fuel vargs m).map (fun r => Val.eq r.1 v) = some true) (ge : Senv) :
    StrcmpSem ge vargs m E0 v m := by
  obtain ⟨m', hm'⟩ := exec_val h
  have hsem := strcmpExec_sound hm' ge
  have : m' = m := by cases hsem; rfl
  rw [this] at hsem
  exact hsem

/-- **Non-vacuity**: on a well-formed memory holding `"ab"`, then `'b'` and an
uninitialized byte, `strcmp(p, p + 1)` returns `-1` and `strcmp(p + 2, p + 2)`
returns `0`, memory unchanged; `strcmp(p + 1, p + 3)` has no transition. -/
theorem strcmp_nonvacuous (ge : Senv) :
    Mem.Wf memAB ∧
      StrcmpSem ge [.Vptr 1 0, .Vptr 1 1] memAB E0 (.Vint (Wrd.repr 32 (-1))) memAB ∧
      StrcmpSem ge [.Vptr 1 2, .Vptr 1 2] memAB E0 (.Vint 0) memAB ∧
      ∀ v m', ¬ StrcmpSem ge [.Vptr 1 1, .Vptr 1 3] memAB E0 v m' := by
  refine ⟨memAB_wf, sem_of_exec memAB_lt ge, sem_of_exec memAB_eq ge, ?_⟩
  intro v m' h
  cases h with
  | intro _ _ _ _ _ xs p _ _ hf => exact scan_none_not_found memAB_undef hf

/-- **Undefined behaviour is stuck**: `strcmp` with the unterminated array
`q = {'b'}` (block 2 of `memAB`) as either argument, against the string `p`
(`"ab"`), although the first characters differ (C11 7.24.4.2 requires two
strings), and `strcmp(NULL, p)`, have no transition. -/
theorem strcmp_ub_stuck (ge : Senv) :
    (∀ v m', ¬ StrcmpSem ge [.Vptr 2 0, .Vptr 1 0] memAB E0 v m') ∧
      (∀ v m', ¬ StrcmpSem ge [.Vptr 1 0, .Vptr 2 0] memAB E0 v m') ∧
      (∀ m v m', ¬ StrcmpSem ge [Val.Vnullptr, .Vptr 1 0] m E0 v m') := by
  have hq : scan (readByte memAB 2 0) nulStop 5 0 = none := by decide +kernel
  refine ⟨fun v m' h => ?_, fun v m' h => ?_, fun m v m' h => ?_⟩
  · cases h with
    | intro _ _ _ _ _ _ _ hs _ _ => exact not_terminated hq hs
  · cases h with
    | intro _ _ _ _ _ _ _ _ hs _ => exact not_terminated hq hs
  · cases h

end LibcStrcmp
end SafeCompCert
