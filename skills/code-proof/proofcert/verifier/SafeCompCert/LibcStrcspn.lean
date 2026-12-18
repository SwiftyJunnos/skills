/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcScan

/-!
# `strcspn` as an external-call specification

C11 7.24.5.3: `size_t strcspn(const char *s1, const char *s2)` computes the
length of the maximum initial segment of the string pointed to by `s1` which
consists entirely of characters not from the string pointed to by `s2`.

The exporter compiles a call to `strcspn` declared by `<string.h>` on x86-64
to `EF_external "strcspn" (sig (xptr xptr) xlong (cc none f f))`
(`strcspnSig`).

`StrcspnSem`, with arguments `Vptr b₁ o₁` and `Vptr b₂ o₂`:

* both arguments must be strings: their characters up to and including the
  terminating `0` must be readable `Byte` memvals (as for `strlen`); the
  characters of `s2` before its terminator form the reject set `rej`
  (`Found … nulStop rej z`), and `s1` must be terminated
  (`LibcScan.Terminated`) even when a rejected character comes before its
  end;
* the span of `s1` stops at the first character that is `0` or belongs to
  `rej` (`spnStop rej`); the result is `Vlong k`, `k` the number of
  characters before it;
* the memory is unchanged, no event.

C11 7.24.5.3 requires both arguments to be strings.  A non-pointer argument
such as `NULL`, an unterminated array, an out-of-bounds or freed location, or
a non-`Byte` memval before a terminator leaves no transition (stuck, counted
as unsafe).  The `Byte` requirement is stricter than C, which reads the
object representation.

Results:

* `strcspnSem_props : LibcExtSpec.FunPropsDet StrcspnSem strcspnSig`;
* `strcspnExec` (fuel-bounded) with `strcspnExec_sound` /
  `strcspnExec_complete`;
* `strcspn_nonvacuous`: on `LibcScan.memAB` (`"ab"`, then `'b'` and an
  uninitialized byte), `strcspn(p, p + 1)` returns `1` (`"ab"` against
  `"b"`), `strcspn(p, p + 2)` returns `2` (empty reject set), and
  `strcspn(p, p + 3)` is stuck (`s2` reaches the uninitialized byte: the
  stricter-than-C `Byte` rule);
* `strcspn_ub_stuck`: undefined in C, stuck here: `strcspn(q, p + 1)` with
  `q` the one-byte unterminated array `{'b'}` (block 2 of `memAB`), although
  its first character is rejected by `"b"`, and `strcspn(NULL, p + 1)`.
-/

namespace SafeCompCert
namespace LibcStrcspn

open CompCert
open ExternalDeterminacy
open LibcExtSpec
open LibcScan

/-- The CompCert signature of `size_t strcspn(const char *, const char *)` on
x86-64, as produced by the exporter: `(sig (xptr xptr) xlong (cc none f f))`. -/
def strcspnSig : Signature := ⟨[.Xptr, .Xptr], .Xlong, ccDefault⟩

/-- The span of `s1` stops on the terminator or on a rejected character. -/
def spnStop (rej : List Byte) (x : Byte) : Bool := x == 0 || rej.contains x

/-- The relational specification of `strcspn`. -/
inductive StrcspnSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | intro (b₁ : Block) (o₁ : Ptrofs) (b₂ : Block) (o₂ : Ptrofs) (m : Mem)
      (rej : List Byte) (z : Byte) (xs : List Byte) (x : Byte) :
      Terminated m b₁ (Ptrofs.unsigned o₁) →
      Found (readByte m b₂ (Ptrofs.unsigned o₂)) nulStop rej z →
      Found (readByte m b₁ (Ptrofs.unsigned o₁)) (spnStop rej) xs x →
      StrcspnSem ge [.Vptr b₁ o₁, .Vptr b₂ o₂] m E0 (.Vlong (Wrd.repr 64 xs.length)) m

/-- The table entry. -/
def strcspnSpec : FunSpec := ⟨"strcspn", strcspnSig, StrcspnSem⟩

/-! ## The obligations -/

theorem strcspn_injectWf : ExtcallInjectWf StrcspnSem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ _ hcall hm hargs hwf hwf'
  cases hcall with
  | intro b₁ o₁ b₂ o₂ m rej z xs x hs hr hf =>
  cases hargs with
  | cons hp₁ ht =>
  cases ht with
  | cons hp₂ hnil =>
  cases hnil
  cases hp₁ with
  | ptr _ _ tb₁ to₁ d₁ hm₁ ho₁ =>
  cases hp₂ with
  | ptr _ _ tb₂ to₂ d₂ hm₂ ho₂ =>
  obtain ⟨y₁, hy₁⟩ := found_rd0 hf
  obtain ⟨y₂, hy₂⟩ := found_rd0 hr
  have ha₁ := addr_of_perm hwf hm o₁ to₁ hm₁ ho₁ (readByte_perm0 hy₁)
  have ha₂ := addr_of_perm hwf hm o₂ to₂ hm₂ ho₂ (readByte_perm0 hy₂)
  have hr' : Found (readByte m₁' tb₂ (Ptrofs.unsigned to₂)) nulStop rej z := by
    rw [ha₂]; exact found_mono (readByte_inject hm hm₂) hr
  have hf' : Found (readByte m₁' tb₁ (Ptrofs.unsigned to₁)) (spnStop rej) xs x := by
    rw [ha₁]; exact found_mono (readByte_inject hm hm₁) hf
  have hs' : Terminated m₁' tb₁ (Ptrofs.unsigned to₁) := by
    rw [ha₁]; exact terminated_inject hm hm₁ hs
  exact ⟨f, _, m₁', .intro tb₁ to₁ tb₂ to₂ m₁' rej z xs x hs' hr' hf', .long _, hm,
    Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _, MemInj.incr_refl f,
    injectSeparated_refl f m₁ m₁', hwf, hwf'⟩

theorem strcspn_memExtends : ExtcallMemExtends StrcspnSem := by
  intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
  cases hcall with
  | intro b₁ o₁ b₂ o₂ m rej z xs x hs hr hf =>
  cases hargs with
  | cons hp₁ ht =>
  cases ht with
  | cons hp₂ hnil =>
  cases hnil
  cases hp₁
  cases hp₂
  exact ⟨_, m₁', .intro b₁ o₁ b₂ o₂ m₁' rej z xs x (terminated_extends hext hs)
    (found_mono (readByte_extends hext) hr)
    (found_mono (readByte_extends hext) hf), .refl _, hext⟩

theorem strcspnSem_props : FunPropsDet StrcspnSem strcspnSig where
  nextblock := by
    intro _ _ _ _ _ _ h; cases h; exact Nat.le_refl _
  inject := strcspn_injectWf
  preservesWf := by
    intro _ _ _ _ _ _ h hw; cases h; exact hw
  wellTyped := by
    intro _ _ _ _ _ _ h; cases h; rfl
  maxPerm := by
    intro _ _ _ _ _ _ h _ _ _ _ hp; cases h; exact hp
  readonly := by
    intro _ _ _ _ _ _ _ _ _ _ h _ _ hl _; cases h; exact hl
  memExtends := strcspn_memExtends
  singleEvents := by
    intro _ _ _ _ _ _ h; cases h; simp [E0]
  determinate := by
    intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁ with
    | intro b₁ o₁ b₂ o₂ m rej z xs x _ hr hf =>
    cases h₂ with
    | intro _ _ _ _ _ rej' z' xs' x' _ hr' hf' =>
    obtain ⟨rfl, rfl⟩ := found_unique hr hr'
    obtain ⟨rfl, rfl⟩ := found_unique hf hf'
    exact ⟨rfl, rfl, rfl⟩

/-! ## Executable version -/

/-- The executable `strcspn`, scanning at most `fuel` characters of each
string. -/
def strcspnExec (fuel : Nat) (vargs : List Val) (m : Mem) : Option (Val × Mem) :=
  match vargs with
  | [.Vptr b₁ o₁, .Vptr b₂ o₂] =>
      if termCheck m b₁ (Ptrofs.unsigned o₁) fuel then
        match scan (readByte m b₂ (Ptrofs.unsigned o₂)) nulStop fuel 0 with
        | some (rej, some _) =>
            match scan (readByte m b₁ (Ptrofs.unsigned o₁)) (spnStop rej) fuel 0 with
            | some (xs, some _) => some (.Vlong (Wrd.repr 64 xs.length), m)
            | _ => none
        | _ => none
      else none
  | _ => none

theorem strcspnExec_sound {fuel : Nat} {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : strcspnExec fuel vargs m = some (v, m')) (ge : Senv) :
    StrcspnSem ge vargs m E0 v m' := by
  unfold strcspnExec at h
  split at h
  · rename_i b₁ o₁ b₂ o₂
    split at h
    · rename_i ht
      split at h
      · rename_i rej z hr
        split at h
        · rename_i xs x hs
          cases h
          exact .intro b₁ o₁ b₂ o₂ m rej z xs x (termCheck_sound ht) ((scan_found _ _).mp hr).1
            ((scan_found _ _).mp hs).1
        · cases h
      · cases h
    · cases h
  · cases h

/-- Completeness: every transition is computed, by any fuel larger than the
lengths of both strings. -/
theorem strcspnExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : StrcspnSem ge vargs m t v m') :
    t = E0 ∧ ∃ n : Nat, ∀ fuel, n < fuel → strcspnExec fuel vargs m = some (v, m') := by
  cases h with
  | intro b₁ o₁ b₂ o₂ m rej z xs x hs hr hf =>
      obtain ⟨n, hn⟩ := termCheck_complete hs
      refine ⟨rfl, max n (max rej.length xs.length), fun fuel hlt => ?_⟩
      have h₁ : rej.length < fuel := by omega
      have h₂ : xs.length < fuel := by omega
      simp only [strcspnExec, hn fuel (by omega), ↓reduceIte]
      rw [(scan_found _ _).mpr ⟨hr, h₁⟩]
      simp only
      rw [(scan_found _ _).mpr ⟨hf, h₂⟩]

/-! ## Non-vacuity -/

theorem memAB_one : (strcspnExec 5 [.Vptr 1 0, .Vptr 1 1] memAB).map
    (fun r => Val.eq r.1 (.Vlong 1)) = some true := by
  decide +kernel

theorem memAB_two : (strcspnExec 5 [.Vptr 1 0, .Vptr 1 2] memAB).map
    (fun r => Val.eq r.1 (.Vlong 2)) = some true := by
  decide +kernel

/-- `s2 = p + 3` holds `'b'`, then the uninitialized byte. -/
theorem memAB_undef : scan (readByte memAB 1 3) nulStop 5 0 = none := by
  decide +kernel

theorem sem_of_exec {fuel : Nat} {vargs : List Val} {m : Mem} {v : Val}
    (h : (strcspnExec fuel vargs m).map (fun r => Val.eq r.1 v) = some true) (ge : Senv) :
    StrcspnSem ge vargs m E0 v m := by
  obtain ⟨m', hm'⟩ := exec_val h
  have hsem := strcspnExec_sound hm' ge
  have : m' = m := by cases hsem; rfl
  rw [this] at hsem
  exact hsem

/-- **Non-vacuity**: on a well-formed memory holding `"ab"`, then `'b'` and an
uninitialized byte, `strcspn(p, p + 1)` returns `1` and `strcspn(p, p + 2)`
returns `2`, memory unchanged; `strcspn(p, p + 3)` has no transition. -/
theorem strcspn_nonvacuous (ge : Senv) :
    Mem.Wf memAB ∧
      StrcspnSem ge [.Vptr 1 0, .Vptr 1 1] memAB E0 (.Vlong 1) memAB ∧
      StrcspnSem ge [.Vptr 1 0, .Vptr 1 2] memAB E0 (.Vlong 2) memAB ∧
      ∀ v m', ¬ StrcspnSem ge [.Vptr 1 0, .Vptr 1 3] memAB E0 v m' := by
  refine ⟨memAB_wf, sem_of_exec memAB_one ge, sem_of_exec memAB_two ge, ?_⟩
  intro v m' h
  cases h with
  | intro _ _ _ _ _ rej z xs x _ hr _ => exact scan_none_not_found memAB_undef hr

/-- **Undefined behaviour is stuck**: `strcspn(q, p + 1)` with `q = {'b'}`
the unterminated array of block 2 of `memAB` (C11 7.24.5.3 requires a
string), although its first character is rejected by `"b"`, and
`strcspn(NULL, p + 1)`, have no transition. -/
theorem strcspn_ub_stuck (ge : Senv) :
    (∀ v m', ¬ StrcspnSem ge [.Vptr 2 0, .Vptr 1 1] memAB E0 v m') ∧
      (∀ m v m', ¬ StrcspnSem ge [Val.Vnullptr, .Vptr 1 1] m E0 v m') := by
  have hq : scan (readByte memAB 2 0) nulStop 5 0 = none := by decide +kernel
  refine ⟨fun v m' h => ?_, fun m v m' h => ?_⟩
  · cases h with
    | intro _ _ _ _ _ _ _ _ _ hs _ _ => exact not_terminated hq hs
  · cases h

end LibcStrcspn
end SafeCompCert
