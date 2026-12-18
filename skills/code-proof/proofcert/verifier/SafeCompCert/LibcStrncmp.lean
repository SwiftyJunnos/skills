/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcStrcmp
import SafeCompCert.LibcMemcpy
import SafeCompCert.LibcStore

/-!
# `strncmp` as an external-call specification

C11 7.24.4.4: `int strncmp(const char *s1, const char *s2, size_t n)`
compares not more than `n` characters (characters that follow a null
character are not compared) from the array pointed to by `s1` to the array
pointed to by `s2`.  The sign of the result is that of the difference of the
first differing characters as `unsigned char` (7.24.4p1).  C11 7.24.1p2: the
pointers must be valid even when `n` is `0`.

The exporter compiles a call to `strncmp` declared by `<string.h>` on x86-64
to `EF_external "strncmp" (sig (xptr xptr xlong) xint (cc none f f))`
(`strncmpSig`).

`StrncmpSem`, with arguments `Vptr b₁ o₁`, `Vptr b₂ o₂`, `Vlong n`:

* both pointers are weakly valid (in bounds or one past the end of a live
  block), as required by C11 7.24.1p2 even when `n = 0`;
* the pairs of characters at index `0, 1, …` are read in order, as for
  `strcmp` (`LibcStrcmp.cmpStop`), but at most `n` pairs:
  - `found`: a pair that differs or is a common terminator is reached at an
    index below `n`; the result is the difference of that pair as
    `unsigned char` (`LibcStrcmp.diff`, the value convention of `memcmp` and
    `strcmp`);
  - `equal`: the `n` first pairs are equal non-null characters; the result is
    `0`;
* every character read must be a readable `Byte` memval; the memory is
  unchanged, no event.

Exactly the characters C reads are required: none when `n = 0`, and nothing
past the first difference, the common terminator or the `n`-th pair.  A
non-pointer argument, an unreadable location or a non-`Byte` memval among
those characters leaves no transition (stuck, counted as unsafe).  The
`Byte` requirement is stricter than C, which reads the object representation.

Results:

* `strncmpSem_props : LibcExtSpec.FunPropsDet StrncmpSem strncmpSig`;
* `strncmpExec` (no fuel: it reads at most `n` pairs) with
  `strncmpExec_sound` / `strncmpExec_complete`;
* `strncmp_nonvacuous`: on `LibcScan.memAB` (`"ab"`, then `'b'` and an
  uninitialized byte), `strncmp(p + 1, p + 3, 1)` returns `0`,
  `strncmp(p, p + 3, 2)` returns `-1`, and `strncmp(p + 1, p + 3, 2)` is stuck
  (its second pair has the uninitialized byte: the stricter-than-C `Byte`
  rule);
* `strncmp_ub_stuck`: undefined in C, stuck here: `strncmp(q, p + 1, 2)` with
  `q` the one-byte unterminated array `{'b'}` (block 2 of `memAB`): the
  first pair is `'b', 'b'`, the second one reads out of the bounds of `q`;
  and `strncmp(NULL, p, 0)`.
-/

namespace SafeCompCert
namespace LibcStrncmp

open CompCert
open ExternalDeterminacy
open LibcExtSpec
open LibcScan
open LibcStrcmp

/-- The CompCert signature of `int strncmp(const char *, const char *, size_t)`
on x86-64, as produced by the exporter: `(sig (xptr xptr xlong) xint (cc none f f))`. -/
def strncmpSig : Signature := ⟨[.Xptr, .Xptr, .Xlong], .Xint, ccDefault⟩

/-- The relational specification of `strncmp`. -/
inductive StrncmpSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | found (b₁ : Block) (o₁ : Ptrofs) (b₂ : Block) (o₂ : Ptrofs) (n : I64) (m : Mem)
      (xs : List (Byte × Byte)) (p : Byte × Byte) :
      Mem.weakValidPointer m b₁ (Ptrofs.unsigned o₁) = true →
      Mem.weakValidPointer m b₂ (Ptrofs.unsigned o₂) = true →
      Found (readPair m b₁ (Ptrofs.unsigned o₁) b₂ (Ptrofs.unsigned o₂)) cmpStop xs p →
      (xs.length : Int) < Wrd.unsigned n →
      StrncmpSem ge [.Vptr b₁ o₁, .Vptr b₂ o₂, .Vlong n] m E0 (diff p) m
  | equal (b₁ : Block) (o₁ : Ptrofs) (b₂ : Block) (o₂ : Ptrofs) (n : I64) (m : Mem)
      (xs : List (Byte × Byte)) :
      Mem.weakValidPointer m b₁ (Ptrofs.unsigned o₁) = true →
      Mem.weakValidPointer m b₂ (Ptrofs.unsigned o₂) = true →
      NoStop (readPair m b₁ (Ptrofs.unsigned o₁) b₂ (Ptrofs.unsigned o₂)) cmpStop 0 xs →
      (xs.length : Int) = Wrd.unsigned n →
      StrncmpSem ge [.Vptr b₁ o₁, .Vptr b₂ o₂, .Vlong n] m E0 (.Vint 0) m

/-- The table entry. -/
def strncmpSpec : FunSpec := ⟨"strncmp", strncmpSig, StrncmpSem⟩

/-! ## The obligations -/

theorem strncmp_injectWf : ExtcallInjectWf StrncmpSem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ _ hcall hm hargs hwf hwf'
  cases hcall with
  | found b₁ o₁ b₂ o₂ n m xs p hv₁ hv₂ hf hlt =>
    cases hargs with
    | cons hp₁ ht =>
    cases ht with
    | cons hp₂ ht =>
    cases ht with
    | cons hn hnil =>
    cases hnil
    cases hn
    cases hp₁ with
    | ptr _ _ tb₁ to₁ d₁ hm₁ ho₁ =>
    cases hp₂ with
    | ptr _ _ tb₂ to₂ d₂ hm₂ ho₂ =>
    have ha₁ := LibcStore.weakValid_addr hwf hm o₁ to₁ hm₁ ho₁ hv₁
    have ha₂ := LibcStore.weakValid_addr hwf hm o₂ to₂ hm₂ ho₂ hv₂
    have hf' : Found (readPair m₁' tb₁ (Ptrofs.unsigned to₁) tb₂ (Ptrofs.unsigned to₂))
        cmpStop xs p := by
      rw [ha₁, ha₂]; exact found_mono (readPair_inject hm hm₁ hm₂) hf
    exact ⟨f, _, m₁', .found tb₁ to₁ tb₂ to₂ n m₁' xs p
        (Mem.weakValidPointer_inject hwf hm hm₁ ho₁ hv₁)
        (Mem.weakValidPointer_inject hwf hm hm₂ ho₂ hv₂) hf' hlt, .int _, hm,
      Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _, MemInj.incr_refl f,
      injectSeparated_refl f m₁ m₁', hwf, hwf'⟩
  | equal b₁ o₁ b₂ o₂ n m xs hv₁ hv₂ hn heq =>
    cases hargs with
    | cons hp₁ ht =>
    cases ht with
    | cons hp₂ ht =>
    cases ht with
    | cons hn' hnil =>
    cases hnil
    cases hn'
    cases hp₁ with
    | ptr _ _ tb₁ to₁ d₁ hm₁ ho₁ =>
    cases hp₂ with
    | ptr _ _ tb₂ to₂ d₂ hm₂ ho₂ =>
    have ha₁ := LibcStore.weakValid_addr hwf hm o₁ to₁ hm₁ ho₁ hv₁
    have ha₂ := LibcStore.weakValid_addr hwf hm o₂ to₂ hm₂ ho₂ hv₂
    have hn'' : NoStop (readPair m₁' tb₁ (Ptrofs.unsigned to₁) tb₂ (Ptrofs.unsigned to₂))
        cmpStop 0 xs := by
      rw [ha₁, ha₂]; exact noStop_mono (readPair_inject hm hm₁ hm₂) hn
    exact ⟨f, _, m₁', .equal tb₁ to₁ tb₂ to₂ n m₁' xs
        (Mem.weakValidPointer_inject hwf hm hm₁ ho₁ hv₁)
        (Mem.weakValidPointer_inject hwf hm hm₂ ho₂ hv₂) hn'' heq, .int _, hm,
      Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _, MemInj.incr_refl f,
      injectSeparated_refl f m₁ m₁', hwf, hwf'⟩

theorem strncmp_memExtends : ExtcallMemExtends StrncmpSem := by
  intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
  cases hcall with
  | found b₁ o₁ b₂ o₂ n m xs p hv₁ hv₂ hf hlt =>
    cases hargs with
    | cons hp₁ ht =>
    cases ht with
    | cons hp₂ ht =>
    cases ht with
    | cons hn hnil =>
    cases hnil
    cases hp₁
    cases hp₂
    cases hn
    exact ⟨_, m₁', .found b₁ o₁ b₂ o₂ n m₁' xs p
      (LibcMemcpy.weakValidPointer_extends hext hv₁)
      (LibcMemcpy.weakValidPointer_extends hext hv₂)
      (found_mono (readPair_extends hext) hf) hlt, .refl _, hext⟩
  | equal b₁ o₁ b₂ o₂ n m xs hv₁ hv₂ hn heq =>
    cases hargs with
    | cons hp₁ ht =>
    cases ht with
    | cons hp₂ ht =>
    cases ht with
    | cons hn' hnil =>
    cases hnil
    cases hp₁
    cases hp₂
    cases hn'
    exact ⟨_, m₁', .equal b₁ o₁ b₂ o₂ n m₁' xs
      (LibcMemcpy.weakValidPointer_extends hext hv₁)
      (LibcMemcpy.weakValidPointer_extends hext hv₂)
      (noStop_mono (readPair_extends hext) hn) heq, .refl _, hext⟩

theorem strncmpSem_props : FunPropsDet StrncmpSem strncmpSig where
  nextblock := by
    intro _ _ _ _ _ _ h; cases h <;> exact Nat.le_refl _
  inject := strncmp_injectWf
  preservesWf := by
    intro _ _ _ _ _ _ h hw; cases h <;> exact hw
  wellTyped := by
    intro _ _ _ _ _ _ h; cases h <;> rfl
  maxPerm := by
    intro _ _ _ _ _ _ h _ _ _ _ hp; cases h <;> exact hp
  readonly := by
    intro _ _ _ _ _ _ _ _ _ _ h _ _ hl _; cases h <;> exact hl
  memExtends := strncmp_memExtends
  singleEvents := by
    intro _ _ _ _ _ _ h; cases h <;> simp [E0]
  determinate := by
    intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁ with
    | found b₁ o₁ b₂ o₂ n m xs p _ _ hf hlt =>
      cases h₂ with
      | found _ _ _ _ _ _ xs' p' _ _ hf' _ =>
        obtain ⟨rfl, rfl⟩ := found_unique hf hf'
        exact ⟨rfl, rfl, rfl⟩
      | equal _ _ _ _ _ _ ys _ _ hn heq =>
        exact (found_noStop_absurd hf hn (by omega)).elim
    | equal b₁ o₁ b₂ o₂ n m xs _ _ hn heq =>
      cases h₂ with
      | found _ _ _ _ _ _ ys p _ _ hf hlt =>
        exact (found_noStop_absurd hf hn (by omega)).elim
      | equal _ _ _ _ _ _ ys _ _ _ _ =>
        exact ⟨rfl, rfl, rfl⟩

/-! ## Executable version -/

/-- The executable `strncmp`: reads at most `n` pairs. -/
def strncmpExec (vargs : List Val) (m : Mem) : Option (Val × Mem) :=
  match vargs with
  | [.Vptr b₁ o₁, .Vptr b₂ o₂, .Vlong n] =>
      if Mem.weakValidPointer m b₁ (Ptrofs.unsigned o₁) &&
          Mem.weakValidPointer m b₂ (Ptrofs.unsigned o₂) then
        match scan (readPair m b₁ (Ptrofs.unsigned o₁) b₂ (Ptrofs.unsigned o₂)) cmpStop
            (Wrd.unsigned n).toNat 0 with
        | some (_, some p) => some (diff p, m)
        | some (_, none) => some (.Vint 0, m)
        | none => none
      else none
  | _ => none

theorem strncmpExec_sound {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : strncmpExec vargs m = some (v, m')) (ge : Senv) :
    StrncmpSem ge vargs m E0 v m' := by
  unfold strncmpExec at h
  split at h
  · rename_i b₁ o₁ b₂ o₂ n
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hv₁, hv₂⟩ := hc
      have h0 := LibcMemcpy.unsigned_nonneg64 n
      split at h
      · rename_i xs p hs
        cases h
        obtain ⟨hf, hlt⟩ := (scan_found _ _).mp hs
        exact .found b₁ o₁ b₂ o₂ n m xs p hv₁ hv₂ hf (by omega)
      · rename_i xs hs
        cases h
        obtain ⟨hn, hlen⟩ := (scan_none _ _).mp hs
        exact .equal b₁ o₁ b₂ o₂ n m xs hv₁ hv₂ hn (by omega)
      · cases h
    · cases h
  · cases h

theorem strncmpExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : StrncmpSem ge vargs m t v m') :
    t = E0 ∧ strncmpExec vargs m = some (v, m') := by
  cases h with
  | found b₁ o₁ b₂ o₂ n m xs p hv₁ hv₂ hf hlt =>
      refine ⟨rfl, ?_⟩
      simp only [strncmpExec, hv₁, hv₂, Bool.true_and, if_true]
      rw [(scan_found _ _).mpr ⟨hf, by omega⟩]
  | equal b₁ o₁ b₂ o₂ n m xs hv₁ hv₂ hn heq =>
      refine ⟨rfl, ?_⟩
      simp only [strncmpExec, hv₁, hv₂, Bool.true_and, if_true]
      rw [(scan_none _ _).mpr ⟨hn, by omega⟩]

/-! ## Non-vacuity -/

theorem memAB_eq : (strncmpExec [.Vptr 1 1, .Vptr 1 3, .Vlong 1] memAB).map
    (fun r => Val.eq r.1 (.Vint 0)) = some true := by
  decide +kernel

theorem memAB_lt : (strncmpExec [.Vptr 1 0, .Vptr 1 3, .Vlong 2] memAB).map
    (fun r => Val.eq r.1 (.Vint (Wrd.repr 32 (-1)))) = some true := by
  decide +kernel

/-- `strncmp(p + 1, p + 3, 2)` compares `'b'` with `'b'`, then `0` with the
uninitialized byte. -/
theorem memAB_undef : scan (readPair memAB 1 1 1 3) cmpStop 2 0 = none := by
  decide +kernel

theorem sem_of_exec {vargs : List Val} {m : Mem} {v : Val}
    (h : (strncmpExec vargs m).map (fun r => Val.eq r.1 v) = some true) (ge : Senv) :
    StrncmpSem ge vargs m E0 v m := by
  obtain ⟨m', hm'⟩ := exec_val h
  have hsem := strncmpExec_sound hm' ge
  have : m' = m := by cases hsem <;> rfl
  rw [this] at hsem
  exact hsem

/-- **Non-vacuity**: on a well-formed memory holding `"ab"`, then `'b'` and an
uninitialized byte, `strncmp(p + 1, p + 3, 1)` returns `0` and
`strncmp(p, p + 3, 2)` returns `-1`, memory unchanged;
`strncmp(p + 1, p + 3, 2)` has no transition. -/
theorem strncmp_nonvacuous (ge : Senv) :
    Mem.Wf memAB ∧
      StrncmpSem ge [.Vptr 1 1, .Vptr 1 3, .Vlong 1] memAB E0 (.Vint 0) memAB ∧
      StrncmpSem ge [.Vptr 1 0, .Vptr 1 3, .Vlong 2] memAB E0
        (.Vint (Wrd.repr 32 (-1))) memAB ∧
      ∀ v m', ¬ StrncmpSem ge [.Vptr 1 1, .Vptr 1 3, .Vlong 2] memAB E0 v m' := by
  refine ⟨memAB_wf, sem_of_exec memAB_eq ge, sem_of_exec memAB_lt ge, ?_⟩
  intro v m' h
  cases h with
  | found _ _ _ _ _ _ xs p _ _ hf _ => exact scan_none_not_found memAB_undef hf
  | equal _ _ _ _ _ _ xs _ _ hn hlen =>
      exact scan_none_not_noStop _ _ 2 0 xs memAB_undef hn (by
        have : Wrd.unsigned (2 : I64) = 2 := by decide
        omega)

/-- `strncmp(q, p + 1, 2)` compares `'b'` with `'b'`, then reads out of the
bounds of `q`. -/
theorem memQ_oob : scan (readPair memAB 2 0 1 1) cmpStop 2 0 = none := by
  decide +kernel

/-- **Undefined behaviour is stuck**: `strncmp(q, p + 1, 2)`, with
`q = {'b'}` the one-byte unterminated array of block 2 of `memAB`, reads out
of the bounds of `q` (C compares up to the terminator of `"b"`, at index 1),
and `strncmp(NULL, p, 0)` has a null pointer (C11 7.24.1p2, even when
`n = 0`): neither has a transition. -/
theorem strncmp_ub_stuck (ge : Senv) :
    (∀ v m', ¬ StrncmpSem ge [.Vptr 2 0, .Vptr 1 1, .Vlong 2] memAB E0 v m') ∧
      (∀ m v m', ¬ StrncmpSem ge [Val.Vnullptr, .Vptr 1 0, .Vlong 0] m E0 v m') := by
  refine ⟨fun v m' h => ?_, fun m v m' h => ?_⟩
  · cases h with
    | found _ _ _ _ _ _ xs p _ _ hf _ => exact scan_none_not_found memQ_oob hf
    | equal _ _ _ _ _ _ xs _ _ hn hlen =>
        exact scan_none_not_noStop _ _ 2 0 xs memQ_oob hn (by
          have : Wrd.unsigned (2 : I64) = 2 := by decide
          omega)
  · cases h

end LibcStrncmp
end SafeCompCert
