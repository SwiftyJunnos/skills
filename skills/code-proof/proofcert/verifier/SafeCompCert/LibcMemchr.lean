/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcScan
import SafeCompCert.LibcMemcpy
import SafeCompCert.LibcStore

/-!
# `memchr` as an external-call specification

C11 7.24.5.1: `void *memchr(const void *s, int c, size_t n)` locates the
first occurrence of `c` (converted to an `unsigned char`) in the initial `n`
characters (each interpreted as `unsigned char`) of the object pointed to by
`s`.  It returns a pointer to the located character, or a null pointer if the
character does not occur in the object.  The implementation behaves as if it
reads the characters sequentially and stops as soon as a matching character
is found (C17 7.24.5.1p2).  C11 7.24.1p2: the pointer must be valid even when
`n` is `0`.

The exporter compiles a call to `memchr` declared by `<string.h>` on x86-64
to `EF_external "memchr" (sig (xptr xint xlong) xptr (cc none f f))`
(`memchrSig`).

`MemchrSem`, with arguments `Vptr b ofs`, `Vint c`, `Vlong n`; let `ch` be
`c` converted to an `unsigned char` (`LibcScan.charOf`):

* the pointer is weakly valid (in bounds or one past the end of a live
  block), as required by C11 7.24.1p2 even when `n = 0`;
* the characters at `ofs, ofs + 1, …` are read in order, at most `n` of them:
  - `found`: `ch` is reached at an index `k` below `n`; the result is
    `Vptr b (ofs + k)`;
  - `absent`: the `n` characters all differ from `ch`; the result is the null
    pointer;
* every character read must be a readable `Byte` memval; the memory is
  unchanged, no event.

Exactly the characters C reads are required: none when `n = 0`, and nothing
after the located character (a `0` does not stop the search).  A non-pointer
argument, an unreadable location or a non-`Byte` memval among those
characters leaves no transition (stuck, counted as unsafe).  The `Byte`
requirement is stricter than C, which reads the object representation:
`memchr` over an uninitialized byte or over a byte of a stored pointer is
stuck.

Results:

* `memchrSem_props : LibcExtSpec.FunPropsDet MemchrSem memchrSig`;
* `memchrExec` (no fuel: it reads at most `n` characters) with
  `memchrExec_sound` / `memchrExec_complete`;
* `memchr_nonvacuous`: on `LibcScan.memAB` (`'a', 'b', 0, 'b'` and an
  uninitialized byte), `memchr(p, 'b', 4)` returns `p + 1`,
  `memchr(p, 'z', 4)` returns `NULL`, and `memchr(p, 'z', 5)` is stuck (it
  reaches the uninitialized byte: the stricter-than-C `Byte` rule);
* `memchr_ub_stuck`: undefined in C, stuck here: `memchr(q, 'z', 2)` with `q`
  the one-byte array `{'b'}` (block 2 of `memAB`: the second byte is out of
  bounds), and `memchr(NULL, 'z', 0)`.
-/

namespace SafeCompCert
namespace LibcMemchr

open CompCert
open ExternalDeterminacy
open LibcExtSpec
open LibcScan

/-- The CompCert signature of `void *memchr(const void *, int, size_t)` on
x86-64, as produced by the exporter: `(sig (xptr xint xlong) xptr (cc none f f))`. -/
def memchrSig : Signature := ⟨[.Xptr, .Xint, .Xlong], .Xptr, ccDefault⟩

/-- The search stops on `ch` only. -/
def memStop (ch : Byte) (x : Byte) : Bool := x == ch

/-- The relational specification of `memchr`. -/
inductive MemchrSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | found (b : Block) (ofs : Ptrofs) (c : I32) (n : I64) (m : Mem) (xs : List Byte) (x : Byte) :
      Mem.weakValidPointer m b (Ptrofs.unsigned ofs) = true →
      Found (readByte m b (Ptrofs.unsigned ofs)) (memStop (charOf c)) xs x →
      (xs.length : Int) < Wrd.unsigned n →
      MemchrSem ge [.Vptr b ofs, .Vint c, .Vlong n] m E0
        (.Vptr b (Ptrofs.add ofs (Ptrofs.repr xs.length))) m
  | absent (b : Block) (ofs : Ptrofs) (c : I32) (n : I64) (m : Mem) (xs : List Byte) :
      Mem.weakValidPointer m b (Ptrofs.unsigned ofs) = true →
      NoStop (readByte m b (Ptrofs.unsigned ofs)) (memStop (charOf c)) 0 xs →
      (xs.length : Int) = Wrd.unsigned n →
      MemchrSem ge [.Vptr b ofs, .Vint c, .Vlong n] m E0 Val.Vnullptr m

/-- The table entry. -/
def memchrSpec : FunSpec := ⟨"memchr", memchrSig, MemchrSem⟩

/-! ## The obligations -/

theorem memchr_injectWf : ExtcallInjectWf MemchrSem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ _ hcall hm hargs hwf hwf'
  cases hcall with
  | found b ofs c n m xs x hv hf hlt =>
    cases hargs with
    | cons hp ht =>
    cases ht with
    | cons hc ht =>
    cases ht with
    | cons hn hnil =>
    cases hnil
    cases hn
    cases hc
    cases hp with
    | ptr _ _ tb to d hmap ho =>
    have ha := LibcStore.weakValid_addr hwf hm ofs to hmap ho hv
    have hf' : Found (readByte m₁' tb (Ptrofs.unsigned to)) (memStop (charOf c)) xs x := by
      rw [ha]; exact found_mono (readByte_inject hm hmap) hf
    exact ⟨f, _, m₁', .found tb to c n m₁' xs x
        (Mem.weakValidPointer_inject hwf hm hmap ho hv) hf' hlt,
      inject_offset xs.length hmap ho, hm,
      Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _, MemInj.incr_refl f,
      injectSeparated_refl f m₁ m₁', hwf, hwf'⟩
  | absent b ofs c n m xs hv hn heq =>
    cases hargs with
    | cons hp ht =>
    cases ht with
    | cons hc ht =>
    cases ht with
    | cons hn' hnil =>
    cases hnil
    cases hn'
    cases hc
    cases hp with
    | ptr _ _ tb to d hmap ho =>
    have ha := LibcStore.weakValid_addr hwf hm ofs to hmap ho hv
    have hn'' : NoStop (readByte m₁' tb (Ptrofs.unsigned to)) (memStop (charOf c)) 0 xs := by
      rw [ha]; exact noStop_mono (readByte_inject hm hmap) hn
    exact ⟨f, _, m₁', .absent tb to c n m₁' xs
        (Mem.weakValidPointer_inject hwf hm hmap ho hv) hn'' heq, .long _, hm,
      Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _, MemInj.incr_refl f,
      injectSeparated_refl f m₁ m₁', hwf, hwf'⟩

theorem memchr_memExtends : ExtcallMemExtends MemchrSem := by
  intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
  cases hcall with
  | found b ofs c n m xs x hv hf hlt =>
    cases hargs with
    | cons hp ht =>
    cases ht with
    | cons hc ht =>
    cases ht with
    | cons hn hnil =>
    cases hnil
    cases hp
    cases hc
    cases hn
    exact ⟨_, m₁', .found b ofs c n m₁' xs x (LibcMemcpy.weakValidPointer_extends hext hv)
      (found_mono (readByte_extends hext) hf) hlt, .refl _, hext⟩
  | absent b ofs c n m xs hv hn heq =>
    cases hargs with
    | cons hp ht =>
    cases ht with
    | cons hc ht =>
    cases ht with
    | cons hn' hnil =>
    cases hnil
    cases hp
    cases hc
    cases hn'
    exact ⟨_, m₁', .absent b ofs c n m₁' xs (LibcMemcpy.weakValidPointer_extends hext hv)
      (noStop_mono (readByte_extends hext) hn) heq, .refl _, hext⟩

theorem memchrSem_props : FunPropsDet MemchrSem memchrSig where
  nextblock := by
    intro _ _ _ _ _ _ h; cases h <;> exact Nat.le_refl _
  inject := memchr_injectWf
  preservesWf := by
    intro _ _ _ _ _ _ h hw; cases h <;> exact hw
  wellTyped := by
    intro _ _ _ _ _ _ h; cases h <;> rfl
  maxPerm := by
    intro _ _ _ _ _ _ h _ _ _ _ hp; cases h <;> exact hp
  readonly := by
    intro _ _ _ _ _ _ _ _ _ _ h _ _ hl _; cases h <;> exact hl
  memExtends := memchr_memExtends
  singleEvents := by
    intro _ _ _ _ _ _ h; cases h <;> simp [E0]
  determinate := by
    intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁ with
    | found b ofs c n m xs x _ hf hlt =>
      cases h₂ with
      | found _ _ _ _ _ xs' x' _ hf' _ =>
        obtain ⟨rfl, rfl⟩ := found_unique hf hf'
        exact ⟨rfl, rfl, rfl⟩
      | absent _ _ _ _ _ ys _ hn heq =>
        exact (found_noStop_absurd hf hn (by omega)).elim
    | absent b ofs c n m xs _ hn heq =>
      cases h₂ with
      | found _ _ _ _ _ ys x _ hf hlt =>
        exact (found_noStop_absurd hf hn (by omega)).elim
      | absent _ _ _ _ _ ys _ _ _ =>
        exact ⟨rfl, rfl, rfl⟩

/-! ## Executable version -/

/-- The executable `memchr`: reads at most `n` characters. -/
def memchrExec (vargs : List Val) (m : Mem) : Option (Val × Mem) :=
  match vargs with
  | [.Vptr b ofs, .Vint c, .Vlong n] =>
      if Mem.weakValidPointer m b (Ptrofs.unsigned ofs) then
        match scan (readByte m b (Ptrofs.unsigned ofs)) (memStop (charOf c))
            (Wrd.unsigned n).toNat 0 with
        | some (xs, some _) => some (.Vptr b (Ptrofs.add ofs (Ptrofs.repr xs.length)), m)
        | some (_, none) => some (Val.Vnullptr, m)
        | none => none
      else none
  | _ => none

theorem memchrExec_sound {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : memchrExec vargs m = some (v, m')) (ge : Senv) :
    MemchrSem ge vargs m E0 v m' := by
  unfold memchrExec at h
  split at h
  · rename_i b ofs c n
    split at h
    · rename_i hv
      have h0 := LibcMemcpy.unsigned_nonneg64 n
      split at h
      · rename_i xs x hs
        cases h
        obtain ⟨hf, hlt⟩ := (scan_found _ _).mp hs
        exact .found b ofs c n m xs x hv hf (by omega)
      · rename_i xs hs
        cases h
        obtain ⟨hn, hlen⟩ := (scan_none _ _).mp hs
        exact .absent b ofs c n m xs hv hn (by omega)
      · cases h
    · cases h
  · cases h

theorem memchrExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : MemchrSem ge vargs m t v m') :
    t = E0 ∧ memchrExec vargs m = some (v, m') := by
  cases h with
  | found b ofs c n m xs x hv hf hlt =>
      refine ⟨rfl, ?_⟩
      simp only [memchrExec, hv, if_true]
      rw [(scan_found _ _).mpr ⟨hf, by omega⟩]
  | absent b ofs c n m xs hv hn heq =>
      refine ⟨rfl, ?_⟩
      simp only [memchrExec, hv, if_true]
      rw [(scan_none _ _).mpr ⟨hn, by omega⟩]

/-! ## Non-vacuity -/

theorem memAB_hit : (memchrExec [.Vptr 1 0, .Vint 98, .Vlong 4] memAB).map
    (fun r => Val.eq r.1 (.Vptr 1 1)) = some true := by
  decide +kernel

theorem memAB_miss : (memchrExec [.Vptr 1 0, .Vint 122, .Vlong 4] memAB).map
    (fun r => Val.eq r.1 Val.Vnullptr) = some true := by
  decide +kernel

/-- `memchr(p, 'z', 5)` reads `'a', 'b', 0, 'b'`, then the uninitialized byte. -/
theorem memAB_undef : scan (readByte memAB 1 0) (memStop (charOf 122)) 5 0 = none := by
  decide +kernel

theorem sem_of_exec {vargs : List Val} {m : Mem} {v : Val}
    (h : (memchrExec vargs m).map (fun r => Val.eq r.1 v) = some true) (ge : Senv) :
    MemchrSem ge vargs m E0 v m := by
  obtain ⟨m', hm'⟩ := exec_val h
  have hsem := memchrExec_sound hm' ge
  have : m' = m := by cases hsem <;> rfl
  rw [this] at hsem
  exact hsem

/-- **Non-vacuity**: on a well-formed memory holding `'a', 'b', 0, 'b'` and an
uninitialized byte, `memchr(p, 'b', 4)` returns `p + 1` and
`memchr(p, 'z', 4)` returns `NULL`, memory unchanged; `memchr(p, 'z', 5)` has
no transition. -/
theorem memchr_nonvacuous (ge : Senv) :
    Mem.Wf memAB ∧
      MemchrSem ge [.Vptr 1 0, .Vint 98, .Vlong 4] memAB E0 (.Vptr 1 1) memAB ∧
      MemchrSem ge [.Vptr 1 0, .Vint 122, .Vlong 4] memAB E0 Val.Vnullptr memAB ∧
      ∀ v m', ¬ MemchrSem ge [.Vptr 1 0, .Vint 122, .Vlong 5] memAB E0 v m' := by
  refine ⟨memAB_wf, sem_of_exec memAB_hit ge, sem_of_exec memAB_miss ge, ?_⟩
  intro v m' h
  cases h with
  | found _ _ _ _ _ xs x _ hf _ => exact scan_none_not_found memAB_undef hf
  | absent _ _ _ _ _ xs _ hn hlen =>
      exact scan_none_not_noStop _ _ 5 0 xs memAB_undef hn (by
        have : Wrd.unsigned (5 : I64) = 5 := by decide
        omega)

/-- `memchr(q, 'z', 2)` reads `'b'`, then out of the bounds of `q`. -/
theorem memQ_oob : scan (readByte memAB 2 0) (memStop (charOf 122)) 2 0 = none := by
  decide +kernel

/-- **Undefined behaviour is stuck**: `memchr(q, 'z', 2)` on the one-byte
array `q = {'b'}` (block 2 of `memAB`) reads out of bounds, and
`memchr(NULL, 'z', 0)` has a null pointer (C11 7.24.1p2, even when
`n = 0`): neither has a transition. -/
theorem memchr_ub_stuck (ge : Senv) :
    (∀ v m', ¬ MemchrSem ge [.Vptr 2 0, .Vint 122, .Vlong 2] memAB E0 v m') ∧
      (∀ m v m', ¬ MemchrSem ge [Val.Vnullptr, .Vint 122, .Vlong 0] m E0 v m') := by
  refine ⟨fun v m' h => ?_, fun m v m' h => ?_⟩
  · cases h with
    | found _ _ _ _ _ xs x _ hf _ => exact scan_none_not_found memQ_oob hf
    | absent _ _ _ _ _ xs _ hn hlen =>
        exact scan_none_not_noStop _ _ 2 0 xs memQ_oob hn (by
          have : Wrd.unsigned (2 : I64) = 2 := by decide
          omega)
  · cases h

end LibcMemchr
end SafeCompCert
