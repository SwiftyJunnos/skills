/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcScan

/-!
# `strchr` as an external-call specification

C11 7.24.5.2: `char *strchr(const char *s, int c)` locates the first
occurrence of `c` (converted to a `char`) in the string pointed to by `s`.
The terminating null character is considered to be part of the string.  It
returns a pointer to the located character, or a null pointer if the
character does not occur in the string.

The exporter compiles a call to `strchr` declared by `<string.h>` on x86-64
to `EF_external "strchr" (sig (xptr xint) xptr (cc none f f))` (`strchrSig`).

`StrchrSem`:

* the arguments are `Vptr b ofs` and `Vint c`; let `ch` be `c` converted to
  a `char` (`LibcScan.charOf`);
* the argument must be a string: the characters at `ofs, ofs + 1, …` up to
  and including the terminating `0` must be readable `Byte` memvals
  (`LibcScan.Terminated`, as for `strlen`), even when `ch` occurs before the
  terminator;
* the search stops at the first character that is `ch` or `0`
  (`LibcScan.Found` with `chrStop ch`);
* the result is `Vptr b (ofs + k)`, `k` the index of the last character read,
  when that character is `ch` (in particular when `ch = 0`: the terminator is
  found), and the null pointer when it is a terminator different from `ch`;
* the memory is unchanged, no event.

Otherwise (a non-pointer argument such as `NULL`, an unterminated array, an
out-of-bounds or freed location, a non-`Byte` memval such as `Undef` or a
pointer fragment before the terminator) there is no transition: the call is
stuck, which counts as unsafe.  C11 7.24.5.2 requires a string, so an
unterminated array is undefined even when `ch` occurs in it.  The `Byte`
requirement is stricter than C, which reads the object representation of
each character: `strchr` over an uninitialized byte or over a byte of a
stored pointer is stuck.  Bounds are those of CompCert blocks, as for
`strlen`.

Results:

* `strchrSem_props : LibcExtSpec.FunPropsDet StrchrSem strchrSig`;
* `strchrExec` (fuel-bounded) with `strchrExec_sound` / `strchrExec_complete`;
* `strchr_nonvacuous`: on the well-formed memory `LibcScan.memAB` holding
  `"ab"`, then `'b'` and an uninitialized byte, `strchr(p, 'b')` returns
  `p + 1`, `strchr(p, 'z')` returns `NULL`, and `strchr(p + 3, 'z')` is stuck
  (it reaches the uninitialized byte: the stricter-than-C `Byte` rule);
* `strchr_ub_stuck`: undefined in C, stuck here: `strchr(q, 'b')` with `q`
  the one-byte unterminated array `{'b'}` (block 2 of `memAB`), although
  `'b'` is at `q` (`memQ_found`), and `strchr(NULL, 'b')`.
-/

namespace SafeCompCert
namespace LibcStrchr

open CompCert
open ExternalDeterminacy
open LibcExtSpec
open LibcScan

/-- The CompCert signature of `char *strchr(const char *, int)` on x86-64, as
produced by the exporter: `(sig (xptr xint) xptr (cc none f f))`. -/
def strchrSig : Signature := ⟨[.Xptr, .Xint], .Xptr, ccDefault⟩

/-- The search for `ch` stops on `ch` or on the terminator. -/
def chrStop (ch : Byte) (x : Byte) : Bool := x == ch || x == 0

/-- The result of `strchr(Vptr b ofs, c)` when the search stops on `x` after
the characters `xs`. -/
def result (b : Block) (ofs : Ptrofs) (ch : Byte) (xs : List Byte) (x : Byte) : Val :=
  if x = ch then .Vptr b (Ptrofs.add ofs (Ptrofs.repr xs.length)) else Val.Vnullptr

/-- The relational specification of `strchr`. -/
inductive StrchrSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | intro (b : Block) (ofs : Ptrofs) (c : I32) (m : Mem) (xs : List Byte) (x : Byte) :
      Terminated m b (Ptrofs.unsigned ofs) →
      Found (readByte m b (Ptrofs.unsigned ofs)) (chrStop (charOf c)) xs x →
      StrchrSem ge [.Vptr b ofs, .Vint c] m E0 (result b ofs (charOf c) xs x) m

/-- The table entry. -/
def strchrSpec : FunSpec := ⟨"strchr", strchrSig, StrchrSem⟩

/-! ## The obligations -/

theorem result_inject {f : MemInj} {b b' : Block} {o o' : Ptrofs} {d : Int} (ch : Byte)
    (xs : List Byte) (x : Byte) (hmap : f b = some (b', d))
    (ho : o' = Ptrofs.add o (Ptrofs.repr d)) :
    Val.Inject f (result b o ch xs x) (result b' o' ch xs x) := by
  unfold result
  split
  · exact inject_offset xs.length hmap ho
  · exact .long _

theorem strchr_injectWf : ExtcallInjectWf StrchrSem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ _ hcall hm hargs hwf hwf'
  cases hcall with
  | intro b ofs c m xs x hs hf =>
  cases hargs with
  | cons hp ht =>
  cases ht with
  | cons hc hnil =>
  cases hnil
  cases hc
  cases hp with
  | ptr _ _ tb to d hmap ho =>
  obtain ⟨y, hy⟩ := found_rd0 hf
  have haddr := addr_of_perm hwf hm ofs to hmap ho (readByte_perm0 hy)
  have hs' : Terminated m₁' tb (Ptrofs.unsigned to) := by
    rw [haddr]; exact terminated_inject hm hmap hs
  have hf' : Found (readByte m₁' tb (Ptrofs.unsigned to)) (chrStop (charOf c)) xs x := by
    rw [haddr]; exact found_mono (readByte_inject hm hmap) hf
  exact ⟨f, _, m₁', .intro tb to c m₁' xs x hs' hf', result_inject _ xs x hmap ho, hm,
    Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _, MemInj.incr_refl f,
    injectSeparated_refl f m₁ m₁', hwf, hwf'⟩

theorem strchr_memExtends : ExtcallMemExtends StrchrSem := by
  intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
  cases hcall with
  | intro b ofs c m xs x hs hf =>
  cases hargs with
  | cons hp ht =>
  cases ht with
  | cons hc hnil =>
  cases hnil
  cases hp
  cases hc
  exact ⟨_, m₁', .intro b ofs c m₁' xs x (terminated_extends hext hs)
    (found_mono (readByte_extends hext) hf), .refl _, hext⟩

theorem strchrSem_props : FunPropsDet StrchrSem strchrSig where
  nextblock := by
    intro _ _ _ _ _ _ h; cases h; exact Nat.le_refl _
  inject := strchr_injectWf
  preservesWf := by
    intro _ _ _ _ _ _ h hw; cases h; exact hw
  wellTyped := by
    intro _ _ _ _ _ _ h; cases h; unfold result; split <;> rfl
  maxPerm := by
    intro _ _ _ _ _ _ h _ _ _ _ hp; cases h; exact hp
  readonly := by
    intro _ _ _ _ _ _ _ _ _ _ h _ _ hl _; cases h; exact hl
  memExtends := strchr_memExtends
  singleEvents := by
    intro _ _ _ _ _ _ h; cases h; simp [E0]
  determinate := by
    intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁ with
    | intro b ofs c m xs x _ hf =>
    cases h₂ with
    | intro _ _ _ _ xs' x' _ hf' =>
    obtain ⟨rfl, rfl⟩ := found_unique hf hf'
    exact ⟨rfl, rfl, rfl⟩

/-! ## Executable version -/

/-- The executable `strchr`, scanning at most `fuel` characters. -/
def strchrExec (fuel : Nat) (vargs : List Val) (m : Mem) : Option (Val × Mem) :=
  match vargs with
  | [.Vptr b ofs, .Vint c] =>
      if termCheck m b (Ptrofs.unsigned ofs) fuel then
        match scan (readByte m b (Ptrofs.unsigned ofs)) (chrStop (charOf c)) fuel 0 with
        | some (xs, some x) => some (result b ofs (charOf c) xs x, m)
        | _ => none
      else none
  | _ => none

theorem strchrExec_sound {fuel : Nat} {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : strchrExec fuel vargs m = some (v, m')) (ge : Senv) :
    StrchrSem ge vargs m E0 v m' := by
  unfold strchrExec at h
  split at h
  · rename_i b ofs c
    split at h
    · rename_i ht
      split at h
      · rename_i xs x hs
        cases h
        exact .intro b ofs c m xs x (termCheck_sound ht) ((scan_found _ _).mp hs).1
      · cases h
    · cases h
  · cases h

/-- Completeness: every transition is computed, by any fuel larger than the
length of the string. -/
theorem strchrExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : StrchrSem ge vargs m t v m') :
    t = E0 ∧ ∃ n : Nat, ∀ fuel, n < fuel → strchrExec fuel vargs m = some (v, m') := by
  cases h with
  | intro b ofs c m xs x hs hf =>
      obtain ⟨n, hn⟩ := termCheck_complete hs
      refine ⟨rfl, max xs.length n, fun fuel hlt => ?_⟩
      simp only [strchrExec, hn fuel (by omega), ↓reduceIte]
      rw [(scan_found _ _).mpr ⟨hf, by omega⟩]

/-! ## Non-vacuity -/

/-- `strchr(p, 'b')` on `memAB` (`p` = start of block 1, holding `"ab"`). -/
theorem memAB_hit : (strchrExec 5 [.Vptr 1 0, .Vint 98] memAB).map
    (fun r => Val.eq r.1 (.Vptr 1 1)) = some true := by
  decide +kernel

theorem memAB_miss : (strchrExec 5 [.Vptr 1 0, .Vint 122] memAB).map
    (fun r => Val.eq r.1 Val.Vnullptr) = some true := by
  decide +kernel

/-- `strchr(p + 3, 'z')` reads `'b'`, then the uninitialized byte. -/
theorem memAB_undef : scan (readByte memAB 1 3) (chrStop (charOf 122)) 5 0 = none := by
  decide +kernel

/-- A computed result of `strchrExec`, as a transition with unchanged memory. -/
theorem sem_of_exec {fuel : Nat} {vargs : List Val} {m : Mem} {v : Val}
    (h : (strchrExec fuel vargs m).map (fun r => Val.eq r.1 v) = some true) (ge : Senv) :
    StrchrSem ge vargs m E0 v m := by
  obtain ⟨m', hm'⟩ := exec_val h
  have hsem := strchrExec_sound hm' ge
  have : m' = m := by cases hsem; rfl
  rw [this] at hsem
  exact hsem

/-- **Non-vacuity**: on a well-formed memory holding `"ab"`, `strchr(p, 'b')`
returns `p + 1` and `strchr(p, 'z')` returns `NULL`, memory unchanged; on
`p + 3`, which holds `'b'` followed by an uninitialized byte, `strchr(p + 3,
'z')` has no transition. -/
theorem strchr_nonvacuous (ge : Senv) :
    Mem.Wf memAB ∧
      StrchrSem ge [.Vptr 1 0, .Vint 98] memAB E0 (.Vptr 1 1) memAB ∧
      StrchrSem ge [.Vptr 1 0, .Vint 122] memAB E0 Val.Vnullptr memAB ∧
      ∀ v m', ¬ StrchrSem ge [.Vptr 1 3, .Vint 122] memAB E0 v m' := by
  refine ⟨memAB_wf, sem_of_exec memAB_hit ge, sem_of_exec memAB_miss ge, ?_⟩
  intro v m' h
  cases h with
  | intro _ _ _ _ xs x _ hf => exact scan_none_not_found memAB_undef hf

/-- `q` (block 2 of `memAB`) holds `'b'`, then its end: no terminator. -/
theorem memQ_unterminated : scan (readByte memAB 2 0) nulStop 5 0 = none := by
  decide +kernel

/-- The character searched for is at `q` itself: only the missing terminator
makes `strchr(q, 'b')` stuck. -/
theorem memQ_found : scan (readByte memAB 2 0) (chrStop (charOf 98)) 5 0 = some ([], some 98) := by
  decide +kernel

/-- **Undefined behaviour is stuck**: `strchr` on the unterminated array
`q = {'b'}` (C11 7.24.5.2 requires a string), even though `'b'` occurs at
`q`, and `strchr(NULL, 'b')`, have no transition. -/
theorem strchr_ub_stuck (ge : Senv) :
    (∀ v m', ¬ StrchrSem ge [.Vptr 2 0, .Vint 98] memAB E0 v m') ∧
      (∀ m v m', ¬ StrchrSem ge [Val.Vnullptr, .Vint 98] m E0 v m') := by
  refine ⟨fun v m' h => ?_, fun m v m' h => ?_⟩
  · cases h with
    | intro _ _ _ _ _ _ hs _ => exact not_terminated memQ_unterminated hs
  · cases h

end LibcStrchr
end SafeCompCert
