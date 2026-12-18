/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcStore
import SafeCompCert.LibcMemcpy

/-!
# `memcmp` as an external-call specification

C11 7.24.4.1: `int memcmp(const void *s1, const void *s2, size_t n)` compares
the first `n` characters of the objects pointed to by `s1` and `s2`, each
interpreted as an `unsigned char`, and returns an integer greater than, equal
to, or less than zero.  C11 7.24.1p2: even when `n` is zero, the pointer
arguments must have valid values.

The exporter compiles a call to `memcmp` declared by `<string.h>` on x86-64 to
`EF_external "memcmp" (sig (xptr xptr xlong) xint (cc none f f))`
(`memcmpSig`).

`MemcmpSem`:

* the arguments are `Vptr b₁ o₁`, `Vptr b₂ o₂` and `Vlong n` (size, read as
  `unsigned n`);
* both pointers are weakly valid, also when `n = 0`;
* both ranges of `n` memvals are readable (`Mem.loadbytes`) and every memval
  of both ranges is a `Byte`: comparing an uninitialized byte (`Undef`) or a
  byte of a stored pointer (`Fragment`) has no transition;
* the result is `Vint (cmpBytes cs₁ cs₂)`, the memory is unchanged, no event.

**Value convention.**  C fixes only the sign of the result.  `cmpBytes`
returns `0` when the two ranges are equal and otherwise the difference
`c₁ - c₂` of the first two differing bytes, read as `unsigned char`
(`-255 … 255`).  This was observed with glibc 2.34 on x86-64; other
implementations may return other magnitudes.  A program whose behaviour
depends on more than the sign of the result is outside this specification:
its safety under `libc` may not carry over to another C library.

When a premise fails there is no transition: the call is stuck, which counts
as unsafe.  Requiring both ranges of `n` bytes to be readable matches C (the
arguments are arrays of `n` characters, C11 7.24.1p1), even though an
implementation may stop at the first difference.  The premise that is
stricter than C is that every memval must be a `Byte`: an `Undef` memval or
a pointer fragment makes the call stuck, whereas C compares the object
representation.  This rejects `memcmp` over struct padding, over memory
returned by `malloc` and not yet written, and over objects that hold
pointers.

Results:

* `memcmpSem_props : LibcExtSpec.FunPropsDet MemcmpSem memcmpSig`;
* `memcmpExec` with `memcmpExec_sound` / `memcmpExec_complete`;
* `memcmp_nonvacuous`: on a well-formed memory holding `0, 1, 2`,
  `memcmp(p, p + 1, 2)` returns `-1` and leaves the memory unchanged.
-/

namespace SafeCompCert
namespace LibcMemcmp

open CompCert
open ExternalDeterminacy
open LibcExtSpec

/-- The CompCert signature of `int memcmp(const void *, const void *, size_t)`
on x86-64, as produced by the exporter: `(sig (xptr xptr xlong) xint (cc none f f))`. -/
def memcmpSig : Signature := ⟨[.Xptr, .Xptr, .Xlong], .Xint, ccDefault⟩

/-- The value convention: `0` on equal lists, otherwise the difference of the
first two differing bytes read as unsigned. -/
def cmpBytes : List Byte → List Byte → Int
  | c₁ :: l₁, c₂ :: l₂ => if c₁ = c₂ then cmpBytes l₁ l₂ else Wrd.unsigned c₁ - Wrd.unsigned c₂
  | _, _ => 0

/-- The relational specification of `memcmp`. -/
inductive MemcmpSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | intro (b₁ : Block) (o₁ : Ptrofs) (b₂ : Block) (o₂ : Ptrofs) (n : I64) (m : Mem)
      (l₁ l₂ : List Memval) (cs₁ cs₂ : List Byte) :
      Mem.weakValidPointer m b₁ (Ptrofs.unsigned o₁) = true →
      Mem.weakValidPointer m b₂ (Ptrofs.unsigned o₂) = true →
      Mem.loadbytes m b₁ (Ptrofs.unsigned o₁) (Wrd.unsigned n) = some l₁ →
      Mem.loadbytes m b₂ (Ptrofs.unsigned o₂) (Wrd.unsigned n) = some l₂ →
      LibcStore.bytesOf l₁ = some cs₁ →
      LibcStore.bytesOf l₂ = some cs₂ →
      MemcmpSem ge [.Vptr b₁ o₁, .Vptr b₂ o₂, .Vlong n] m E0
        (.Vint (Wrd.repr 32 (cmpBytes cs₁ cs₂))) m

/-- The table entry. -/
def memcmpSpec : FunSpec := ⟨"memcmp", memcmpSig, MemcmpSem⟩

/-! ## The obligations -/

theorem memcmp_injectWf : ExtcallInjectWf MemcmpSem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ _ hcall hm hargs hwf hwf'
  cases hcall with
  | intro b₁ o₁ b₂ o₂ n m l₁ l₂ cs₁ cs₂ hv₁ hv₂ hl₁ hl₂ hc₁ hc₂ =>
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
  obtain ⟨tl₁, htl₁, hi₁⟩ := Mem.loadbytes_inject hm hm₁ hl₁
  obtain ⟨tl₂, htl₂, hi₂⟩ := Mem.loadbytes_inject hm hm₂ hl₂
  rw [LibcStore.bytesOf_inject hc₁ hi₁, ← ha₁] at htl₁
  rw [LibcStore.bytesOf_inject hc₂ hi₂, ← ha₂] at htl₂
  exact ⟨f, _, m₁', .intro tb₁ to₁ tb₂ to₂ n m₁' l₁ l₂ cs₁ cs₂
      (Mem.weakValidPointer_inject hwf hm hm₁ ho₁ hv₁)
      (Mem.weakValidPointer_inject hwf hm hm₂ ho₂ hv₂) htl₁ htl₂ hc₁ hc₂,
    .int _, hm, Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _, MemInj.incr_refl f,
    injectSeparated_refl f m₁ m₁', hwf, hwf'⟩

theorem memcmp_memExtends : ExtcallMemExtends MemcmpSem := by
  intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
  cases hcall with
  | intro b₁ o₁ b₂ o₂ n m l₁ l₂ cs₁ cs₂ hv₁ hv₂ hl₁ hl₂ hc₁ hc₂ =>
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
  obtain ⟨tl₁, htl₁, hi₁⟩ := Mem.loadbytesExtends hext hl₁
  obtain ⟨tl₂, htl₂, hi₂⟩ := Mem.loadbytesExtends hext hl₂
  rw [LibcStore.bytesOf_inject hc₁ hi₁] at htl₁
  rw [LibcStore.bytesOf_inject hc₂ hi₂] at htl₂
  exact ⟨_, m₁', .intro b₁ o₁ b₂ o₂ n m₁' l₁ l₂ cs₁ cs₂
    (LibcMemcpy.weakValidPointer_extends hext hv₁) (LibcMemcpy.weakValidPointer_extends hext hv₂)
    htl₁ htl₂ hc₁ hc₂, .refl _, hext⟩

theorem memcmpSem_props : FunPropsDet MemcmpSem memcmpSig where
  nextblock := by
    intro _ _ _ _ _ _ h; cases h; exact Nat.le_refl _
  inject := memcmp_injectWf
  preservesWf := by
    intro _ _ _ _ _ _ h hw; cases h; exact hw
  wellTyped := by
    intro _ _ _ _ _ _ h; cases h; rfl
  maxPerm := by
    intro _ _ _ _ _ _ h _ _ _ _ hp; cases h; exact hp
  readonly := by
    intro _ _ _ _ _ _ _ _ _ _ h _ _ hl _; cases h; exact hl
  memExtends := memcmp_memExtends
  singleEvents := by
    intro _ _ _ _ _ _ h; cases h; simp [E0]
  determinate := by
    intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁ with
    | intro b₁ o₁ b₂ o₂ n m l₁ l₂ cs₁ cs₂ _ _ hl₁ hl₂ hc₁ hc₂ =>
    cases h₂ with
    | intro _ _ _ _ _ _ l₁' l₂' cs₁' cs₂' _ _ hl₁' hl₂' hc₁' hc₂' =>
    rw [hl₁] at hl₁'
    cases hl₁'
    rw [hl₂] at hl₂'
    cases hl₂'
    rw [hc₁] at hc₁'
    cases hc₁'
    rw [hc₂] at hc₂'
    cases hc₂'
    exact ⟨rfl, rfl, rfl⟩

/-! ## Executable version -/

/-- The executable `memcmp`: result value and memory, or `none` when the
relation has no transition. -/
def memcmpExec (vargs : List Val) (m : Mem) : Option (Val × Mem) :=
  match vargs with
  | [.Vptr b₁ o₁, .Vptr b₂ o₂, .Vlong n] =>
      if Mem.weakValidPointer m b₁ (Ptrofs.unsigned o₁) &&
          Mem.weakValidPointer m b₂ (Ptrofs.unsigned o₂) then
        match Mem.loadbytes m b₁ (Ptrofs.unsigned o₁) (Wrd.unsigned n),
            Mem.loadbytes m b₂ (Ptrofs.unsigned o₂) (Wrd.unsigned n) with
        | some l₁, some l₂ =>
            match LibcStore.bytesOf l₁, LibcStore.bytesOf l₂ with
            | some cs₁, some cs₂ => some (.Vint (Wrd.repr 32 (cmpBytes cs₁ cs₂)), m)
            | _, _ => none
        | _, _ => none
      else none
  | _ => none

/-- Soundness of the executable version. -/
theorem memcmpExec_sound {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : memcmpExec vargs m = some (v, m')) (ge : Senv) :
    MemcmpSem ge vargs m E0 v m' := by
  unfold memcmpExec at h
  split at h
  · rename_i b₁ o₁ b₂ o₂ n
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hv₁, hv₂⟩ := hc
      split at h
      · rename_i l₁ l₂ hl₁ hl₂
        split at h
        · rename_i cs₁ cs₂ hc₁ hc₂
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .intro b₁ o₁ b₂ o₂ n m l₁ l₂ cs₁ cs₂ hv₁ hv₂ hl₁ hl₂ hc₁ hc₂
        · cases h
      · cases h
    · cases h
  · cases h

/-- Completeness of the executable version. -/
theorem memcmpExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : MemcmpSem ge vargs m t v m') :
    t = E0 ∧ memcmpExec vargs m = some (v, m') := by
  cases h with
  | intro b₁ o₁ b₂ o₂ n m l₁ l₂ cs₁ cs₂ hv₁ hv₂ hl₁ hl₂ hc₁ hc₂ =>
      refine ⟨rfl, ?_⟩
      simp only [memcmpExec, hv₁, hv₂, Bool.true_and, if_true, hl₁, hl₂, hc₁, hc₂]

/-! ## Non-vacuity -/

/-- The call `memcmp(p, p + 1, 2)` with `p` the start of block `1`. -/
def argsC : List Val := [.Vptr 1 0, .Vptr 1 1, .Vlong 2]

theorem mem012_run : (match memcmpExec argsC LibcStore.mem012 with
    | some (.Vint r, _) => r == Wrd.repr 32 (-1)
    | _ => false) = true := by
  decide +kernel

theorem mem012_before : LibcStore.threeBytes LibcStore.mem012 = some (0, 1, 2) := by
  decide +kernel

/-- **Non-vacuity**: on a well-formed memory holding `0, 1, 2`,
`memcmp(p, p + 1, 2)` compares `0, 1` with `1, 2` and returns `-1` (`0 - 1`),
memory unchanged. -/
theorem memcmp_nonvacuous (ge : Senv) :
    Mem.Wf LibcStore.mem012 ∧
      Mem.loadbytes LibcStore.mem012 1 0 3 = some [.Byte 0, .Byte 1, .Byte 2] ∧
      MemcmpSem ge argsC LibcStore.mem012 E0 (.Vint (Wrd.repr 32 (-1))) LibcStore.mem012 := by
  refine ⟨LibcStore.mem012_wf, LibcStore.threeBytes_spec mem012_before, ?_⟩
  have h := mem012_run
  split at h
  · rename_i r m' hex
    have hsem := memcmpExec_sound hex ge
    have hm : m' = LibcStore.mem012 := by
      cases hsem; rfl
    subst hm
    simp only [beq_iff_eq] at h
    subst h
    exact hsem
  · cases h

end LibcMemcmp
end SafeCompCert
