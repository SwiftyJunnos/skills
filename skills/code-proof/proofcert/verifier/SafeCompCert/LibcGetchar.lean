/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcExtSpec

/-!
# `getchar` as an external-call specification

C11 7.21.7.6 / 7.21.7.5: `int getchar(void)` reads the next character from
`stdin` and returns it as an `unsigned char` converted to `int`, or returns
`EOF` (`-1` in glibc) at end of file (or on a read error).

The exporter compiles a call to `getchar` declared by `<stdio.h>` on x86-64
to `EF_external "getchar" (sig () xint (cc none f f))` (`getcharSig`): an
ordinary exact table entry.  glibc also has an inline definition
(`getchar(void) { return getc(stdin); }` in `bits/stdio.h`), but only under
`__USE_EXTERN_INLINES`, i.e. when compiling with optimisation
(`__OPTIMIZE__`), which CompCert's preprocessing does not define: the call
stays a call to the external function `getchar`.  `getc`, `fgetc` and
`getchar_unlocked` are not specified (no transition).

`GetcharSem`:

* no argument; the result is any `r` with `r = -1` (`EOF`) or
  `0 ≤ r ≤ 255` (`GetcharResult r`), as `Vint r`;
* one event `Event_syscall "getchar" [] (EVint r)` (`inEvent r`) recording
  the value read; memory unchanged.

The input is not part of the C state: it is the trace.  So `getchar` is not
exact-trace determinate (two calls from the same state may return different
characters, with different traces: `getcharSem_not_determinate`), but it is
determinate given the trace (`SemTraceDeterminate`): the event is the result.
Read errors are not distinguished from end of file (both give `EOF`).

**`EOF` is not sticky here.**  Each call may return any possible result,
whatever the earlier calls returned: a byte after `EOF` is allowed.  C11
7.21.7.1p3 (`fgetc`, hence `getc` / `getchar`) makes end of file sticky
through the stream's end-of-file indicator: once it is set, `getchar`
returns `EOF` until `clearerr` (glibc ≥ 2.28 does so; earlier glibc read
again from a terminal).  The specification deliberately over-approximates
this: it allows more runs than C, so `CSem_safe LibcSpec.libc p` (every run
of `p` is safe) is a stronger statement, not a weaker one.  The price is on
the other side: a run stuck only after a byte read past `EOF` refutes
`CsemSafe LibcSpec.libc` while no glibc run follows it (a `STUCK` report of
`csem-explore` may rely on such an input, `docs/wfq/d_explorer.md`).

* `getcharSem_props : FunProps GetcharSem getcharSig`;
* `getcharSem_not_determinate : ¬ SemDeterminate GetcharSem`;
* `getcharExec r` (the result `r` is the input, given by the caller: the
  executable libc takes it from its world) with `getcharExec_sound` /
  `getcharExec_complete`;
* the remaining input as a list of values `inp : List Int` (one per call):
  `inputValue inp` (the result of the next call: the first value, or `EOF`
  when `inp` is empty or its first value is not a possible result;
  `inputValue_result`), `inputAfter inp t` (one value consumed per input
  event of `t`), `bytesInput` (a standard input given as bytes);
* `getchar_nonvacuous`: `getchar()` may return `65` (`A`), `255`, or `EOF`;
  `getchar` with an argument is stuck.
-/

namespace SafeCompCert
namespace LibcGetchar

open CompCert
open ExternalDeterminacy
open LibcExtSpec

/-- `(sig () xint (cc none f f))`. -/
def getcharSig : Signature := ⟨[], .Xint, ccDefault⟩

/-- `EOF` in glibc. -/
def eof : Int := -1

/-- A possible result of `getchar`: a character as an `unsigned char`
converted to `int`, or `EOF`. -/
def GetcharResult (r : Int) : Prop := r = eof ∨ (0 ≤ r ∧ r ≤ 255)

instance (r : Int) : Decidable (GetcharResult r) := by
  unfold GetcharResult; infer_instance

/-- The event of a `getchar` call that returns `r`. -/
def inEvent (r : Int) : Event := .Event_syscall "getchar" [] (.EVint (Wrd.repr 32 r))

/-- The relational specification of `getchar`. -/
inductive GetcharSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | intro (m : Mem) (r : Int) : GetcharResult r →
      GetcharSem ge [] m [inEvent r] (.Vint (Wrd.repr 32 r)) m

/-- The table entry. -/
def getcharSpec : FunSpec := ⟨"getchar", getcharSig, GetcharSem⟩

theorem getcharSem_props : FunProps GetcharSem getcharSig where
  nextblock := by
    intro _ _ _ _ _ _ hc; cases hc; exact Nat.le_refl _
  inject := by
    intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ _ hcall hm hargs hwf₁ hwf₁'
    cases hcall with
    | intro _ r hr =>
    cases hargs
    exact ⟨f, _, m₁', .intro m₁' r hr, .int _, hm,
      Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _, MemInj.incr_refl f,
      injectSeparated_refl f m₁ m₁', hwf₁, hwf₁'⟩
  preservesWf := by
    intro _ _ _ _ _ _ hc hw; cases hc; exact hw
  wellTyped := by
    intro _ _ _ _ _ _ hc; cases hc; rfl
  maxPerm := by
    intro _ _ _ _ _ _ hc _ _ _ _ hp; cases hc; exact hp
  readonly := by
    intro _ _ _ _ _ _ _ _ _ _ hc _ _ hl _; cases hc; exact hl
  memExtends := by
    intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
    cases hcall with
    | intro _ r hr =>
    cases hargs
    exact ⟨_, m₁', .intro m₁' r hr, .refl _, hext⟩
  singleEvents := by
    intro _ _ _ _ _ _ hc; cases hc; simp
  determinate := by
    intro _ _ _ t _ _ _ _ h₁ h₂
    generalize ht : t = t₂ at h₂
    cases h₁ with
    | intro _ r₁ _ =>
    cases h₂ with
    | intro _ r₂ _ =>
    simp only [inEvent, List.cons.injEq, Event.Event_syscall.injEq, Eventval.EVint.injEq,
      and_true, true_and] at ht
    rw [ht]
    exact ⟨rfl, rfl⟩

/-- **`getchar` is not exact-trace determinate**: from the same arguments
and memory it may return `0` or `1`. -/
theorem getcharSem_not_determinate : ¬ SemDeterminate GetcharSem := by
  intro h
  let ge : Senv := ⟨fun _ => none, fun _ => false, fun _ => none, fun _ => false, 1⟩
  have h0 : GetcharSem ge [] Mem.empty [inEvent 0] (.Vint (Wrd.repr 32 0)) Mem.empty :=
    .intro _ 0 (Or.inr ⟨by decide, by decide⟩)
  have h1 : GetcharSem ge [] Mem.empty [inEvent 1] (.Vint (Wrd.repr 32 1)) Mem.empty :=
    .intro _ 1 (Or.inr ⟨by decide, by decide⟩)
  have := (h _ _ _ _ _ _ _ _ _ h0 h1).2.1
  simp only [Val.Vint.injEq] at this
  exact absurd this (by decide)

/-- The traces of `getchar`: one input event. -/
theorem getcharSem_trace {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val}
    {m' : Mem} (h : GetcharSem ge vargs m t v m') : ∃ r, GetcharResult r ∧ t = [inEvent r] := by
  cases h with
  | intro _ r hr => exact ⟨r, hr, rfl⟩

/-! ## Executable version -/

/-- The executable `getchar`, given the value `r` read (from the caller's
standard input). -/
def getcharExec (r : Int) (vargs : List Val) (m : Mem) : Option (Trace × Val × Mem) :=
  match vargs with
  | [] => if GetcharResult r then some ([inEvent r], .Vint (Wrd.repr 32 r), m) else none
  | _ => none

theorem getcharExec_sound {r : Int} {vargs : List Val} {m : Mem} {t : Trace} {v : Val}
    {m' : Mem} (h : getcharExec r vargs m = some (t, v, m')) (ge : Senv) :
    GetcharSem ge vargs m t v m' := by
  unfold getcharExec at h
  split at h
  · split at h
    · rename_i hr
      cases h
      exact .intro m r hr
    · cases h
  · cases h

theorem getcharExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val}
    {m' : Mem} (h : GetcharSem ge vargs m t v m') :
    ∃ r, t = [inEvent r] ∧ getcharExec r vargs m = some (t, v, m') := by
  cases h with
  | intro _ r hr => exact ⟨r, rfl, by simp [getcharExec, hr]⟩

/-- The value the next `getchar` returns on the remaining input `inp` (one
value per call): its first value, or `EOF` when `inp` is empty or its first
value is not a possible result. -/
def inputValue : List Int → Int
  | [] => eof
  | r :: _ => if GetcharResult r then r else eof

theorem inputValue_result (inp : List Int) : GetcharResult (inputValue inp) := by
  cases inp with
  | nil => exact Or.inl rfl
  | cons r _ =>
      simp only [inputValue]
      split
      · assumption
      · exact Or.inl rfl

/-- The remaining input after a trace: one value consumed per input event. -/
def inputAfter : List Int → Trace → List Int
  | inp, [] => inp
  | inp, .Event_syscall "getchar" _ _ :: t => inputAfter inp.tail t
  | inp, _ :: t => inputAfter inp t

/-- A standard input given as bytes: each byte as an `unsigned char`. -/
def bytesInput (bs : List Byte) : List Int := bs.map Wrd.unsigned

/-! ## Non-vacuity -/

/-- **Non-vacuity**: on the (well-formed) empty memory, `getchar()` may
return `65` (`A`), `255` or `EOF`, each recorded in its event; it cannot
return `256`; `getchar` with an argument has no transition. -/
theorem getchar_nonvacuous (ge : Senv) :
    Mem.Wf Mem.empty ∧
      GetcharSem ge [] Mem.empty [inEvent 65] (.Vint (Wrd.repr 32 65)) Mem.empty ∧
      GetcharSem ge [] Mem.empty [inEvent 255] (.Vint (Wrd.repr 32 255)) Mem.empty ∧
      GetcharSem ge [] Mem.empty [inEvent eof] (.Vint (Wrd.repr 32 (-1))) Mem.empty ∧
      (∀ t m', ¬ GetcharSem ge [] Mem.empty t (.Vint (Wrd.repr 32 256)) m') ∧
      ∀ t v m', ¬ GetcharSem ge [.Vint 0] Mem.empty t v m' := by
  refine ⟨Mem.wf_empty, .intro _ _ (Or.inr ⟨by decide, by decide⟩),
    .intro _ _ (Or.inr ⟨by decide, by decide⟩), .intro _ _ (Or.inl rfl), ?_, ?_⟩
  · intro t m' h
    generalize hv : Val.Vint (Wrd.repr 32 256) = v at h
    cases h with
    | intro _ r hr =>
        simp only [Val.Vint.injEq] at hv
        have hu := congrArg Wrd.unsigned hv
        simp only [Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt] at hu
        rcases hr with rfl | ⟨h0, h1⟩
        · simp [eof] at hu
        · omega
  · intro t v m' h; cases h

end LibcGetchar
end SafeCompCert
