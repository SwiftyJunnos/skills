/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcExtSpec

/-!
# `strlen` as an external-call specification

C11 7.24.6.3: `size_t strlen(const char *s)` returns the number of characters
that precede the terminating null character of the string `s`.  The call is
undefined unless `s` points to a string, i.e. a contiguous sequence of
characters terminated by a null character, all of them readable.

`StrlenSem` is that behaviour on CompCert's memory model, for x86-64
(`size_t` is 64-bit: the result is a `Vlong`, the CompCert signature
`(xptr) -> xlong` produced by the exporter for `strlen`):

* the argument is a pointer `Vptr b ofs`;
* the bytes at offsets `ofs, ofs+1, …, ofs+n-1` of block `b` are readable
  `Byte c` memvals with `c ≠ 0`, and the byte at `ofs+n` is a readable
  `Byte 0` (`StrRun`);
* the result is `Vlong n`, memory is unchanged, no event.

When this fails (a non-pointer argument, an unreadable byte before the
terminator, a non-`Byte` memval such as `Undef` or a pointer fragment) there
is no transition: the call is stuck, which counts as unsafe.  Bounds are those
of CompCert blocks, not of C sub-objects: `strlen(s.a)` may scan into the next
member of the same struct, as Csem's own pointer arithmetic allows.

Results:

* `strlenSem_props : LibcExtSpec.FunPropsDet StrlenSem strlenSig`: all
  obligations of one external function (the seven `ExtSpec.Properties`
  fields, the injection one in its `Mem.Wf` form `ExtcallInjectWf`, trace
  length, exact-trace determinacy);
* `strlenExec` (fuel-bounded scan) with `strlenExec_sound` and
  `strlenExec_complete`: the executable version agrees with the relation;
* `strlen_nonvacuous`: the relation has a transition on a concrete memory.
-/

namespace SafeCompCert
namespace LibcStrlen

open CompCert
open ExternalDeterminacy
open LibcExtSpec

/-- The CompCert signature of `size_t strlen(const char *)` on x86-64, as
produced by the exporter: `(sig (xptr) xlong (cc none f f))`. -/
def strlenSig : Signature := ⟨[.Xptr], .Xlong, ccDefault⟩

/-- The `n` bytes from offset `o` of block `b` are readable non-zero bytes,
and the byte at `o + n` is a readable zero byte. -/
def StrRun (m : Mem) (b : Block) (o : Int) (n : Nat) : Prop :=
  (∀ i : Nat, i < n → ∃ c : Byte, c ≠ 0 ∧ Mem.loadbytes m b (o + i) 1 = some [.Byte c]) ∧
    Mem.loadbytes m b (o + n) 1 = some [.Byte 0]

/-- The relational specification of `strlen`. -/
inductive StrlenSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | intro (b : Block) (ofs : Ptrofs) (m : Mem) (n : Nat) :
      StrRun m b (Ptrofs.unsigned ofs) n →
      StrlenSem ge [.Vptr b ofs] m E0 (.Vlong (Wrd.repr 64 (n : Int))) m

/-- The table entry. -/
def strlenSpec : FunSpec := ⟨"strlen", strlenSig, StrlenSem⟩

/-! ## Basic facts -/

theorem strRun_unique {m : Mem} {b : Block} {o : Int} {n n' : Nat}
    (h : StrRun m b o n) (h' : StrRun m b o n') : n = n' := by
  rcases Nat.lt_trichotomy n n' with hlt | heq | hgt
  · obtain ⟨c, hc, hl⟩ := h'.1 n hlt
    rw [h.2] at hl
    cases hl
    exact absurd rfl hc
  · exact heq
  · obtain ⟨c, hc, hl⟩ := h.1 n' hgt
    rw [h'.2] at hl
    cases hl
    exact absurd rfl hc

theorem perm_of_loadbytes1 {m : Mem} {b : Block} {o : Int} {l : List Memval}
    (h : Mem.loadbytes m b o 1 = some l) : Mem.perm m b o .Cur .Readable = true := by
  unfold Mem.loadbytes at h
  split at h
  · rename_i hr; exact Mem.rangePerm_first (by omega) hr
  · contradiction

/-- The first byte of a string is readable. -/
theorem strRun_first_readable {m : Mem} {b : Block} {o : Int} {n : Nat}
    (hrun : StrRun m b o n) : Mem.perm m b o .Cur .Readable = true := by
  cases n with
  | zero => simpa using perm_of_loadbytes1 hrun.2
  | succ k =>
      obtain ⟨_, _, hl⟩ := hrun.1 0 (Nat.succ_pos k)
      simpa using perm_of_loadbytes1 hl

theorem memvalInjectList_byte1 {f : MemInj} {c : Byte} {l : List Memval}
    (h : Memval.InjectList f [.Byte c] l) : l = [.Byte c] := by
  cases h with
  | cons hv hnil =>
      cases hnil
      cases hv
      rfl

/-! ## The obligations -/

theorem strlen_injectWf : ExtcallInjectWf StrlenSem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ _ hcall hm hargs hwf₁ hwf₁'
  cases hcall with
  | intro b ofs m n hrun =>
  cases hargs with
  | cons hv hnil =>
  cases hnil
  cases hv with
  | ptr _ _ b₂ ofs₂ δ hmap hofs =>
  have hmax : Mem.perm m₁ b (Ptrofs.unsigned ofs) .Max .Nonempty = true :=
    hwf₁.cur_perm_implies_max (Mem.perm_readable_nonempty (strRun_first_readable hrun))
  have haddr := Mem.address_inject hm ofs hmap (Or.inl hmax)
  have hu : Ptrofs.unsigned ofs₂ = Ptrofs.unsigned ofs + δ := by rw [hofs]; exact haddr
  have hbyte : ∀ (k : Nat) (c : Byte),
      Mem.loadbytes m₁ b (Ptrofs.unsigned ofs + k) 1 = some [.Byte c] →
      Mem.loadbytes m₁' b₂ (Ptrofs.unsigned ofs₂ + k) 1 = some [.Byte c] := by
    intro k c hl
    obtain ⟨l₂, hl₂, hinj⟩ := Mem.loadbytes_inject hm hmap hl
    rw [memvalInjectList_byte1 hinj] at hl₂
    rw [hu, show Ptrofs.unsigned ofs + δ + (k : Int) = Ptrofs.unsigned ofs + k + δ by omega]
    exact hl₂
  have hrun₂ : StrRun m₁' b₂ (Ptrofs.unsigned ofs₂) n := by
    refine ⟨fun i hi => ?_, hbyte n 0 hrun.2⟩
    obtain ⟨c, hc, hl⟩ := hrun.1 i hi
    exact ⟨c, hc, hbyte i c hl⟩
  exact ⟨f, _, m₁', .intro b₂ ofs₂ m₁' n hrun₂, .long _, hm,
    Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _, MemInj.incr_refl f,
    injectSeparated_refl f m₁ m₁', hwf₁, hwf₁'⟩

theorem strlen_memExtends : ExtcallMemExtends StrlenSem := by
  intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
  cases hcall with
  | intro b ofs m n hrun =>
  cases hargs with
  | cons hv hnil =>
  cases hnil
  cases hv with
  | refl =>
  have hbyte : ∀ (k : Nat) (c : Byte),
      Mem.loadbytes m₁ b (Ptrofs.unsigned ofs + k) 1 = some [.Byte c] →
      Mem.loadbytes m₁' b (Ptrofs.unsigned ofs + k) 1 = some [.Byte c] := by
    intro k c hl
    obtain ⟨l₂, hl₂, hinj⟩ := Mem.loadbytesExtends hext hl
    rw [memvalInjectList_byte1 hinj] at hl₂
    exact hl₂
  refine ⟨_, m₁', .intro b ofs m₁' n ⟨fun i hi => ?_, hbyte n 0 hrun.2⟩, .refl _, hext⟩
  obtain ⟨c, hc, hl⟩ := hrun.1 i hi
  exact ⟨c, hc, hbyte i c hl⟩

theorem strlenSem_props : FunPropsDet StrlenSem strlenSig where
  nextblock := by
    intro _ _ _ _ _ _ h; cases h; exact Nat.le_refl _
  inject := strlen_injectWf
  preservesWf := by
    intro _ _ _ _ _ _ h hw; cases h; exact hw
  wellTyped := by
    intro _ _ _ _ _ _ h; cases h; rfl
  maxPerm := by
    intro _ _ _ _ _ _ h _ _ _ _ hp; cases h; exact hp
  readonly := by
    intro _ _ _ _ _ _ _ _ _ _ h _ _ hl _; cases h; exact hl
  memExtends := strlen_memExtends
  singleEvents := by
    intro _ _ _ _ _ _ h; cases h; simp [E0]
  determinate := by
    intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁ with
    | intro b ofs m n hrun =>
    cases h₂ with
    | intro _ _ _ n' hrun' =>
    rw [strRun_unique hrun hrun']
    exact ⟨rfl, rfl, rfl⟩

/-! ## Executable version -/

/-- Scan from index `i` (relative to `o`), with `fuel` steps at most: stops
on the first readable `Byte 0` (success), on a readable non-zero `Byte`
continues, fails on anything else. -/
def scan (m : Mem) (b : Block) (o : Int) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
      match Mem.loadbytes m b (o + i) 1 with
      | some [.Byte c] => if c = 0 then some i else scan m b o fuel (i + 1)
      | _ => none

/-- The relational content of a successful scan from index `i`. -/
def RunFrom (m : Mem) (b : Block) (o : Int) (i n : Nat) : Prop :=
  i ≤ n ∧
    (∀ k : Nat, i ≤ k → k < n → ∃ c : Byte, c ≠ 0 ∧ Mem.loadbytes m b (o + k) 1 = some [.Byte c]) ∧
    Mem.loadbytes m b (o + n) 1 = some [.Byte 0]

theorem scan_iff (m : Mem) (b : Block) (o : Int) :
    ∀ (fuel i n : Nat), scan m b o fuel i = some n ↔ RunFrom m b o i n ∧ n < i + fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro i n
      simp only [scan, reduceCtorEq, false_iff, not_and]
      intro h; have := h.1; omega
  | succ fuel ih =>
      intro i n
      simp only [scan]
      split
      · rename_i c hl
        by_cases hc : c = 0
        · subst hc
          simp only [if_true, Option.some.injEq]
          constructor
          · rintro rfl
            exact ⟨⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (by omega), hl⟩, by omega⟩
          · rintro ⟨⟨hin, hk, hz⟩, _⟩
            rcases Nat.eq_or_lt_of_le hin with heq | hlt
            · exact heq
            · obtain ⟨c', hc', hl'⟩ := hk i (Nat.le_refl _) hlt
              rw [hl] at hl'; cases hl'; exact absurd rfl hc'
        · simp only [hc, if_false]
          rw [ih (i + 1) n]
          constructor
          · rintro ⟨⟨hin, hk, hz⟩, hlt⟩
            refine ⟨⟨by omega, fun k h1 h2 => ?_, hz⟩, by omega⟩
            rcases Nat.eq_or_lt_of_le h1 with heq | hlt'
            · subst heq; exact ⟨c, hc, hl⟩
            · exact hk k hlt' h2
          · rintro ⟨⟨hin, hk, hz⟩, hlt⟩
            rcases Nat.eq_or_lt_of_le hin with heq | hlt'
            · subst heq; rw [hl] at hz; cases hz; exact absurd rfl hc
            · exact ⟨⟨hlt', fun k h1 h2 => hk k (by omega) h2, hz⟩, by omega⟩
      · rename_i hnot
        simp only [reduceCtorEq, false_iff, not_and]
        intro ⟨hin, hk, hz⟩ _
        rcases Nat.eq_or_lt_of_le hin with heq | hlt
        · subst heq; exact hnot 0 hz
        · obtain ⟨c, _, hl⟩ := hk i (Nat.le_refl _) hlt
          exact hnot c hl

theorem scan_zero_iff (m : Mem) (b : Block) (o : Int) (fuel n : Nat) :
    scan m b o fuel 0 = some n ↔ StrRun m b o n ∧ n < fuel := by
  rw [scan_iff]
  constructor
  · rintro ⟨⟨_, hk, hz⟩, hlt⟩
    exact ⟨⟨fun i hi => hk i (Nat.zero_le _) hi, hz⟩, by omega⟩
  · rintro ⟨⟨hk, hz⟩, hlt⟩
    exact ⟨⟨Nat.zero_le _, fun k _ h2 => hk k h2, hz⟩, by omega⟩

/-- The executable `strlen`: result value and memory, or `none` when the
relation has no transition (within `fuel` characters). -/
def strlenExec (fuel : Nat) (vargs : List Val) (m : Mem) : Option (Val × Mem) :=
  match vargs with
  | [.Vptr b ofs] =>
      (scan m b (Ptrofs.unsigned ofs) fuel 0).map
        (fun n => (.Vlong (Wrd.repr 64 (n : Int)), m))
  | _ => none

/-- Soundness of the executable version. -/
theorem strlenExec_sound {fuel : Nat} {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : strlenExec fuel vargs m = some (v, m')) (ge : Senv) :
    StrlenSem ge vargs m E0 v m' := by
  unfold strlenExec at h
  split at h
  · rename_i b ofs
    cases hs : scan m b (Ptrofs.unsigned ofs) fuel 0 with
    | none => rw [hs] at h; cases h
    | some n =>
        rw [hs] at h
        cases h
        exact .intro b ofs m n ((scan_zero_iff _ _ _ _ _).mp hs).1
  · cases h

/-- Completeness of the executable version: every transition of the relation
is computed, by any fuel larger than the string length. -/
theorem strlenExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : StrlenSem ge vargs m t v m') :
    t = E0 ∧ ∃ n : Nat, ∀ fuel, n < fuel → strlenExec fuel vargs m = some (v, m') := by
  cases h with
  | intro b ofs m n hrun =>
      refine ⟨rfl, n, fun fuel hlt => ?_⟩
      simp only [strlenExec]
      rw [(scan_zero_iff _ _ _ _ _).mpr ⟨hrun, hlt⟩]
      rfl

/-! ## Non-vacuity -/

/-- One block (block 1) holding the string `"a"`: bytes `'a'` and `0` at
offsets `0` and `1`. -/
def memA : Mem :=
  let m₁ := (Mem.alloc Mem.empty 0 2).1
  match Mem.storebytes m₁ 1 0 [.Byte 97, .Byte 0] with
  | some m => m
  | none => m₁

theorem memA_scan : scan memA 1 0 2 0 = some 1 := by decide +kernel

/-- **Non-vacuity**: `strlen("a")` returns `1`. -/
theorem strlen_nonvacuous (ge : Senv) :
    StrlenSem ge [.Vptr 1 0] memA E0 (.Vlong (Wrd.repr 64 1)) memA :=
  .intro 1 0 memA 1 ((scan_zero_iff _ _ _ _ _).mp memA_scan).1

end LibcStrlen
end SafeCompCert
