/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcStrlen

/-!
# Helpers for the libc functions that scan bytes

`strchr`, `strcmp`, `strncmp`, `memchr` and `strcspn` read characters one at
a time, from the start of their argument(s), and stop at the first character
(or pair of characters) that satisfies a stop condition, or after `n`
characters.  They leave memory unchanged.  This module states that reading
pattern once, over an abstract reader, and proves the facts the
specifications share.

* A reader `rd : Nat → Option α` gives the item at index `i`, or `none` when
  it cannot be read.  `readByte m b o` reads the memval at offset `o + i` of
  block `b` and succeeds only on a readable `Byte` (an `Undef` memval or a
  pointer fragment fails, as for `strlen`); `readPair` reads two such bytes
  at the same index of two blocks.
* `NoStop rd stop i xs`: from index `i`, the reader yields the items `xs`,
  none of which satisfies `stop`.
* `Found rd stop xs c`: from index `0`, the items `xs` do not stop, and the
  next item `c` stops.  The index of `c` is `xs.length`.
* `scan rd stop fuel i`: the executable scan, with `scan_found_iff` and
  `scan_none_iff`.
* Uniqueness (`found_unique`, `found_noStop_absurd`), monotonicity in the
  reader (`found_mono`, `noStop_mono`), and transport of `readByte` through
  memory injections and extensions.
* `addr_of_perm`: the injected offset of a pointer whose first byte is
  readable.
-/

namespace SafeCompCert
namespace LibcScan

open CompCert

universe u
variable {α : Type u}

/-! ## Readers and scans -/

/-- From index `i`, the reader yields the items `xs`, none of which stops. -/
def NoStop (rd : Nat → Option α) (stop : α → Bool) : Nat → List α → Prop
  | _, [] => True
  | i, x :: xs => rd i = some x ∧ stop x = false ∧ NoStop rd stop (i + 1) xs

/-- From index `0`, the items `xs` do not stop and the next item, `c`, does. -/
def Found (rd : Nat → Option α) (stop : α → Bool) (xs : List α) (c : α) : Prop :=
  NoStop rd stop 0 xs ∧ rd xs.length = some c ∧ stop c = true

theorem noStop_get {rd : Nat → Option α} {stop : α → Bool} :
    ∀ {i : Nat} {xs : List α}, NoStop rd stop i xs →
      ∀ j, j < xs.length → ∃ x, rd (i + j) = some x ∧ stop x = false := by
  intro i xs
  induction xs generalizing i with
  | nil => intro _ j hj; simp at hj
  | cons x xs ih =>
      intro ⟨hr, hs, ht⟩ j hj
      cases j with
      | zero => exact ⟨x, by simpa using hr, hs⟩
      | succ j =>
          obtain ⟨y, hy, hys⟩ := ih ht j (by simp at hj; omega)
          exact ⟨y, by rw [show i + (j + 1) = i + 1 + j by omega]; exact hy, hys⟩

/-- The first stopping item is unique. -/
theorem stop_unique {rd : Nat → Option α} {stop : α → Bool} :
    ∀ {i : Nat} {xs ys : List α} {c d : α},
      NoStop rd stop i xs → rd (i + xs.length) = some c → stop c = true →
      NoStop rd stop i ys → rd (i + ys.length) = some d → stop d = true →
      xs = ys ∧ c = d := by
  intro i xs
  induction xs generalizing i with
  | nil =>
      intro ys c d _ hc hsc hy hd hsd
      cases ys with
      | nil =>
          simp only [List.length_nil, Nat.add_zero] at hc hd
          rw [hc] at hd
          cases hd
          exact ⟨rfl, rfl⟩
      | cons y ys =>
          obtain ⟨hr, hs, _⟩ := hy
          simp only [List.length_nil, Nat.add_zero] at hc
          rw [hc] at hr
          cases hr
          rw [hsc] at hs
          cases hs
  | cons x xs ih =>
      intro ys c d hx hc hsc hy hd hsd
      obtain ⟨hrx, hsx, htx⟩ := hx
      cases ys with
      | nil =>
          simp only [List.length_nil, Nat.add_zero] at hd
          rw [hd] at hrx
          cases hrx
          rw [hsd] at hsx
          cases hsx
      | cons y ys =>
          obtain ⟨hry, _, hty⟩ := hy
          rw [hrx] at hry
          cases hry
          have hc' : rd (i + 1 + xs.length) = some c := by
            rw [show i + 1 + xs.length = i + (x :: xs).length by simp; omega]; exact hc
          have hd' : rd (i + 1 + ys.length) = some d := by
            rw [show i + 1 + ys.length = i + (x :: ys).length by simp; omega]; exact hd
          obtain ⟨rfl, rfl⟩ := ih htx hc' hsc hty hd' hsd
          exact ⟨rfl, rfl⟩

theorem found_unique {rd : Nat → Option α} {stop : α → Bool} {xs ys : List α} {c d : α}
    (h₁ : Found rd stop xs c) (h₂ : Found rd stop ys d) : xs = ys ∧ c = d :=
  stop_unique h₁.1 (by simpa using h₁.2.1) h₁.2.2 h₂.1 (by simpa using h₂.2.1) h₂.2.2

/-- A stop within the first `ys.length` items contradicts `NoStop` on `ys`. -/
theorem found_noStop_absurd {rd : Nat → Option α} {stop : α → Bool} {xs ys : List α} {c : α}
    (h₁ : Found rd stop xs c) (h₂ : NoStop rd stop 0 ys) (hlt : xs.length < ys.length) :
    False := by
  obtain ⟨x, hx, hsx⟩ := noStop_get h₂ xs.length hlt
  rw [Nat.zero_add, h₁.2.1] at hx
  cases hx
  rw [h₁.2.2] at hsx
  cases hsx

theorem noStop_unique_len {rd : Nat → Option α} {stop : α → Bool} :
    ∀ {i : Nat} {xs ys : List α}, NoStop rd stop i xs → NoStop rd stop i ys →
      xs.length = ys.length → xs = ys := by
  intro i xs
  induction xs generalizing i with
  | nil => intro ys _ _ h; cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
      intro ys hx hy h
      cases ys with
      | nil => simp at h
      | cons y ys =>
          obtain ⟨hrx, _, htx⟩ := hx
          obtain ⟨hry, _, hty⟩ := hy
          rw [hrx] at hry
          cases hry
          rw [ih htx hty (by simpa using h)]

/-- `NoStop` only depends on the items the reader yields. -/
theorem noStop_mono {rd rd' : Nat → Option α} {stop : α → Bool}
    (h : ∀ i x, rd i = some x → rd' i = some x) :
    ∀ {i : Nat} {xs : List α}, NoStop rd stop i xs → NoStop rd' stop i xs := by
  intro i xs
  induction xs generalizing i with
  | nil => intro _; trivial
  | cons x xs ih => intro ⟨hr, hs, ht⟩; exact ⟨h _ _ hr, hs, ih ht⟩

theorem found_mono {rd rd' : Nat → Option α} {stop : α → Bool}
    (h : ∀ i x, rd i = some x → rd' i = some x) {xs : List α} {c : α}
    (hf : Found rd stop xs c) : Found rd' stop xs c :=
  ⟨noStop_mono h hf.1, h _ _ hf.2.1, hf.2.2⟩

/-- The first item of a successful scan is readable. -/
theorem found_rd0 {rd : Nat → Option α} {stop : α → Bool} {xs : List α} {c : α}
    (h : Found rd stop xs c) : ∃ x, rd 0 = some x := by
  cases xs with
  | nil => exact ⟨c, h.2.1⟩
  | cons x _ => exact ⟨x, h.1.1⟩

theorem noStop_rd0 {rd : Nat → Option α} {stop : α → Bool} {xs : List α}
    (h : NoStop rd stop 0 xs) (hne : 0 < xs.length) : ∃ x, rd 0 = some x := by
  obtain ⟨x, hx, _⟩ := noStop_get h 0 hne
  exact ⟨x, hx⟩

/-! ## Executable scan -/

/-- Scan from index `i`, at most `fuel` items: `some (xs, some c)` when `c`
stops after the non-stopping items `xs`; `some (xs, none)` when `fuel` items
were read and none stops; `none` when an item cannot be read. -/
def scan (rd : Nat → Option α) (stop : α → Bool) : Nat → Nat → Option (List α × Option α)
  | 0, _ => some ([], none)
  | fuel + 1, i =>
      match rd i with
      | some x =>
          if stop x then some ([], some x)
          else (scan rd stop fuel (i + 1)).map (fun p => (x :: p.1, p.2))
      | none => none

theorem scan_found_iff (rd : Nat → Option α) (stop : α → Bool) :
    ∀ (fuel i : Nat) (xs : List α) (c : α),
      scan rd stop fuel i = some (xs, some c) ↔
        NoStop rd stop i xs ∧ rd (i + xs.length) = some c ∧ stop c = true ∧
          xs.length < fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro i xs c
      simp only [scan, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_iff,
        not_and]
      intro _ _ _ h; omega
  | succ fuel ih =>
      intro i xs c
      simp only [scan]
      split
      · rename_i x hx
        by_cases hs : stop x = true
        · simp only [hs, if_true, Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨trivial, by simpa using hx, hs, by simp⟩
          · rintro ⟨hn, hc, hsc, _⟩
            cases xs with
            | nil => simp only [List.length_nil, Nat.add_zero] at hc; rw [hx] at hc; cases hc
                     exact ⟨rfl, rfl⟩
            | cons y ys =>
                obtain ⟨hy, hsy, _⟩ := hn
                rw [hx] at hy; cases hy; rw [hs] at hsy; cases hsy
        · have hs' : stop x = false := by simpa using hs
          simp only [hs', Bool.false_eq_true, if_false]
          constructor
          · intro h
            cases hsc : scan rd stop fuel (i + 1) with
            | none => rw [hsc] at h; cases h
            | some p =>
                rw [hsc] at h
                obtain ⟨ys, r⟩ := p
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨hn, hc, hsc', hlt⟩ := (ih (i + 1) ys c).mp hsc
                refine ⟨⟨hx, hs', hn⟩, ?_, hsc', by simp; omega⟩
                rw [show i + (x :: ys).length = i + 1 + ys.length by simp; omega]; exact hc
          · rintro ⟨hn, hc, hsc, hlt⟩
            cases xs with
            | nil => simp only [List.length_nil, Nat.add_zero] at hc; rw [hx] at hc; cases hc
                     rw [hsc] at hs'; cases hs'
            | cons y ys =>
                obtain ⟨hy, _, hn'⟩ := hn
                rw [hx] at hy; cases hy
                have := (ih (i + 1) ys c).mpr ⟨hn', by
                  rw [show i + 1 + ys.length = i + (x :: ys).length by simp; omega]; exact hc,
                  hsc, by simp at hlt; omega⟩
                rw [this]
                rfl
      · rename_i hx
        simp only [reduceCtorEq, false_iff, not_and]
        intro hn hc _ _
        cases xs with
        | nil => simp only [List.length_nil, Nat.add_zero] at hc; rw [hx] at hc; cases hc
        | cons y _ => have := hn.1; rw [hx] at this; cases this

theorem scan_none_iff (rd : Nat → Option α) (stop : α → Bool) :
    ∀ (fuel i : Nat) (xs : List α),
      scan rd stop fuel i = some (xs, none) ↔ NoStop rd stop i xs ∧ xs.length = fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro i xs
      simp only [scan, Option.some.injEq, Prod.mk.injEq, and_true]
      constructor
      · rintro rfl; exact ⟨trivial, rfl⟩
      · rintro ⟨_, h⟩; exact (List.eq_nil_of_length_eq_zero h).symm
  | succ fuel ih =>
      intro i xs
      simp only [scan]
      split
      · rename_i x hx
        by_cases hs : stop x = true
        · simp only [hs, if_true, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false,
            false_iff, not_and]
          intro hn hl
          cases xs with
          | nil => simp at hl
          | cons y _ =>
              obtain ⟨hy, hsy, _⟩ := hn
              rw [hx] at hy; cases hy; rw [hs] at hsy; cases hsy
        · have hs' : stop x = false := by simpa using hs
          simp only [hs', Bool.false_eq_true, if_false]
          constructor
          · intro h
            cases hsc : scan rd stop fuel (i + 1) with
            | none => rw [hsc] at h; cases h
            | some p =>
                rw [hsc] at h
                obtain ⟨ys, r⟩ := p
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨hn, hl⟩ := (ih (i + 1) ys).mp hsc
                exact ⟨⟨hx, hs', hn⟩, by simp [hl]⟩
          · rintro ⟨hn, hl⟩
            cases xs with
            | nil => simp at hl
            | cons y ys =>
                obtain ⟨hy, _, hn'⟩ := hn
                rw [hx] at hy; cases hy
                rw [(ih (i + 1) ys).mpr ⟨hn', by simpa using hl⟩]
                rfl
      · rename_i hx
        simp only [reduceCtorEq, false_iff, not_and]
        intro hn hl
        cases xs with
        | nil => simp at hl
        | cons y _ => have := hn.1; rw [hx] at this; cases this

theorem scan_found (rd : Nat → Option α) (stop : α → Bool) {fuel : Nat} {xs : List α} {c : α} :
    scan rd stop fuel 0 = some (xs, some c) ↔ Found rd stop xs c ∧ xs.length < fuel := by
  rw [scan_found_iff, Nat.zero_add]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩, fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩

theorem scan_none (rd : Nat → Option α) (stop : α → Bool) {fuel : Nat} {xs : List α} :
    scan rd stop fuel 0 = some (xs, none) ↔ NoStop rd stop 0 xs ∧ xs.length = fuel :=
  scan_none_iff rd stop fuel 0 xs

/-- A failing scan rules out every stop: some item before the stop could not
be read. -/
theorem scan_none_not_stop (rd : Nat → Option α) (stop : α → Bool) :
    ∀ (fuel i : Nat) (xs : List α) (c : α), scan rd stop fuel i = none →
      NoStop rd stop i xs → rd (i + xs.length) = some c → stop c = true → False := by
  intro fuel
  induction fuel with
  | zero => intro i xs c h; simp [scan] at h
  | succ fuel ih =>
      intro i xs c h hn hc hsc
      simp only [scan] at h
      split at h
      · rename_i x hx
        by_cases hs : stop x = true
        · simp [hs] at h
        · have hs' : stop x = false := by simpa using hs
          simp only [hs', Bool.false_eq_true, if_false, Option.map_eq_none_iff] at h
          cases xs with
          | nil =>
              simp only [List.length_nil, Nat.add_zero] at hc
              rw [hx] at hc; cases hc; rw [hsc] at hs'; cases hs'
          | cons y ys =>
              obtain ⟨hy, _, hn'⟩ := hn
              rw [hx] at hy; cases hy
              exact ih (i + 1) ys c h hn' (by
                rw [show i + 1 + ys.length = i + (x :: ys).length by simp; omega]; exact hc) hsc
      · rename_i hx
        cases xs with
        | nil => simp only [List.length_nil, Nat.add_zero] at hc; rw [hx] at hc; cases hc
        | cons y _ => have := hn.1; rw [hx] at this; cases this

/-- A failing scan of `fuel` items rules out `fuel` non-stopping items. -/
theorem scan_none_not_noStop (rd : Nat → Option α) (stop : α → Bool) :
    ∀ (fuel i : Nat) (xs : List α), scan rd stop fuel i = none →
      NoStop rd stop i xs → fuel ≤ xs.length → False := by
  intro fuel
  induction fuel with
  | zero => intro i xs h; simp [scan] at h
  | succ fuel ih =>
      intro i xs h hn hle
      simp only [scan] at h
      cases xs with
      | nil => simp at hle
      | cons y ys =>
          obtain ⟨hy, hsy, hn'⟩ := hn
          rw [hy] at h
          simp only [hsy, Bool.false_eq_true, if_false, Option.map_eq_none_iff] at h
          exact ih (i + 1) ys h hn' (by simp at hle; omega)

theorem scan_none_not_found {rd : Nat → Option α} {stop : α → Bool} {fuel : Nat}
    (h : scan rd stop fuel 0 = none) {xs : List α} {c : α} : ¬ Found rd stop xs c :=
  fun hf => scan_none_not_stop rd stop fuel 0 xs c h hf.1 (by simpa using hf.2.1) hf.2.2

/-! ## Reading bytes of memory -/

/-- The character at offset `o + i` of block `b`: a readable `Byte`; any
other memval, or an unreadable location, has no character. -/
def readByte (m : Mem) (b : Block) (o : Int) (i : Nat) : Option Byte :=
  match Mem.loadbytes m b (o + i) 1 with
  | some [.Byte c] => some c
  | _ => none

/-- The characters at index `i` of two byte sequences. -/
def readPair (m : Mem) (b₁ : Block) (o₁ : Int) (b₂ : Block) (o₂ : Int) (i : Nat) :
    Option (Byte × Byte) :=
  match readByte m b₁ o₁ i, readByte m b₂ o₂ i with
  | some x, some y => some (x, y)
  | _, _ => none

theorem readByte_iff {m : Mem} {b : Block} {o : Int} {i : Nat} {c : Byte} :
    readByte m b o i = some c ↔ Mem.loadbytes m b (o + i) 1 = some [.Byte c] := by
  unfold readByte
  constructor
  · intro h
    split at h
    · rename_i c' hl; cases h; exact hl
    · cases h
  · intro h; rw [h]

theorem readPair_iff {m : Mem} {b₁ : Block} {o₁ : Int} {b₂ : Block} {o₂ : Int} {i : Nat}
    {x y : Byte} :
    readPair m b₁ o₁ b₂ o₂ i = some (x, y) ↔
      readByte m b₁ o₁ i = some x ∧ readByte m b₂ o₂ i = some y := by
  unfold readPair
  constructor
  · intro h
    split at h
    · rename_i x' y' h₁ h₂; cases h; exact ⟨h₁, h₂⟩
    · cases h
  · rintro ⟨h₁, h₂⟩; rw [h₁, h₂]

theorem readByte_perm {m : Mem} {b : Block} {o : Int} {i : Nat} {c : Byte}
    (h : readByte m b o i = some c) : Mem.perm m b (o + i) .Cur .Readable = true :=
  LibcStrlen.perm_of_loadbytes1 (readByte_iff.mp h)

theorem readByte_perm0 {m : Mem} {b : Block} {o : Int} {c : Byte}
    (h : readByte m b o 0 = some c) : Mem.perm m b o .Cur .Readable = true := by
  simpa using readByte_perm h

/-- A character read in the source memory of an injection is read at the
injected location of the target memory. -/
theorem readByte_inject {f : MemInj} {m m' : Mem} (hm : Mem.Inject f m m') {b b' : Block}
    {δ : Int} (hmap : f b = some (b', δ)) {o : Int} :
    ∀ i c, readByte m b o i = some c → readByte m' b' (o + δ) i = some c := by
  intro i c h
  obtain ⟨l₂, hl₂, hinj⟩ := Mem.loadbytes_inject hm hmap (readByte_iff.mp h)
  rw [LibcStrlen.memvalInjectList_byte1 hinj] at hl₂
  apply readByte_iff.mpr
  rw [show o + δ + (i : Int) = o + i + δ by omega]
  exact hl₂

theorem readByte_extends {m m' : Mem} (hext : Mem.Extends m m') {b : Block} {o : Int} :
    ∀ i c, readByte m b o i = some c → readByte m' b o i = some c := by
  intro i c h
  obtain ⟨l₂, hl₂, hinj⟩ := Mem.loadbytesExtends hext (readByte_iff.mp h)
  rw [LibcStrlen.memvalInjectList_byte1 hinj] at hl₂
  exact readByte_iff.mpr hl₂

theorem readPair_inject {f : MemInj} {m m' : Mem} (hm : Mem.Inject f m m')
    {b₁ b₁' b₂ b₂' : Block} {δ₁ δ₂ : Int} (hmap₁ : f b₁ = some (b₁', δ₁))
    (hmap₂ : f b₂ = some (b₂', δ₂)) {o₁ o₂ : Int} :
    ∀ i p, readPair m b₁ o₁ b₂ o₂ i = some p →
      readPair m' b₁' (o₁ + δ₁) b₂' (o₂ + δ₂) i = some p := by
  rintro i ⟨x, y⟩ h
  obtain ⟨h₁, h₂⟩ := readPair_iff.mp h
  exact readPair_iff.mpr ⟨readByte_inject hm hmap₁ i x h₁, readByte_inject hm hmap₂ i y h₂⟩

theorem readPair_extends {m m' : Mem} (hext : Mem.Extends m m') {b₁ b₂ : Block} {o₁ o₂ : Int} :
    ∀ i p, readPair m b₁ o₁ b₂ o₂ i = some p → readPair m' b₁ o₁ b₂ o₂ i = some p := by
  rintro i ⟨x, y⟩ h
  obtain ⟨h₁, h₂⟩ := readPair_iff.mp h
  exact readPair_iff.mpr ⟨readByte_extends hext i x h₁, readByte_extends hext i y h₂⟩

/-! ## Terminated strings -/

/-- The scan for the terminator stops on `0`. -/
def nulStop (x : Byte) : Bool := x == 0

/-- A string at offset `o` of block `b`: the characters up to and including
the terminating `0` are readable `Byte`s, as `strlen` requires. -/
def Terminated (m : Mem) (b : Block) (o : Int) : Prop :=
  ∃ ys z, Found (readByte m b o) nulStop ys z

theorem terminated_inject {f : MemInj} {m m' : Mem} (hm : Mem.Inject f m m') {b b' : Block}
    {δ : Int} (hmap : f b = some (b', δ)) {o : Int} :
    Terminated m b o → Terminated m' b' (o + δ) := by
  rintro ⟨ys, z, h⟩
  exact ⟨ys, z, found_mono (readByte_inject hm hmap) h⟩

theorem terminated_extends {m m' : Mem} (hext : Mem.Extends m m') {b : Block} {o : Int} :
    Terminated m b o → Terminated m' b o := by
  rintro ⟨ys, z, h⟩
  exact ⟨ys, z, found_mono (readByte_extends hext) h⟩

/-- The executable check: the terminator is found within `fuel` characters. -/
def termCheck (m : Mem) (b : Block) (o : Int) (fuel : Nat) : Bool :=
  match scan (readByte m b o) nulStop fuel 0 with
  | some (_, some _) => true
  | _ => false

theorem termCheck_sound {m : Mem} {b : Block} {o : Int} {fuel : Nat}
    (h : termCheck m b o fuel = true) : Terminated m b o := by
  unfold termCheck at h
  split at h
  · rename_i ys z hs
    exact ⟨ys, z, ((scan_found _ _).mp hs).1⟩
  · cases h

/-- Every string is checked by any fuel larger than its length. -/
theorem termCheck_complete {m : Mem} {b : Block} {o : Int} (h : Terminated m b o) :
    ∃ n : Nat, ∀ fuel, n < fuel → termCheck m b o fuel = true := by
  obtain ⟨ys, z, hf⟩ := h
  refine ⟨ys.length, fun fuel hlt => ?_⟩
  simp only [termCheck]
  rw [(scan_found _ _).mpr ⟨hf, hlt⟩]

/-- A failing scan for the terminator: no string there. -/
theorem not_terminated {m : Mem} {b : Block} {o : Int} {fuel : Nat}
    (h : scan (readByte m b o) nulStop fuel 0 = none) : ¬ Terminated m b o := by
  rintro ⟨ys, z, hf⟩
  exact scan_none_not_found h hf

/-! ## Pointers -/

/-- The injected offset of a pointer whose first byte is readable. -/
theorem addr_of_perm {f : MemInj} {m m' : Mem} (hwf : Mem.Wf m) (hinj : Mem.Inject f m m')
    {b b' : Block} {d : Int} (o o' : Ptrofs) (hmap : f b = some (b', d))
    (ho : o' = Ptrofs.add o (Ptrofs.repr d))
    (hp : Mem.perm m b (Ptrofs.unsigned o) .Cur .Readable = true) :
    Ptrofs.unsigned o' = Ptrofs.unsigned o + d := by
  rw [ho]
  exact Mem.address_inject hinj o hmap
    (Or.inl (hwf.cur_perm_implies_max (Mem.perm_readable_nonempty hp)))

/-- A pointer `k` characters further than an injected pointer is injected. -/
theorem inject_offset {f : MemInj} {b b' : Block} {o o' : Ptrofs} {d : Int} (k : Nat)
    (hmap : f b = some (b', d)) (ho : o' = Ptrofs.add o (Ptrofs.repr d)) :
    Val.Inject f (.Vptr b (Ptrofs.add o (Ptrofs.repr k)))
      (.Vptr b' (Ptrofs.add o' (Ptrofs.repr k))) :=
  Val.offsetPtr_inject (Ptrofs.repr k) (.ptr b o b' o' d hmap ho)

/-- Reading a computed result value back (for the kernel-checked examples). -/
theorem exec_val {e : Option (Val × Mem)} {v : Val}
    (h : e.map (fun r => Val.eq r.1 v) = some true) : ∃ m', e = some (v, m') := by
  cases e with
  | none => cases h
  | some r =>
      obtain ⟨v', m'⟩ := r
      simp only [Option.map_some, Option.some.injEq] at h
      rw [Val.eq_eq_true h]
      exact ⟨m', rfl⟩

/-- `c` converted to a `char` (or `unsigned char`: the same byte). -/
def charOf (c : I32) : Byte := Wrd.repr 8 (Wrd.unsigned c)

/-! ## A small concrete memory for the non-vacuity examples -/

/-- Block 1, of 5 bytes, holds `'a', 'b', 0, 'b'` at offsets `0 … 3`;
offset `4` is not initialized (`Undef`).  Block 2, of 1 byte, holds `'b'`:
an unterminated array, whose next byte is out of bounds. -/
def memAB : Mem :=
  let m₁ := (Mem.alloc Mem.empty 0 5).1
  let m₂ := match Mem.storebytes m₁ 1 0 [.Byte 97, .Byte 98, .Byte 0, .Byte 98] with
    | some m => m
    | none => m₁
  let m₃ := (Mem.alloc m₂ 0 1).1
  match Mem.storebytes m₃ 2 0 [.Byte 98] with
  | some m => m
  | none => m₃

theorem memAB_wf : Mem.Wf memAB := by
  have hw₁ := Mem.wf_alloc Mem.empty Mem.wf_empty 0 5
  have hsome : (Mem.storebytes (Mem.alloc Mem.empty 0 5).1 1 0
      [.Byte 97, .Byte 98, .Byte 0, .Byte 98]).isSome = true := by
    decide +kernel
  obtain ⟨m₂, hm₂⟩ := Option.isSome_iff_exists.mp hsome
  have hw₂ := Mem.wf_storebytes hw₁ (by decide) hm₂
  have hw₃ := Mem.wf_alloc m₂ hw₂ 0 1
  have hsome₃ : (Mem.storebytes (Mem.alloc
      (match Mem.storebytes (Mem.alloc Mem.empty 0 5).1 1 0
          [.Byte 97, .Byte 98, .Byte 0, .Byte 98] with
        | some m => m
        | none => (Mem.alloc Mem.empty 0 5).1) 0 1).1 2 0 [.Byte 98]).isSome = true := by
    decide +kernel
  simp only [hm₂] at hsome₃
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome₃
  have : memAB = m := by simp only [memAB, hm₂, hm]
  rw [this]
  exact Mem.wf_storebytes hw₃ (by decide) hm

/-- The contents of `memAB`: four bytes, then an `Undef` memval. -/
theorem memAB_contents :
    Mem.loadbytes memAB 1 0 5 = some [.Byte 97, .Byte 98, .Byte 0, .Byte 98, .Undef] := by
  have h : (match Mem.loadbytes memAB 1 0 5 with
      | some [.Byte x, .Byte y, .Byte z, .Byte t, .Undef] =>
          x == 97 && y == 98 && z == 0 && t == 98
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i x y z t hl
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    exact hl
  · cases h

end LibcScan
end SafeCompCert
