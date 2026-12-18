/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.NameIdent

/-!
# Name-based identifiers: properties of the encoding

Not trusted.  Properties of the trusted encoding `NameIdent.ofString`
(`SafeCompCert/NameIdent.lean`, the identifier of a C name under CompCert's
`-canonical-idents`):

* `ofString_injective`: distinct names (characters below 256, as C identifiers
  are ASCII) get distinct identifiers;
* `ofString_pos`: identifier `0` is never produced;
* `ofString_not_tempRange`: no name is encoded in `[2^16, 2^17)` — the range
  holding `SafeCAccept.clientFirstUnused = 100000` and the temporaries numbered
  from it (up to `131071`), so a temporary of the toolchain never equals a name
  (encodings have bit length `6a + 14b ≠ 16`);
* `Canonical names` (decidable): a names table (the exporter's `names`) is
  exactly this encoding; every generated program checks it
  (`<Mod>.names_canonical`, `tools/scm-extract.sh --name-ids`), which checks the
  Lean model against the exporter's identifiers; its `Decidable` instance is the
  Boolean checker `canonicalB` (`canonicalB_iff`), which reads the UTF-8 bytes of
  the names instead of decoding them (kernel time);
  `Canonical.id_eq`: in a canonical table a name determines its identifier and
  conversely.
-/

namespace SafeCompCert.NameIdent

open CompCert

theorem compactCode_lt {c k : Nat} (h : compactCode c = some k) : k < 63 := by
  unfold compactCode at h
  repeat' split at h
  all_goals (simp only [Option.some.injEq, reduceCtorEq] at h <;> omega)

theorem compactCode_inj {c d k : Nat} (hc : compactCode c = some k)
    (hd : compactCode d = some k) : c = d := by
  unfold compactCode at hc hd
  repeat' split at hc
  all_goals (repeat' split at hd)
  all_goals (simp only [Option.some.injEq, reduceCtorEq] at hc hd <;> omega)

/-- The bit length (without the final `1`) of the encoding of a byte list. -/
def bits : List Nat → Nat
  | [] => 0
  | c :: cs => (match compactCode c with | some _ => 6 | none => 14) + bits cs

theorem ofBytes_bounds (l : List Nat) :
    2 ^ bits l ≤ ofBytes l ∧ ofBytes l < 2 ^ (bits l + 1) := by
  induction l with
  | nil => simp [bits, ofBytes]
  | cons c cs ih =>
    simp only [bits, ofBytes, appendByte]
    cases hk : compactCode c with
    | some k =>
      have := compactCode_lt hk
      simp only
      rw [show 6 + bits cs = bits cs + 6 by omega, Nat.pow_add,
          show bits cs + 6 + 1 = (bits cs + 1) + 6 by omega, Nat.pow_add]
      constructor <;> simp only [show (2 : Nat) ^ 6 = 64 by rfl] <;> omega
    | none =>
      simp only
      have hc : c % 256 < 256 := Nat.mod_lt _ (by decide)
      rw [show 14 + bits cs = bits cs + 14 by omega, Nat.pow_add,
          show bits cs + 14 + 1 = (bits cs + 1) + 14 by omega, Nat.pow_add]
      constructor <;> simp only [show (2 : Nat) ^ 14 = 16384 by rfl] <;> omega

theorem ofBytes_pos (l : List Nat) : 0 < ofBytes l :=
  Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (ofBytes_bounds l).1

theorem bits_ne_16 (l : List Nat) : bits l ≠ 16 := by
  -- bits l = 6 a + 14 b
  have : ∃ a b, bits l = 6 * a + 14 * b := by
    induction l with
    | nil => exact ⟨0, 0, rfl⟩
    | cons c cs ih =>
      obtain ⟨a, b, h⟩ := ih
      simp only [bits]
      cases compactCode c with
      | some _ => exact ⟨a + 1, b, by simp only; omega⟩
      | none => exact ⟨a, b + 1, by simp only; omega⟩
  obtain ⟨a, b, h⟩ := this
  omega

/-- No byte list is encoded in `[2^16, 2^17)`. -/
theorem ofBytes_not_tempRange (l : List Nat) :
    ¬ (65536 ≤ ofBytes l ∧ ofBytes l < 131072) := by
  intro ⟨h1, h2⟩
  have ⟨lo, hi⟩ := ofBytes_bounds l
  have hne := bits_ne_16 l
  rcases Nat.lt_or_ge (bits l) 16 with h | h
  · have : 2 ^ (bits l + 1) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [show (2 : Nat) ^ 16 = 65536 by rfl] at this; omega
  · have : 2 ^ 17 ≤ 2 ^ bits l := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [show (2 : Nat) ^ 17 = 131072 by rfl] at this; omega

theorem appendByte_inj {c d p q : Nat} (hc : c < 256) (hd : d < 256)
    (h : appendByte c p = appendByte d q) : c = d ∧ p = q := by
  unfold appendByte at h
  cases hkc : compactCode c with
  | some k =>
    have := compactCode_lt hkc
    cases hkd : compactCode d with
    | some k' =>
      have := compactCode_lt hkd
      rw [hkc, hkd] at h; simp only at h
      have hk : k = k' := by omega
      subst hk
      exact ⟨compactCode_inj hkc hkd, by omega⟩
    | none => rw [hkc, hkd] at h; simp only at h; omega
  | none =>
    cases hkd : compactCode d with
    | some k' =>
      have := compactCode_lt hkd
      rw [hkc, hkd] at h; simp only at h; omega
    | none =>
      rw [hkc, hkd] at h; simp only at h
      rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd] at h
      omega

theorem ofBytes_injective {l l' : List Nat} (hl : ∀ c ∈ l, c < 256)
    (hl' : ∀ c ∈ l', c < 256) (h : ofBytes l = ofBytes l') : l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons d ds =>
      exfalso
      have := (ofBytes_bounds (d :: ds)).1
      have : 2 ^ 6 ≤ 2 ^ bits (d :: ds) := Nat.pow_le_pow_right (by decide) (by
        simp only [bits]; split <;> omega)
      change 1 = ofBytes (d :: ds) at h; simp only [show (2 : Nat) ^ 6 = 64 by rfl] at *; omega
  | cons c cs ih =>
    cases l' with
    | nil =>
      exfalso
      have := (ofBytes_bounds (c :: cs)).1
      have : 2 ^ 6 ≤ 2 ^ bits (c :: cs) := Nat.pow_le_pow_right (by decide) (by
        simp only [bits]; split <;> omega)
      change ofBytes (c :: cs) = 1 at h; simp only [show (2 : Nat) ^ 6 = 64 by rfl] at *; omega
    | cons d ds =>
      simp only [ofBytes] at h
      have ⟨hcd, hpq⟩ := appendByte_inj (hl c (by simp)) (hl' d (by simp)) h
      subst hcd
      rw [ih (fun x hx => hl x (by simp [hx])) (fun x hx => hl' x (by simp [hx])) hpq]

/-- Injective on names whose characters are below 256 (C identifiers are ASCII). -/
theorem ofString_injective {s t : String} (hs : ∀ c ∈ s.toList, c.toNat < 256)
    (ht : ∀ c ∈ t.toList, c.toNat < 256) (h : ofString s = ofString t) : s = t := by
  unfold ofString at h
  have hb : ∀ (u : String), (∀ c ∈ u.toList, c.toNat < 256) →
      ∀ c ∈ u.toList.map Char.toNat, c < 256 := by
    intro u hu c hc
    simp only [List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    exact hu x hx
  have := ofBytes_injective (hb s hs) (hb t ht) h
  have h2 : s.toList = t.toList :=
    (List.map_inj_right (fun a b (hab : a.toNat = b.toNat) => Char.ext (UInt32.toNat_inj.mp hab))).mp this
  exact String.ext h2

theorem ofString_pos (s : String) : 0 < ofString s := ofBytes_pos _

theorem ofString_not_tempRange (s : String) :
    ¬ (65536 ≤ ofString s ∧ ofString s < 131072) := ofBytes_not_tempRange _

/-- A names table is canonical: every identifier is the encoding of its name. -/
def Canonical (names : List (Ident × String)) : Prop :=
  ∀ x ∈ names, x.1 = ofString x.2

/-! ### A fast decision procedure for `Canonical` (track compile-perf/names)

`decide +kernel` on `Canonical MSrc.names` (the generated `<Mod>Names` modules) used to evaluate `ofString`
itself, whose `String.toList` decodes the UTF-8 bytes of each string literal by well-founded recursion
(`ByteArray.utf8Decode?`): 6–19 s of kernel time per program.  The kernel can only see a string literal as
`String.ofList [Char.ofNat 97, …]`, whose bytes `List.utf8Encode` it computes by structural recursion; the
instance below reads those bytes instead (`String.toByteArray`), and is proved to decide exactly `Canonical`:
for an ASCII string the bytes are the characters (`ofString_eq_ofBytes_utf8Bytes`), and a name with a byte
`≥ 128` falls back to `ofString` itself.  Same proposition, still a kernel computation, 3–6 times faster
(`docs/agents/compile-perf/names.md`). -/

/-- The bytes of the UTF-8 encoding of `s`, as numbers. -/
def utf8Bytes (s : String) : List Nat := s.toByteArray.data.toList.map UInt8.toNat

theorem utf8EncodeChar_ascii (c : Char) (h : ∀ b ∈ (String.utf8EncodeChar c).map UInt8.toNat, b < 128) :
    (String.utf8EncodeChar c).map UInt8.toNat = [c.toNat] := by
  simp only [String.utf8EncodeChar] at h ⊢
  split
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, UInt8.toNat_ofNat', Char.toNat]
    omega
  · exfalso
    split at h
    · omega
    · split at h
      · have := h _ (List.mem_cons_self ..); simp only [UInt8.toNat_ofNat'] at this; omega
      · split at h
        · have := h _ (List.mem_cons_self ..); simp only [UInt8.toNat_ofNat'] at this; omega
        · have := h _ (List.mem_cons_self ..); simp only [UInt8.toNat_ofNat'] at this; omega

theorem flatMap_utf8EncodeChar_ascii (l : List Char)
    (h : ∀ b ∈ (l.flatMap String.utf8EncodeChar).map UInt8.toNat, b < 128) :
    l.map Char.toNat = (l.flatMap String.utf8EncodeChar).map UInt8.toNat := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.flatMap_cons, List.map_append, List.mem_append] at h ⊢
    rw [utf8EncodeChar_ascii c (fun b hb => h b (Or.inl hb)), ← ih (fun b hb => h b (Or.inr hb))]
    rfl

theorem utf8Bytes_eq (s : String) :
    utf8Bytes s = (s.toList.flatMap String.utf8EncodeChar).map UInt8.toNat := by
  conv => lhs; rw [← String.ofList_toList (s := s)]
  simp only [utf8Bytes, String.toByteArray_ofList, List.utf8Encode, List.toList_data_toByteArray]

/-- On a string whose bytes are all ASCII, `ofString` is `ofBytes` of the bytes. -/
theorem ofString_eq_ofBytes_utf8Bytes (s : String) (h : ∀ b ∈ utf8Bytes s, b < 128) :
    ofString s = ofBytes (utf8Bytes s) := by
  rw [utf8Bytes_eq] at h ⊢
  unfold ofString
  rw [flatMap_utf8EncodeChar_ascii _ h]

/-- `ofBytes` of the bytes `bs` if all of them are ASCII (below 128), else `0` (which is not an encoding,
`ofBytes_pos`).  Written with `Nat.beq`/`Nat.blt` and `bif` for a short kernel evaluation. -/
def ofAsciiBytes : List UInt8 → Nat
  | [] => 1
  | b :: bs =>
    let p := ofAsciiBytes bs
    bif Nat.beq p 0 then 0 else bif Nat.blt b.toNat 128 then appendByte b.toNat p else 0

theorem ofAsciiBytes_spec (bs : List UInt8) (h : ofAsciiBytes bs ≠ 0) :
    (∀ b ∈ bs.map UInt8.toNat, b < 128) ∧ ofAsciiBytes bs = ofBytes (bs.map UInt8.toNat) := by
  induction bs with
  | nil => simp [ofAsciiBytes, ofBytes]
  | cons b bs ih =>
    simp only [ofAsciiBytes] at h ⊢
    cases hp : Nat.beq (ofAsciiBytes bs) 0
    · cases hb : Nat.blt b.toNat 128
      · simp [hp, hb] at h
      · have hb' : b.toNat < 128 := by simpa [Nat.blt_eq] using hb
        obtain ⟨ih1, ih2⟩ := ih (Nat.ne_of_beq_eq_false hp)
        simp only [Bool.cond_false, Bool.cond_true, List.map_cons, List.mem_cons, ofBytes]
        refine ⟨?_, by rw [ih2]⟩
        intro x hx; rcases hx with rfl | hx
        · exact hb'
        · exact ih1 x hx
    · simp [hp] at h

/-- One entry of a names table: `x.1 = ofString x.2`, computed on the bytes of `x.2` when they are ASCII, with
`ofString` itself otherwise. -/
def entryCanonical (x : Ident × String) : Bool :=
  let n := ofAsciiBytes x.2.toByteArray.data.toList
  bif Nat.beq n 0 then x.1 == ofString x.2 else Nat.beq x.1 n

theorem entryCanonical_iff (x : Ident × String) : entryCanonical x = true ↔ x.1 = ofString x.2 := by
  unfold entryCanonical
  dsimp only
  cases h0 : Nat.beq (ofAsciiBytes x.2.toByteArray.data.toList) 0
  · obtain ⟨h1, h2⟩ := ofAsciiBytes_spec _ (Nat.ne_of_beq_eq_false h0)
    rw [Bool.cond_false, ofString_eq_ofBytes_utf8Bytes _ h1]
    unfold utf8Bytes
    rw [← h2]
    exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩
  · rw [Bool.cond_true, beq_iff_eq]

/-- `Canonical`, as a Boolean function. -/
def canonicalB : List (Ident × String) → Bool
  | [] => true
  | x :: xs => entryCanonical x && canonicalB xs

theorem canonicalB_iff (names : List (Ident × String)) : canonicalB names = true ↔ Canonical names := by
  unfold Canonical
  induction names with
  | nil => simp [canonicalB]
  | cons x xs ih => simp [canonicalB, entryCanonical_iff, ih]

/-- The decision procedure of `decide +kernel` on `Canonical names` (`canonicalB`, proved equivalent). -/
instance (names : List (Ident × String)) : Decidable (Canonical names) :=
  decidable_of_iff _ (canonicalB_iff names)

/-- In a canonical table, a name determines its identifier and an identifier its
name (the table needs no other uniqueness check). -/
theorem Canonical.id_eq {names : List (Ident × String)} (h : Canonical names)
    (hn : ∀ x ∈ names, ∀ c ∈ x.2.toList, c.toNat < 256) {x y : Ident × String} (hx : x ∈ names) (hy : y ∈ names) :
    x.1 = y.1 ↔ x.2 = y.2 := by
  constructor
  · intro e; rw [h x hx, h y hy] at e; exact ofString_injective (hn x hx) (hn y hy) e
  · intro e; rw [h x hx, h y hy, e]

/-- Agreement with the exporter on two names (`Camlcoq.pos_of_string`). -/
example : ofString "a" = 74 := by decide
example : ofString "insert_at" = 26225445502043602 := by decide

/-! ### The lookup checks of the split chunks `<Mod>Names<k>` (track compile-perf/names)

The chunks `<Mod>Names<k>` of the SCM pipeline (`tools/scm-extract.sh --split`, frozen files) state
`names_okₖ : (chunk).all (fun x => MSrc.names.lookup x.1 == some x.2) = true`.  Proved by `decide +kernel` on the
statement itself, the kernel unfolds `List.lookup` (structural recursion, through `List.brecOn`) once per entry of
the table it scans; `all_lookup_of_lookupR` proves the same statement from the same check written with the
recursor `List.rec` (`lookupR`, proved equal to `List.lookup`), which the kernel unfolds in fewer steps. -/

/-- `List.lookup` on a names table, written with the recursor (a short kernel evaluation). -/
noncomputable def lookupR (k : Ident) (l : List (Ident × String)) : Option String :=
  List.rec (motive := fun _ => Option String) none (fun e _ r => bif Nat.beq k e.1 then some e.2 else r) l

theorem lookupR_eq (k : Ident) (l : List (Ident × String)) : lookupR k l = l.lookup k := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    change (bif Nat.beq k e.1 then some e.2 else lookupR k l) = _
    rw [ih]
    by_cases hk : k = e.1
    · subst hk; simp [List.lookup]
    · have : Nat.beq k e.1 = false := by
        cases h : Nat.beq k e.1
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hk
      rw [this, Bool.cond_false]
      have : (k == e.1) = false := by simpa using hk
      simp [List.lookup, this]

/-- The lookup check of a chunk `l` of the names table `names`, from its `lookupR` form. -/
theorem all_lookup_of_lookupR (l names : List (Ident × String))
    (h : (l.all fun x => lookupR x.1 names == Option.some x.2) = true) :
    (l.all fun x => names.lookup x.1 == Option.some x.2) = true := by
  simpa only [lookupR_eq] using h

end SafeCompCert.NameIdent
