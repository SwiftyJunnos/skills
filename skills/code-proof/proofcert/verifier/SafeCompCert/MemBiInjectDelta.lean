/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Common.MemoryWf
import CompCert.Common.MemoryInjectWfProof
import SafeCompCert.ExternalDeterminacy
import CompCert.Common.EventsRelProof

/-!
# Mutually inverse injections up to a displacement

Generic facts used by the bi-injection invariant of `MemBiInject`, for
injections whose displacements are inverse *modulo `2^64`* rather than zero.

* `DispInv δ δ'`: `δ + δ' ≡ 0 (mod 2^64)`.  This is exactly what two
  pointer injections `Val.Inject f (Vptr b o) (Vptr b' o')` and
  `Val.Inject g (Vptr b' o') (Vptr b o)` say about the displacements of
  `f b` and `g b'`.
* `restrictMutual f g`: the restriction of `f` to the blocks on which `f` and
  `g` are mutually inverse.  The main theorem, `inject_restrictMutual`, says
  that if `f` injects `m` into `tm` and `g` injects `tm` back into `m`, then
  the restriction still injects `m` into `tm`: a mapped block is never
  reached from a non-mutual one.  The proof uses the finiteness of the
  defined contents of a block (`zmap_support_bounded`) to show that a
  readable block holding a defined byte has *exactly* inverse displacements.

* `ModInv f g`: every mapping of `f` is inverted by `g` up to `DispInv`, and
  conversely (what the restriction yields, `modInv_restrictMutual`).
* Anchoring (`anchored_zero`, `anchored_zero_of_perm`): between mutually
  injected memories, a block having *some* permission at a representable
  offset is mapped with displacement exactly `0`.
* `normDisp f g`: `f` where a zero displacement is replaced by the
  displacement `g` uses on the way back, so that a zero displacement is
  inverted by a zero displacement; `inject_normDisp` keeps `Mem.Inject`
  (by anchoring, only permission-less blocks are affected).
* `InvPair j k`, the inverse-pair part of the bi-injection invariant: `j` and
  `k` are mutually inverse up to `DispInv`, and a zero displacement is
  inverted by a zero displacement.  `invPair_normDisp` builds one from a
  `ModInv` pair.
* `keyLemma`: after two runs with the same trace of an injection-compatible
  external semantics, determinate given the trace, on `InvPair`-related
  inputs, the
  normalised restrictions of the two `ExtcallInjectWf` witnesses form a new
  `InvPair`, inject the two final memories into each other, relate the
  results both ways and extend the initial injections separatedly.

This is how the bi-injection is re-established after an external call
without any hypothesis on the external beyond `ExtcallInjectWf` and
determinacy given the trace (`MemBiInject.extcallBiInject_of_inject`,
`MemBiInject.biInjectProperties_of_traceDet`).
-/

namespace SafeCompCert
namespace MemBiInject

open CompCert

/-! ## Inverse displacements -/

/-- Displacements inverse modulo `2^64`. -/
def DispInv (δ δ' : Int) : Prop := Ptrofs.repr (δ + δ') = Ptrofs.repr 0

theorem DispInv.symm {δ δ' : Int} (h : DispInv δ δ') : DispInv δ' δ := by
  unfold DispInv at *; rw [Int.add_comm]; exact h

theorem dispInv_zero_zero : DispInv 0 0 := rfl

theorem dispInv_neg (δ : Int) : DispInv δ (-δ) := by
  unfold DispInv; rw [Int.add_right_neg]

theorem ptrofs_add_repr_add (o : Ptrofs) (δ δ' : Int) :
    Ptrofs.add (Ptrofs.add o (Ptrofs.repr δ)) (Ptrofs.repr δ') =
      Ptrofs.add o (Ptrofs.repr (δ + δ')) := by
  simp only [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr]
  rw [BitVec.ofInt_add, BitVec.add_assoc]

theorem ptrofs_add_repr_zero (o : Ptrofs) : Ptrofs.add o (Ptrofs.repr 0) = o := by
  simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr]

/-- A round trip through two displacements is the identity iff they are
inverse modulo `2^64`. -/
theorem dispInv_iff_roundtrip (o : Ptrofs) (δ δ' : Int) :
    DispInv δ δ' ↔ Ptrofs.add (Ptrofs.add o (Ptrofs.repr δ)) (Ptrofs.repr δ') = o := by
  rw [ptrofs_add_repr_add]
  unfold DispInv
  simp only [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr]
  constructor
  · intro h; rw [h]; simp
  · intro h
    have h' : BitVec.ofInt 64 (δ + δ') = 0 := by bv_omega
    rw [h']; simp

/-- Shifting by inverse displacements is the identity. -/
theorem DispInv.roundtrip {δ δ' : Int} (h : DispInv δ δ') (o : Ptrofs) :
    Ptrofs.add (Ptrofs.add o (Ptrofs.repr δ)) (Ptrofs.repr δ') = o :=
  (dispInv_iff_roundtrip o δ δ').1 h

/-! ## Mutual part of two injections -/

/-- `f` and `g` are mutually inverse at the source block `b`. -/
def Mutual (f g : MemInj) (b : Block) : Prop :=
  ∃ b' δ δ', f b = some (b', δ) ∧ g b' = some (b, δ') ∧ DispInv δ δ'

open Classical in
/-- The restriction of `f` to the blocks where it is inverted by `g`. -/
noncomputable def restrictMutual (f g : MemInj) : MemInj := fun b =>
  if Mutual f g b then f b else none

theorem restrictMutual_some {f g : MemInj} {b b' : Block} {δ : Int}
    (h : restrictMutual f g b = some (b', δ)) : f b = some (b', δ) ∧ Mutual f g b := by
  unfold restrictMutual at h
  split at h
  · exact ⟨h, by assumption⟩
  · contradiction

theorem restrictMutual_of {f g : MemInj} {b : Block} (h : Mutual f g b) :
    restrictMutual f g b = f b := by
  unfold restrictMutual; rw [if_pos h]

theorem restrictMutual_none {f g : MemInj} {b : Block} (h : f b = none) :
    restrictMutual f g b = none := by
  unfold restrictMutual; split <;> simp [h]

/-- Values related in both directions are related by the mutual part. -/
theorem val_inject_restrictMutual {f g : MemInj} {v tv : Val}
    (h₁ : Val.Inject f v tv) (h₂ : Val.Inject g tv v) :
    Val.Inject (restrictMutual f g) v tv := by
  cases h₁ with
  | int i => exact .int i
  | long i => exact .long i
  | float x => exact .float x
  | single x => exact .single x
  | undef _ => exact .undef _
  | ptr b o b' o' δ hm hofs =>
      cases h₂ with
      | ptr _ _ _ _ δ' hm' hofs' =>
          have hmut : Mutual f g b := by
            refine ⟨b', δ, δ', hm, hm', ?_⟩
            rw [dispInv_iff_roundtrip o]
            rw [hofs] at hofs'; exact hofs'.symm
          exact .ptr b o b' o' δ (by rw [restrictMutual_of hmut]; exact hm) hofs

/-! ## Finite support of block contents -/

/-- Depth of a `PTree`. -/
def ptreeDepth {A : Type} : PTree A → Nat
  | .Leaf => 0
  | .Node l _ r => max (ptreeDepth l) (ptreeDepth r) + 1

theorem ptree_get_lt {A : Type} (t : PTree A) :
    ∀ p : Nat, t.get p ≠ none → p < 2 ^ ptreeDepth t := by
  induction t with
  | Leaf => intro p h; simp [PTree.get] at h
  | Node l o r ihl ihr =>
      intro p h
      rw [PTree.get] at h
      simp only [ptreeDepth, Nat.pow_succ]
      have hl : 2 ^ ptreeDepth l ≤ 2 ^ max (ptreeDepth l) (ptreeDepth r) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have hr : 2 ^ ptreeDepth r ≤ 2 ^ max (ptreeDepth l) (ptreeDepth r) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      have hpos : 1 ≤ 2 ^ max (ptreeDepth l) (ptreeDepth r) := Nat.one_le_two_pow
      split at h
      · rename_i hp1
        have : p ≤ 1 := hp1
        omega
      · split at h
        · have := ihl _ h; omega
        · have := ihr _ h; omega

theorem natAbs_le_zIndex (z : Int) : z.natAbs ≤ zIndex z := by
  unfold zIndex
  split
  · rename_i h; simp at h; subst h; simp
  · split <;> omega

/-- The defined bytes of a block lie in a bounded range. -/
theorem zmap_support_bounded (z : ZMap Memval) (hd : z.default = .Undef) :
    ∃ N : Nat, ∀ x : Int, ZMap.get x z ≠ .Undef → x.natAbs < N := by
  refine ⟨2 ^ ptreeDepth z.tree, fun x hx => ?_⟩
  have hne : z.tree.get (zIndex x) ≠ none := by
    intro hn
    apply hx
    simp only [ZMap.get, PMap.get, hn, Option.getD_none, hd]
  exact Nat.lt_of_le_of_lt (natAbs_le_zIndex x) (ptree_get_lt _ _ hne)

/-- A bounded nonempty set of integers stable under a shift by `c` forces
`c = 0`. -/
theorem shift_eq_zero {D : Int → Prop} {N : Nat} {c : Int}
    (hb : ∀ x, D x → x.natAbs < N) (hc : ∀ x, D x → D (x + c)) {x : Int} (hx : D x) :
    c = 0 := by
  have hiter : ∀ n : Nat, D (x + n * c) := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
        have := hc _ ih
        rw [Int.add_assoc] at this
        show D (x + ((n : Int) + 1) * c)
        rw [Int.add_mul, Int.one_mul]
        exact this
  refine Classical.byContradiction fun hne => ?_
  have hx' := hb x hx
  let n : Nat := N + x.natAbs
  have h := hb _ (hiter n)
  rcases Int.lt_or_gt_of_ne hne with hneg | hpos
  · have : (n : Int) * c ≤ -(n : Int) := by
      have := Int.mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (Int.natCast_nonneg n)
      simpa using this
    omega
  · have : (n : Int) ≤ (n : Int) * c := by
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (Int.natCast_nonneg n)
      simpa using this
    omega

/-! ## The mutual part is an injection -/

private theorem memval_ne_undef {f : MemInj} {mv mv' : Memval} (h : Memval.Inject f mv mv')
    (hne : mv ≠ .Undef) : mv' ≠ .Undef := by
  cases h with
  | byte => simp
  | fragment => simp
  | undef => exact absurd rfl hne

/-- In a readable block of `m` holding a defined byte, displacements of
mutually inverse injections are exactly opposite. -/
theorem mutual_exact {f g : MemInj} {m tm : Mem} (hf : Mem.Inject f m tm)
    (hg : Mem.Inject g tm m) (hwf : Mem.Wf m) {b b' : Block} {δ δ' : Int}
    (hfb : f b = some (b', δ)) (hgb : g b' = some (b, δ')) {ofs : Int}
    (hp : Mem.perm m b ofs .Cur .Readable = true)
    (hdef : ZMap.get ofs (PMap.get b m.memContents) ≠ .Undef) :
    δ + δ' = 0 := by
  obtain ⟨N, hN⟩ := zmap_support_bounded (PMap.get b m.memContents) (hwf.contentsDefault b)
  let D : Int → Prop := fun x =>
    Mem.perm m b x .Cur .Readable = true ∧ ZMap.get x (PMap.get b m.memContents) ≠ .Undef
  refine shift_eq_zero (D := D) (N := N) (fun x hx => hN x hx.2) ?_ ⟨hp, hdef⟩
  intro x ⟨hpx, hdx⟩
  have htp := hf.core.perm _ _ _ _ _ _ hfb hpx
  have htd := memval_ne_undef (hf.core.memval _ _ _ _ hfb hpx) hdx
  have hsp := hg.core.perm _ _ _ _ _ _ hgb htp
  have hsd := memval_ne_undef (hg.core.memval _ _ _ _ hgb htp) htd
  rw [Int.add_assoc] at hsp hsd
  exact ⟨hsp, hsd⟩

/-- **The mutual part of an injection is an injection.**  If `f` injects `m`
into `tm` and `g` injects `tm` into `m`, then `f` restricted to the blocks
where `g` inverts it still injects `m` into `tm`. -/
theorem inject_restrictMutual {f g : MemInj} {m tm : Mem} (hf : Mem.Inject f m tm)
    (hg : Mem.Inject g tm m) (hwf : Mem.Wf m) : Mem.Inject (restrictMutual f g) m tm where
  core := {
    perm := fun b₁ b₂ δ ofs k p hm hp => hf.core.perm b₁ b₂ δ ofs k p (restrictMutual_some hm).1 hp
    align := fun b₁ b₂ δ chunk ofs p hm hr =>
      hf.core.align b₁ b₂ δ chunk ofs p (restrictMutual_some hm).1 hr
    memval := by
      intro b₁ ofs b₂ δ hm hp
      obtain ⟨hfb, b₂', δa, δb, hfb', hgb, _⟩ := restrictMutual_some hm
      rw [hfb] at hfb'
      cases hfb'
      have hmv := hf.core.memval _ _ _ _ hfb hp
      generalize hs : ZMap.get ofs (PMap.get b₁ m.memContents) = s at hmv
      generalize ht : ZMap.get (ofs + δ) (PMap.get b₂ tm.memContents) = t at hmv
      cases hmv with
      | byte => exact .byte _
      | undef => exact .undef _
      | fragment q n hv =>
          have hexact := mutual_exact hf hg hwf hfb hgb hp (by rw [hs]; simp)
          have htp := hf.core.perm _ _ _ _ _ _ hfb hp
          have hback := hg.core.memval _ _ _ _ hgb htp
          rw [ht, Int.add_assoc, hexact, Int.add_zero, hs] at hback
          cases hback with
          | fragment _ _ hv' => exact .fragment q n (val_inject_restrictMutual hv hv') }
  freeblocks := fun b hb => restrictMutual_none (hf.freeblocks b hb)
  mappedblocks := fun b b' δ hm => hf.mappedblocks b b' δ (restrictMutual_some hm).1
  noOverlap := by
    intro b₁ b₁' δ₁ b₂ b₂' δ₂ o₁ o₂ hne hm₁ hm₂ hp₁ hp₂
    exact hf.noOverlap b₁ b₁' δ₁ b₂ b₂' δ₂ o₁ o₂ hne (restrictMutual_some hm₁).1
      (restrictMutual_some hm₂).1 hp₁ hp₂
  representable := fun b b' δ ofs hm hp =>
    hf.representable b b' δ ofs (restrictMutual_some hm).1 hp
  permInv := fun b₁ ofs b₂ δ k p hm hp =>
    hf.permInv b₁ ofs b₂ δ k p (restrictMutual_some hm).1 hp


/-! ## Inverse modulo `2^64` -/

/-- `j` and `k` are mutually inverse block renamings whose displacements are
inverse modulo `2^64`. -/
structure ModInv (j k : MemInj) : Prop where
  fwd : ∀ b b' δ, j b = some (b', δ) → ∃ δ', k b' = some (b, δ') ∧ DispInv δ δ'
  bwd : ∀ b' b δ, k b' = some (b, δ) → ∃ δ', j b = some (b', δ') ∧ DispInv δ δ'

theorem ModInv.symm {j k : MemInj} (h : ModInv j k) : ModInv k j := ⟨h.bwd, h.fwd⟩

theorem modInv_restrictMutual (f g : MemInj) :
    ModInv (restrictMutual f g) (restrictMutual g f) := by
  constructor
  · intro b b' δ h
    obtain ⟨hf, b₂, δ₁, δ₂, hf', hg, hd⟩ := restrictMutual_some h
    rw [hf] at hf'; cases hf'
    refine ⟨δ₂, ?_, hd⟩
    rw [restrictMutual_of ⟨b, δ₂, δ, hg, hf, hd.symm⟩]; exact hg
  · intro b' b δ h
    obtain ⟨hg, b₂, δ₁, δ₂, hg', hf, hd⟩ := restrictMutual_some h
    rw [hg] at hg'; cases hg'
    refine ⟨δ₂, ?_, hd⟩
    rw [restrictMutual_of ⟨b', δ₂, δ, hf, hg, hd.symm⟩]; exact hf

theorem separated_restrictMutual {j f g : MemInj} {m tm : Mem}
    (h : Mem.InjectSeparated j f m tm) : Mem.InjectSeparated j (restrictMutual f g) m tm :=
  fun b b' δ hn hm => h b b' δ hn (restrictMutual_some hm).1

/-! ## Anchored blocks

A mutual pair of displacements is *exactly* zero as soon as the source block
has a permission at a representable offset. -/

theorem ptrofs_unsigned_repr {x : Int} (h0 : 0 ≤ x) (h1 : x ≤ Ptrofs.maxUnsigned) :
    Ptrofs.unsigned (Ptrofs.repr x) = x := by
  simp only [Ptrofs.unsigned, Ptrofs.repr, Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt]
  simp only [Ptrofs.maxUnsigned, Wrd.maxUnsigned, Wrd.modulus, twoPowerNat] at h1
  have : x % (2 ^ 64 : Nat) = x := Int.emod_eq_of_lt h0 (by omega)
  omega

theorem ptrofs_unsigned_nonneg (o : Ptrofs) : 0 ≤ Ptrofs.unsigned o := Int.natCast_nonneg _

theorem dispInv_eq_zero {δ δ' : Int} (h : DispInv δ δ') (h0 : 0 ≤ δ + δ')
    (h1 : δ + δ' ≤ Ptrofs.maxUnsigned) : δ + δ' = 0 := by
  have := congrArg Ptrofs.unsigned h
  rw [ptrofs_unsigned_repr h0 h1] at this
  rw [this]; rfl

theorem DispInv.repr_zero_left {δ' : Int} (h : DispInv 0 δ') : Ptrofs.repr δ' = Ptrofs.repr 0 := by
  unfold DispInv at h; rwa [Int.zero_add] at h

theorem perm_max_nonempty {m : Mem} (hwf : Mem.Wf m) {b : Block} {ofs : Int} {k : PermKind}
    {p : Permission} (hp : Mem.perm m b ofs k p = true) :
    Mem.perm m b ofs .Max .Nonempty = true := by
  have hne : Mem.perm m b ofs k .Nonempty = true := by
    unfold Mem.perm permOrder' Permission.order Permission.rank at hp ⊢
    cases hacc : PMap.get b m.memAccess ofs k with
    | none => simp [hacc] at hp
    | some q => cases q <;> cases p <;> simp_all
  cases k with
  | Max => exact hne
  | Cur => exact hwf.cur_perm_implies_max hne

/-- **Anchoring.**  A mutual pair of blocks whose source block has a
permission at (or just below) a representable offset has zero displacements. -/
theorem anchored_zero {f g : MemInj} {m tm : Mem} (hf : Mem.Inject f m tm)
    (hg : Mem.Inject g tm m) {b b' : Block} {δ δ' : Int} (hfb : f b = some (b', δ))
    (hgb : g b' = some (b, δ')) (hd : DispInv δ δ') (o : Ptrofs)
    (hp : Mem.perm m b (Ptrofs.unsigned o) .Max .Nonempty = true ∨
      Mem.perm m b (Ptrofs.unsigned o - 1) .Max .Nonempty = true) :
    δ = 0 ∧ δ' = 0 := by
  obtain ⟨hδ, hu0, hu1⟩ := hf.representable b b' δ o hfb hp
  have hu := ptrofs_unsigned_repr hu0 hu1
  have htp : Mem.perm tm b' (Ptrofs.unsigned (Ptrofs.repr (Ptrofs.unsigned o + δ))) .Max
        .Nonempty = true ∨
      Mem.perm tm b' (Ptrofs.unsigned (Ptrofs.repr (Ptrofs.unsigned o + δ)) - 1) .Max
        .Nonempty = true := by
    rw [hu]
    rcases hp with hp | hp
    · exact .inl (hf.core.perm _ _ _ _ _ _ hfb hp)
    · refine .inr ?_
      have := hf.core.perm _ _ _ _ _ _ hfb hp
      rwa [show Ptrofs.unsigned o - 1 + δ = Ptrofs.unsigned o + δ - 1 by omega] at this
  obtain ⟨hδ', _, hu1'⟩ := hg.representable b' b δ' _ hgb htp
  rw [hu] at hu1'
  have := ptrofs_unsigned_nonneg o
  have hs := dispInv_eq_zero hd (by omega) (by omega)
  omega

theorem anchored_zero_of_perm {f g : MemInj} {m tm : Mem} (hf : Mem.Inject f m tm)
    (hg : Mem.Inject g tm m) (hwf : Mem.Wf m) {b b' : Block} {δ δ' : Int}
    (hfb : f b = some (b', δ)) (hgb : g b' = some (b, δ')) (hd : DispInv δ δ')
    {x : Int} {k : PermKind} {p : Permission} (hp : Mem.perm m b x k p = true)
    (h0 : 0 ≤ x) (h1 : x ≤ Ptrofs.maxUnsigned) : δ = 0 ∧ δ' = 0 :=
  anchored_zero hf hg hfb hgb hd (Ptrofs.repr x)
    (.inl (by rw [ptrofs_unsigned_repr h0 h1]; exact perm_max_nonempty hwf hp))

/-! ## Normalised displacements

`ModInv` allows a displacement `0` to be inverted by a non-zero multiple of
`2^64`.  `normDisp f g` replaces such a zero displacement of `f` by the
displacement of `g` on the way back; the result is still an injection
(`inject_normDisp`) and the zero displacements of the normalised pair are
mutual (`invPair_normDisp`). -/

/-- Displacement of `g` at `b'` (zero if unmapped). -/
def dispAt (g : MemInj) (b' : Block) : Int :=
  match g b' with
  | some (_, d) => d
  | none => 0

/-- Normalised displacements: a zero displacement of `f` is replaced by the
displacement of `g` on the way back. -/
def normDisp (f g : MemInj) : MemInj := fun b =>
  match f b with
  | none => none
  | some (b', δ) => some (b', if δ = 0 then dispAt g b' else δ)

theorem normDisp_of {f g : MemInj} {b b' : Block} {δ : Int} (h : f b = some (b', δ)) :
    normDisp f g b = some (b', if δ = 0 then dispAt g b' else δ) := by
  simp only [normDisp, h]

theorem normDisp_none {f g : MemInj} {b : Block} (h : f b = none) : normDisp f g b = none := by
  simp only [normDisp, h]

theorem normDisp_some {f g : MemInj} {b b' : Block} {D : Int}
    (h : normDisp f g b = some (b', D)) :
    ∃ δ, f b = some (b', δ) ∧ D = if δ = 0 then dispAt g b' else δ := by
  unfold normDisp at h
  split at h
  · contradiction
  · rename_i b₂ δ hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨δ, hf, rfl⟩

theorem dispAt_of {g : MemInj} {b b' : Block} {δ : Int} (h : g b' = some (b, δ)) :
    dispAt g b' = δ := by
  simp only [dispAt, h]

/-- Shape of a normalised mapping. -/
theorem normDisp_cases {f g : MemInj} (hinv : ModInv f g) {b b' : Block} {D : Int}
    (h : normDisp f g b = some (b', D)) :
    ∃ δ δ', f b = some (b', δ) ∧ g b' = some (b, δ') ∧ DispInv δ δ' ∧
      (D = δ ∨ (δ = 0 ∧ D = δ')) := by
  obtain ⟨δ, hf, hD⟩ := normDisp_some h
  obtain ⟨δ', hg, hd⟩ := hinv.fwd _ _ _ hf
  refine ⟨δ, δ', hf, hg, hd, ?_⟩
  by_cases h0 : δ = 0
  · rw [if_pos h0, dispAt_of hg] at hD; exact .inr ⟨h0, hD⟩
  · rw [if_neg h0] at hD; exact .inl hD

theorem val_inject_normDisp {f g : MemInj} (hinv : ModInv f g) {v tv : Val}
    (h : Val.Inject f v tv) : Val.Inject (normDisp f g) v tv := by
  cases h with
  | int i => exact .int i
  | long i => exact .long i
  | float x => exact .float x
  | single x => exact .single x
  | undef _ => exact .undef _
  | ptr b o b' o' δ hm hofs =>
      obtain ⟨δ', hg, hd⟩ := hinv.fwd _ _ _ hm
      refine .ptr b o b' o' _ (normDisp_of hm) ?_
      rw [hofs]
      by_cases h0 : δ = 0
      · subst h0
        rw [if_pos rfl, dispAt_of hg, hd.repr_zero_left]
      · rw [if_neg h0]

theorem memval_inject_normDisp {f g : MemInj} (hinv : ModInv f g) {mv mv' : Memval}
    (h : Memval.Inject f mv mv') : Memval.Inject (normDisp f g) mv mv' := by
  cases h with
  | byte b => exact .byte b
  | fragment q n hv => exact .fragment q n (val_inject_normDisp hinv hv)
  | undef _ => exact .undef _

/-- Normalising the displacements preserves the injection. -/
theorem inject_normDisp {f g : MemInj} {m tm : Mem} (hf : Mem.Inject f m tm)
    (hg : Mem.Inject g tm m) (hinv : ModInv f g) (hwf : Mem.Wf m) :
    Mem.Inject (normDisp f g) m tm where
  core := {
    perm := by
      intro b₁ b₂ D ofs k p hm hp
      obtain ⟨δ, δ', hfb, hgb, _, hD | ⟨rfl, rfl⟩⟩ := normDisp_cases hinv hm
      · subst hD; exact hf.core.perm _ _ _ _ _ _ hfb hp
      · have h1 := hf.core.perm _ _ _ _ _ _ hfb hp
        rw [Int.add_zero] at h1
        have h2 := hg.core.perm _ _ _ _ _ _ hgb h1
        have h3 := hf.core.perm _ _ _ _ _ _ hfb h2
        rwa [Int.add_zero] at h3
    align := by
      intro b₁ b₂ D chunk ofs p hm hr
      obtain ⟨δ, δ', hfb, hgb, _, hD | ⟨rfl, rfl⟩⟩ := normDisp_cases hinv hm
      · subst hD; exact hf.core.align _ _ _ _ _ _ hfb hr
      · have h1 := Mem.rangePerm_inject hf hfb _ _ _ _ hr
        rw [Int.add_zero, Int.add_zero] at h1
        exact hg.core.align _ _ _ _ _ _ hgb h1
    memval := by
      intro b₁ ofs b₂ D hm hp
      obtain ⟨δ, δ', hfb, hgb, _, hD | ⟨rfl, rfl⟩⟩ := normDisp_cases hinv hm
      · subst hD
        have hmv := hf.core.memval _ _ _ _ hfb hp
        exact memval_inject_normDisp hinv hmv
      · by_cases hz : D = 0
        · subst hz
          have hmv := hf.core.memval _ _ _ _ hfb hp
          exact memval_inject_normDisp hinv hmv
        · have hu : ZMap.get ofs (PMap.get b₁ m.memContents) = .Undef := by
            refine Classical.byContradiction fun hne => hz ?_
            have := mutual_exact hf hg hwf hfb hgb hp hne
            omega
          rw [hu]; exact .undef _ }
  freeblocks := fun b hb => normDisp_none (hf.freeblocks b hb)
  mappedblocks := fun b b' D hm => by
    obtain ⟨δ, hfb, _⟩ := normDisp_some hm
    exact hf.mappedblocks b b' δ hfb
  noOverlap := by
    intro b₁ b₁' D₁ b₂ b₂' D₂ o₁ o₂ hne hm₁ hm₂ _ _
    obtain ⟨δ₁, δ₁', hf₁, hg₁, _⟩ := normDisp_cases hinv hm₁
    obtain ⟨δ₂, δ₂', hf₂, hg₂, _⟩ := normDisp_cases hinv hm₂
    refine .inl ?_
    rintro rfl
    rw [hg₁] at hg₂
    cases hg₂
    exact hne rfl
  representable := by
    intro b b' D ofs hm hp
    obtain ⟨δ, δ', hfb, hgb, hd, hD | ⟨rfl, rfl⟩⟩ := normDisp_cases hinv hm
    · subst hD; exact hf.representable _ _ _ _ hfb hp
    · have := (anchored_zero hf hg hfb hgb hd ofs hp).2
      subst this
      exact hf.representable _ _ _ _ hfb hp
  permInv := by
    intro b₁ ofs b₂ D k p hm hp
    obtain ⟨δ, δ', hfb, hgb, _, hD | ⟨rfl, rfl⟩⟩ := normDisp_cases hinv hm
    · subst hD; exact hf.permInv _ _ _ _ _ _ hfb hp
    · cases hmax : Mem.perm m b₁ ofs .Max .Nonempty with
      | false => exact .inr rfl
      | true =>
          refine .inl ?_
          have ht := hf.core.perm _ _ _ _ _ _ hfb hmax
          rw [Int.add_zero] at ht
          have hs := hg.core.perm _ _ _ _ _ _ hgb ht
          have h1 : Mem.perm m b₁ (ofs + D) k p = true := by
            rcases hf.permInv _ (ofs + D) _ _ _ _ hfb (by rw [Int.add_zero]; exact hp) with h | h
            · exact h
            · rw [hs] at h; cases h
          have h2 : Mem.perm tm b₂ ofs k p = true := by
            rcases hg.permInv _ _ _ _ _ _ hgb h1 with h | h
            · exact h
            · rw [ht] at h; cases h
          rcases hf.permInv _ ofs _ _ _ _ hfb (by rw [Int.add_zero]; exact h2) with h | h
          · exact h
          · rw [hmax] at h; cases h

theorem dispInv_self_of_zero {δ' : Int} (h : DispInv 0 δ') : DispInv δ' δ' := by
  have h' := h.repr_zero_left
  unfold DispInv
  simp only [Ptrofs.repr, Wrd.repr] at h' ⊢
  rw [BitVec.ofInt_add, h']; rfl

/-! ## Bi-injection renamings -/

/-- `j` and `k` are mutually inverse partial block renamings: the
displacements are inverse modulo `2^64` (`DispInv`), and a zero displacement
is inverted by a zero displacement. -/
structure InvPair (j k : MemInj) : Prop where
  fwd : ∀ b b' δ, j b = some (b', δ) →
    ∃ δ', k b' = some (b, δ') ∧ DispInv δ δ' ∧ (δ = 0 → δ' = 0)
  bwd : ∀ b' b δ, k b' = some (b, δ) →
    ∃ δ', j b = some (b', δ') ∧ DispInv δ δ' ∧ (δ = 0 → δ' = 0)

theorem InvPair.symm {j k : MemInj} (h : InvPair j k) : InvPair k j := ⟨h.bwd, h.fwd⟩

theorem InvPair.modInv {j k : MemInj} (h : InvPair j k) : ModInv j k :=
  ⟨fun b b' δ hj => let ⟨δ', h₁, h₂, _⟩ := h.fwd b b' δ hj; ⟨δ', h₁, h₂⟩,
   fun b' b δ hk => let ⟨δ', h₁, h₂, _⟩ := h.bwd b' b δ hk; ⟨δ', h₁, h₂⟩⟩

theorem InvPair.inv {j k : MemInj} (h : InvPair j k) {b b' : Block} {δ : Int}
    (hj : j b = some (b', δ)) : ∃ δ', k b' = some (b, δ') ∧ DispInv δ δ' :=
  h.modInv.fwd b b' δ hj

/-- A zero displacement is inverted by a zero displacement. -/
theorem InvPair.inv0 {j k : MemInj} (h : InvPair j k) {b b' : Block}
    (hj : j b = some (b', 0)) : k b' = some (b, 0) := by
  obtain ⟨δ', hk, _, hz⟩ := h.fwd b b' 0 hj
  rw [hz rfl] at hk; exact hk

/-- If the way back has displacement zero, so has the way forth. -/
theorem InvPair.zero_of_back {j k : MemInj} (h : InvPair j k) {b b' : Block} {δ : Int}
    (hj : j b = some (b', δ)) (hk : k b' = some (b, 0)) : δ = 0 := by
  obtain ⟨δ', hj', _, hz⟩ := h.bwd b' b 0 hk
  rw [hj] at hj'; cases hj'; exact hz rfl

/-- Injectivity of `j` follows from the existence of an inverse. -/
theorem InvPair.injective {j k : MemInj} (h : InvPair j k) {b₁ b₂ b' : Block}
    {d₁ d₂ : Int} (h₁ : j b₁ = some (b', d₁)) (h₂ : j b₂ = some (b', d₂)) :
    b₁ = b₂ := by
  obtain ⟨_, e₁, _⟩ := h.inv h₁
  obtain ⟨_, e₂, _⟩ := h.inv h₂
  rw [e₁] at e₂
  exact congrArg Prod.fst (Option.some.inj e₂)

/-- A block outside the domain of `j` is outside the image of `k`. -/
theorem InvPair.not_image {j k : MemInj} (h : InvPair j k) {b : Block}
    (hb : j b = none) : ∀ b' delta, k b' ≠ some (b, delta) := by
  intro b' delta hk
  obtain ⟨_, hj, _⟩ := h.bwd b' b delta hk
  rw [hb] at hj
  contradiction

/-- An anchored mapping (permission at a representable offset) has
displacement zero. -/
theorem InvPair.anchored {j k : MemInj} {m tm : Mem} (h : InvPair j k)
    (hf : Mem.Inject j m tm) (hg : Mem.Inject k tm m) {b b' : Block} {δ : Int}
    (hj : j b = some (b', δ)) (o : Ptrofs)
    (hp : Mem.perm m b (Ptrofs.unsigned o) .Max .Nonempty = true ∨
      Mem.perm m b (Ptrofs.unsigned o - 1) .Max .Nonempty = true) : δ = 0 := by
  obtain ⟨δ', hk, hd⟩ := h.inv hj
  exact (anchored_zero hf hg hj hk hd o hp).1

theorem InvPair.anchored_of_perm {j k : MemInj} {m tm : Mem} (h : InvPair j k)
    (hf : Mem.Inject j m tm) (hg : Mem.Inject k tm m) (hwf : Mem.Wf m) {b b' : Block}
    {δ : Int} (hj : j b = some (b', δ)) {x : Int} {kd : PermKind} {p : Permission}
    (hp : Mem.perm m b x kd p = true) (h0 : 0 ≤ x) (h1 : x ≤ Ptrofs.maxUnsigned) : δ = 0 := by
  obtain ⟨δ', hk, hd⟩ := h.inv hj
  exact (anchored_zero_of_perm hf hg hwf hj hk hd hp h0 h1).1

/-- The normalised pair satisfies `InvPair`. -/
theorem invPair_normDisp {f g : MemInj} (h : ModInv f g) :
    InvPair (normDisp f g) (normDisp g f) := by
  have key : ∀ {f g : MemInj}, ModInv f g → ∀ b b' D, normDisp f g b = some (b', D) →
      ∃ D', normDisp g f b' = some (b, D') ∧ DispInv D D' ∧ (D = 0 → D' = 0) := by
    intro f g h b b' D hD
    obtain ⟨δ, hfb, hDe⟩ := normDisp_some hD
    obtain ⟨δ', hgb, hd⟩ := h.fwd _ _ _ hfb
    rw [dispAt_of hgb] at hDe
    refine ⟨if δ' = 0 then δ else δ', ?_, ?_⟩
    · rw [normDisp_of hgb, dispAt_of hfb]
    · subst hDe
      by_cases h0 : δ = 0 <;> by_cases h0' : δ' = 0
      · subst h0; subst h0'; exact ⟨dispInv_zero_zero, fun _ => rfl⟩
      · subst h0; simp only [if_neg h0']
        exact ⟨dispInv_self_of_zero hd, fun h => absurd h h0'⟩
      · subst h0'; simp only [if_neg h0]
        exact ⟨dispInv_self_of_zero hd.symm, fun h => absurd h h0⟩
      · simp only [if_neg h0, if_neg h0']
        exact ⟨hd, fun h => absurd h h0⟩
  exact ⟨key h, key h.symm⟩

/-- Under `InvPair j k`, an extension of `j` and `k` is still contained in the
normalised mutual part. -/
theorem incr_normDisp_restrictMutual {j k f g : MemInj} (hinv : InvPair j k)
    (hjf : MemInj.Incr j f) (hkg : MemInj.Incr k g) :
    MemInj.Incr j (normDisp (restrictMutual f g) (restrictMutual g f)) := by
  intro b b' δ h
  obtain ⟨δ', hk, hd, hz⟩ := hinv.fwd b b' δ h
  have hf := hjf _ _ _ h
  have hg := hkg _ _ _ hk
  have hm : restrictMutual f g b = some (b', δ) := by
    rw [restrictMutual_of ⟨b', δ, δ', hf, hg, hd⟩]; exact hf
  have hm' : restrictMutual g f b' = some (b, δ') := by
    rw [restrictMutual_of ⟨b, δ', δ, hg, hf, hd.symm⟩]; exact hg
  rw [normDisp_of hm, dispAt_of hm']
  by_cases h0 : δ = 0
  · rw [if_pos h0, hz h0, h0]
  · rw [if_neg h0]

theorem separated_normDisp {j f g : MemInj} {m tm : Mem}
    (h : Mem.InjectSeparated j f m tm) : Mem.InjectSeparated j (normDisp f g) m tm :=
  fun b b' _ hn hm => let ⟨_, hf, _⟩ := normDisp_some hm; h b b' _ hn hf

/-! ## The key lemma

Two runs of an external that is determinate given the trace
(`SemTraceDeterminate`), related by `ExtcallInjectWf` in both directions,
re-establish `InvPair` for the normalised mutual part of the two resulting
injections.  Determinacy is only used between runs with the same trace: the
run that `ExtcallInjectWf` produces in the target has the trace of the source
run, which is also the trace of the given target run. -/

theorem keyLemma {sem : ExtcallSem} (hinj : ExtcallInjectWf sem)
    (hd : ExternalDeterminacy.SemTraceDeterminate sem) :
  ∀ (ge tge : Senv) (vargs : List Val) (m : Mem) (t : Trace) (vres : Val) (m' : Mem)
    (j k : MemInj) (tvargs : List Val) (tm : Mem) (tvres : Val) (tm' : Mem),
    Senv.SymbolsInject j ge tge → Senv.SymbolsInject k tge ge →
    InvPair j k → Mem.Inject j m tm → Mem.Inject k tm m → Mem.Wf m → Mem.Wf tm →
    Val.InjectList j vargs tvargs → Val.InjectList k tvargs vargs →
    sem ge vargs m t vres m' → sem tge tvargs tm t tvres tm' →
    ∃ j' k', (InvPair j' k' ∧ Mem.Inject j' m' tm' ∧ Mem.Inject k' tm' m' ∧
        Mem.Wf m' ∧ Mem.Wf tm') ∧
      (Val.Inject j' vres tvres ∧ Val.Inject k' tvres vres) ∧
      MemInj.Incr j j' ∧ MemInj.Incr k k' ∧
      Mem.InjectSeparated j j' m tm ∧ Mem.InjectSeparated k k' tm m := by
  intro ge tge vargs m t vres m' j k tvargs tm tvres tm' hsj hsk hinv hj hk hwf htwf
    hargs htargs hc htc
  obtain ⟨j₁, tv₂, tm₂, htc₂, hv₁, hi₁, _, _, hinc₁, hsep₁, hwf', htwf'⟩ :=
    hinj ge tge vargs m t vres m' j tm tvargs hsj hc hj hargs hwf htwf
  obtain ⟨rfl, rfl⟩ := hd _ _ _ _ _ _ _ _ htc₂ htc
  obtain ⟨k₁, v₃, m₃, hc₃, hv₂, hi₂, _, _, hinc₂, hsep₂, _, _⟩ :=
    hinj tge ge tvargs tm t _ _ k m vargs hsk htc hk htargs htwf hwf
  obtain ⟨rfl, rfl⟩ := hd _ _ _ _ _ _ _ _ hc₃ hc
  have hmi := modInv_restrictMutual j₁ k₁
  have hf := inject_restrictMutual (g := k₁) hi₁ hi₂ hwf'
  have hg := inject_restrictMutual (g := j₁) hi₂ hi₁ htwf'
  exact ⟨normDisp (restrictMutual j₁ k₁) (restrictMutual k₁ j₁),
    normDisp (restrictMutual k₁ j₁) (restrictMutual j₁ k₁),
    ⟨invPair_normDisp hmi, inject_normDisp hf hg hmi hwf',
      inject_normDisp hg hf hmi.symm htwf', hwf', htwf'⟩,
    ⟨val_inject_normDisp hmi (val_inject_restrictMutual hv₁ hv₂),
      val_inject_normDisp hmi.symm (val_inject_restrictMutual hv₂ hv₁)⟩,
    incr_normDisp_restrictMutual hinv hinc₁ hinc₂,
    incr_normDisp_restrictMutual hinv.symm hinc₂ hinc₁,
    separated_normDisp (separated_restrictMutual hsep₁),
    separated_normDisp (separated_restrictMutual hsep₂)⟩

end MemBiInject
end SafeCompCert
