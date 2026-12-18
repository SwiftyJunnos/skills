/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Common.MemoryWf
import CompCert.Common.MemoryInjectWfProof
import CompCert.Common.MemoryInjectProof
import CompCert.Common.MemoryAllocProof
import SafeCompCert.MemBiInjectDelta

/-!
# Bi-injections: an exact memory relation for `SimplLocals`

CompCert relates the source and target memories of `SimplLocals` by
`Mem.Inject j m tm`.  An injection only transports definedness *forward*: the
target may hold permissions the source lacks (`permInv` is weak), and a source
`Undef` byte may be refined by any target byte.  Safety reflection needs the
converse: every target memory operation that is defined must already be
defined in the source, with a related result.

The invariant of this file is a *bi-injection*: a pair of injections `j`
(source to target) and `k` (target to source) that are mutually inverse
(`InvPair j k`, defined in `MemBiInjectDelta`: displacements inverse modulo
`2^64`, zero inverted by zero), together with `Mem.Inject j m tm`,
`Mem.Inject k tm m`, and well-formedness of both memories.  Source blocks
outside the domain of `j` are exactly the blocks of promoted (lifted) local
variables; they are also outside the image of `k`.

The relation is symmetric (`BiInject.symm`).  Consequently every lemma is
proved once, in the forward direction (source definedness implies target
definedness), and the reflecting direction is obtained by applying it to the
swapped relation.

Values and memory values are related by `ValBi j k v tv`: `Val.Inject j v tv`
and `Val.Inject k tv v`.  Under `InvPair j k` this is equality up to the block
renaming `j`; in particular `Vundef` is only related to `Vundef`.

A mapping may carry a non-zero displacement (a multiple of `2^64` up to the
inverse one) only on blocks that have no permission at any representable
offset (`InvPair.anchored`).  Such blocks cannot be accessed through a pointer,
so every memory operation through a related pointer either happens at
displacement `0` or is empty.
-/

namespace SafeCompCert
namespace MemBiInject

open CompCert

/-! ## Mutually inverse injections

`InvPair` and its basic lemmas are in `MemBiInjectDelta`. -/

/-- An injection is injective with displacement zero. -/
def InjectiveZero (j : MemInj) : Prop :=
  (∀ b b' delta, j b = some (b', delta) → delta = 0) ∧
    (∀ b₁ b₂ b' d₁ d₂, j b₁ = some (b', d₁) → j b₂ = some (b', d₂) → b₁ = b₂)

open Classical in
/-- The canonical partial inverse of an injection. -/
noncomputable def inv (j : MemInj) : MemInj := fun b' =>
  if h : ∃ b, j b = some (b', 0) then some (Classical.choose h, 0) else none

theorem invPair_inv {j : MemInj} (hj : InjectiveZero j) : InvPair j (inv j) := by
  constructor
  · intro b b' delta hb
    have hd := hj.1 b b' delta hb
    subst hd
    have hex : ∃ x, j x = some (b', 0) := ⟨b, hb⟩
    refine ⟨0, ?_, dispInv_zero_zero, fun _ => rfl⟩
    simp only [inv, dif_pos hex]
    have hc := Classical.choose_spec hex
    rw [hj.2 _ _ _ _ _ hc hb]
  · intro b' b delta hk
    unfold inv at hk
    split at hk
    · rename_i hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨0, Classical.choose_spec hex, dispInv_zero_zero, fun _ => rfl⟩
    · contradiction

/-! ## Related values -/

/-- Values equal up to the renaming `j` (with inverse `k`). -/
def ValBi (j k : MemInj) (v tv : Val) : Prop :=
  Val.Inject j v tv ∧ Val.Inject k tv v

def ValListBi (j k : MemInj) (vs tvs : List Val) : Prop :=
  Val.InjectList j vs tvs ∧ Val.InjectList k tvs vs

def MemvalListBi (j k : MemInj) (mvs tmvs : List Memval) : Prop :=
  Memval.InjectList j mvs tmvs ∧ Memval.InjectList k tmvs mvs

theorem ValBi.symm {j k : MemInj} {v tv : Val} (h : ValBi j k v tv) : ValBi k j tv v :=
  ⟨h.2, h.1⟩

theorem ValListBi.symm {j k : MemInj} {vs tvs : List Val} (h : ValListBi j k vs tvs) :
    ValListBi k j tvs vs :=
  ⟨h.2, h.1⟩

theorem MemvalListBi.symm {j k : MemInj} {l tl : List Memval}
    (h : MemvalListBi j k l tl) : MemvalListBi k j tl l :=
  ⟨h.2, h.1⟩

theorem ValBi.incr {j k j' k' : MemInj} {v tv : Val}
    (hj : MemInj.Incr j j') (hk : MemInj.Incr k k') (h : ValBi j k v tv) :
    ValBi j' k' v tv :=
  ⟨Val.inject_incr hj h.1, Val.inject_incr hk h.2⟩

/-- Related pointers: the target pointer is the renamed, displaced source
pointer. -/
theorem ValBi.ptr_left {j k : MemInj} {b : Block} {ofs : Ptrofs}
    {tv : Val} (h : ValBi j k (.Vptr b ofs) tv) :
    ∃ bt δ, j b = some (bt, δ) ∧ tv = .Vptr bt (Ptrofs.add ofs (Ptrofs.repr δ)) := by
  cases h.1 with
  | ptr _ _ bt tofs delta hm hofs => exact ⟨bt, delta, hm, by rw [hofs]⟩

theorem ValBi.undef_left {j k : MemInj} {tv : Val} (h : ValBi j k .Vundef tv) :
    tv = .Vundef := by
  cases h.2; rfl

theorem valBi_of_nonptr (j k : MemInj) {v : Val} (h : ∀ b ofs, v ≠ .Vptr b ofs) :
    ValBi j k v v :=
  ⟨Val.inject_of_eq_nonptr j h, Val.inject_of_eq_nonptr k h⟩

theorem valBi_ptr {j k : MemInj} (hinv : InvPair j k) {b bt : Block} (ofs : Ptrofs)
    (hm : j b = some (bt, 0)) : ValBi j k (.Vptr b ofs) (.Vptr bt ofs) := by
  have hz : Ptrofs.add ofs (Ptrofs.repr 0) = ofs := by
    simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr]
  exact ⟨.ptr b ofs bt ofs 0 hm hz.symm, .ptr bt ofs b ofs 0 (hinv.inv0 hm) hz.symm⟩

/-- Pointers related by a mapping of `j` with any displacement inverted by `k`. -/
theorem valBi_ptr_disp {j k : MemInj} {b bt : Block} {δ δ' : Int} (ofs : Ptrofs)
    (hm : j b = some (bt, δ)) (hk : k bt = some (b, δ')) (hd : DispInv δ δ') :
    ValBi j k (.Vptr b ofs) (.Vptr bt (Ptrofs.add ofs (Ptrofs.repr δ))) :=
  ⟨.ptr b ofs bt _ δ hm rfl, .ptr bt _ b ofs δ' hk (hd.roundtrip ofs).symm⟩

/-- Under `InvPair`, a forward injection of a pointer is a bi-relation. -/
theorem valBi_of_inject_ptr {j k : MemInj} (hinv : InvPair j k) {b : Block} {o : Ptrofs}
    {tv : Val} (h : Val.Inject j (.Vptr b o) tv) : ValBi j k (.Vptr b o) tv := by
  cases h with
  | ptr _ _ bt to δ hm hofs =>
      obtain ⟨δ', hk, hd⟩ := hinv.inv hm
      rw [hofs]; exact valBi_ptr_disp o hm hk hd

theorem ptrofs_add_add_comm (a b c : Ptrofs) :
    Ptrofs.add (Ptrofs.add a b) c = Ptrofs.add (Ptrofs.add a c) b := by
  simp only [Ptrofs.add, Wrd.add]
  rw [BitVec.add_assoc, BitVec.add_comm b c, ← BitVec.add_assoc]

/-- Bi-related pointers stay bi-related when the same offset is added on
both sides. -/
theorem ValBi.ptr_add {j k : MemInj} {b bt : Block} {o to : Ptrofs} (n : Ptrofs)
    (h : ValBi j k (.Vptr b o) (.Vptr bt to)) :
    ValBi j k (.Vptr b (Ptrofs.add o n)) (.Vptr bt (Ptrofs.add to n)) := by
  obtain ⟨h₁, h₂⟩ := h
  cases h₁ with
  | ptr _ _ _ _ δ hm hofs =>
      cases h₂ with
      | ptr _ _ _ _ δ' hk hofs' =>
          refine ⟨.ptr _ _ _ _ δ hm ?_, .ptr _ _ _ _ δ' hk ?_⟩
          · rw [ptrofs_add_add_comm, ← hofs]
          · rw [ptrofs_add_add_comm, ← hofs']

/-! ## The invariant -/

/-- The exact memory relation: two mutually inverse injections, in both
directions, between well-formed memories. -/
structure BiInject (j k : MemInj) (m tm : Mem) : Prop where
  inv : InvPair j k
  fwd : Mem.Inject j m tm
  bwd : Mem.Inject k tm m
  wf : Mem.Wf m
  twf : Mem.Wf tm

theorem BiInject.symm {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm) :
    BiInject k j tm m :=
  ⟨h.inv.symm, h.bwd, h.fwd, h.twf, h.wf⟩

/-! ## Permissions coincide on mapped blocks -/

theorem BiInject.perm_eq {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    {b bt : Block} (hm : j b = some (bt, 0)) (ofs : Int)
    (kd : PermKind) (p : Permission) :
    Mem.perm m b ofs kd p = Mem.perm tm bt ofs kd p := by
  have hk := h.inv.inv0 hm
  cases hs : Mem.perm m b ofs kd p with
  | true =>
      have := Mem.perm_inject h.fwd hm hs
      rw [Int.add_zero] at this
      exact this.symm
  | false =>
      cases ht : Mem.perm tm bt ofs kd p with
      | false => rfl
      | true =>
          have := Mem.perm_inject h.bwd hk ht
          rw [Int.add_zero, hs] at this
          exact this

theorem rangePerm_congr {m tm : Mem} {b bt : Block} {kd : PermKind} {p : Permission}
    (hp : ∀ ofs, Mem.perm m b ofs kd p = Mem.perm tm bt ofs kd p) (lo hi : Int) :
    Mem.rangePerm m b lo hi kd p = Mem.rangePerm tm bt lo hi kd p := by
  rw [Mem.rangePerm.eq_def m b lo hi kd p, Mem.rangePerm.eq_def tm bt lo hi kd p]
  split
  · rw [hp lo, rangePerm_congr hp (lo + 1) hi]
  · rfl
termination_by (hi - lo).toNat
decreasing_by omega

theorem BiInject.rangePerm_eq {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    {b bt : Block} (hm : j b = some (bt, 0)) (lo hi : Int)
    (kd : PermKind) (p : Permission) :
    Mem.rangePerm m b lo hi kd p = Mem.rangePerm tm bt lo hi kd p :=
  rangePerm_congr (fun ofs => h.perm_eq hm ofs kd p) lo hi

theorem BiInject.validAccess_eq {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    {b bt : Block} (hm : j b = some (bt, 0)) (chunk : MemoryChunk)
    (ofs : Int) (p : Permission) :
    Mem.validAccess m chunk b ofs p = Mem.validAccess tm chunk bt ofs p := by
  simp only [Mem.validAccess, h.rangePerm_eq hm]

theorem BiInject.validPointer_eq {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    {b bt : Block} (hm : j b = some (bt, 0)) (ofs : Int) :
    Mem.validPointer m b ofs = Mem.validPointer tm bt ofs :=
  h.perm_eq hm ofs .Cur .Nonempty

theorem BiInject.weakValidPointer_eq {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    {b bt : Block} (hm : j b = some (bt, 0)) (ofs : Int) :
    Mem.weakValidPointer m b ofs = Mem.weakValidPointer tm bt ofs := by
  simp only [Mem.weakValidPointer, h.validPointer_eq hm]

/-! ## Related pointers -/

theorem ptrofs_unsigned_le_max (o : Ptrofs) : Ptrofs.unsigned o ≤ Ptrofs.maxUnsigned := by
  have := o.isLt
  simp only [Ptrofs.unsigned, Wrd.unsigned, Ptrofs.maxUnsigned, Wrd.maxUnsigned, Wrd.modulus,
    twoPowerNat]
  omega

theorem rangePerm_of_le {m : Mem} {b : Block} {lo hi : Int} {kd : PermKind} {p : Permission}
    (h : hi ≤ lo) : Mem.rangePerm m b lo hi kd p = true := by
  rw [Mem.rangePerm.eq_def]
  simp [show ¬ lo < hi by omega]

theorem rangePerm_perm_at {m : Mem} {b : Block} {lo hi i : Int}
    {k : PermKind} {p : Permission}
    (hr : Mem.rangePerm m b lo hi k p = true) (hlo : lo ≤ i) (hhi : i < hi) :
    Mem.perm m b i k p = true := by
  rw [Mem.rangePerm] at hr
  split at hr
  · simp only [Bool.and_eq_true] at hr
    by_cases heq : i = lo
    · subst i; exact hr.1
    · exact rangePerm_perm_at hr.2 (by omega) hhi
  · rename_i hn; omega
termination_by (hi - lo).toNat
decreasing_by omega

/-- A related pointer with a permission at its offset is renamed with
displacement zero. -/
theorem BiInject.ptr_anchored {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    {b : Block} {ofs : Ptrofs} {tv : Val} (ha : ValBi j k (.Vptr b ofs) tv)
    {kd : PermKind} {p : Permission} (hp : Mem.perm m b (Ptrofs.unsigned ofs) kd p = true) :
    ∃ bt, j b = some (bt, 0) ∧ tv = .Vptr bt ofs := by
  obtain ⟨bt, δ, hm, rfl⟩ := ha.ptr_left
  have hδ := h.inv.anchored_of_perm h.fwd h.bwd h.wf hm hp (ptrofs_unsigned_nonneg ofs)
    (ptrofs_unsigned_le_max ofs)
  subst hδ
  exact ⟨bt, hm, by rw [ptrofs_add_repr_zero]⟩

/-- Related pointers: either renamed with displacement zero, or invalid on
both sides (around their offsets). -/
theorem BiInject.ptr_cases {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    {b : Block} {o : Ptrofs} {tv : Val} (ha : ValBi j k (.Vptr b o) tv) :
    (∃ bt, j b = some (bt, 0) ∧ tv = .Vptr bt o) ∨
    (∃ bt to δ, j b = some (bt, δ) ∧ tv = .Vptr bt to ∧
      Mem.validPointer m b (Ptrofs.unsigned o) = false ∧
      Mem.validPointer m b (Ptrofs.unsigned o - 1) = false ∧
      Mem.validPointer tm bt (Ptrofs.unsigned to) = false ∧
      Mem.validPointer tm bt (Ptrofs.unsigned to - 1) = false) := by
  obtain ⟨bt, δ, hm, rfl⟩ := ha.ptr_left
  by_cases hδ : δ = 0
  · subst hδ
    exact .inl ⟨bt, hm, by rw [ptrofs_add_repr_zero]⟩
  · refine .inr ⟨bt, _, δ, hm, rfl, ?_⟩
    obtain ⟨δ', hk, _⟩ := h.inv.inv hm
    have hA : ∀ x : Ptrofs, (Mem.perm m b (Ptrofs.unsigned x) .Max .Nonempty = true ∨
        Mem.perm m b (Ptrofs.unsigned x - 1) .Max .Nonempty = true) → False :=
      fun x hp => hδ (h.inv.anchored h.fwd h.bwd hm x hp)
    have hB : ∀ x : Ptrofs, (Mem.perm tm bt (Ptrofs.unsigned x) .Max .Nonempty = true ∨
        Mem.perm tm bt (Ptrofs.unsigned x - 1) .Max .Nonempty = true) → False := by
      intro x hp
      have h0 := h.inv.symm.anchored h.bwd h.fwd hk x hp
      rw [h0] at hk
      exact hδ (h.inv.zero_of_back hm hk)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Bool.eq_false_iff.mpr fun hv => ?_
    · exact hA o (.inl (perm_max_nonempty h.wf hv))
    · exact hA o (.inr (perm_max_nonempty h.wf hv))
    · exact hB _ (.inl (perm_max_nonempty h.twf hv))
    · exact hB _ (.inr (perm_max_nonempty h.twf hv))

/-! ## Loads -/

private theorem rangePerm_max_of_cur {m : Mem} (hwf : Mem.Wf m) {b : Block}
    {lo hi : Int} {p : Permission}
    (hr : Mem.rangePerm m b lo hi .Cur p = true) :
    Mem.rangePerm m b lo hi .Max p = true :=
  hwf.cur_range_implies_max hr

theorem load_max {m : Mem} (hwf : Mem.Wf m) {chunk : MemoryChunk} {b : Block}
    {ofs : Int} {v : Val} (hl : Mem.load chunk m b ofs = some v) :
    Mem.rangePerm m b ofs (ofs + chunk.size) .Max .Readable = true := by
  unfold Mem.load at hl
  split at hl
  · rename_i hva
    simp only [Mem.validAccess, Bool.and_eq_true] at hva
    exact rangePerm_max_of_cur hwf hva.1
  · contradiction

/-- Forward load: a defined source load at a mapped block is a defined target
load at the renamed block, with a related value.  Applied to `h.symm`, this
is the reflection of target loads. -/
theorem BiInject.load {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    {b bt : Block} (hm : j b = some (bt, 0)) {chunk : MemoryChunk}
    {ofs : Int} {v : Val} (hl : Mem.load chunk m b ofs = some v) :
    ∃ tv, Mem.load chunk tm bt ofs = some tv ∧ ValBi j k v tv := by
  obtain ⟨tv, htl, hinj⟩ := Mem.load_inject h.fwd hm (load_max h.wf hl) hl
  rw [Int.add_zero] at htl
  obtain ⟨v', hl', hinj'⟩ := Mem.load_inject h.bwd (h.inv.inv0 hm) (load_max h.twf htl) htl
  rw [Int.add_zero, hl] at hl'
  cases hl'
  exact ⟨tv, htl, hinj, hinj'⟩

/-- Target loads at the image of a source block are reflected. -/
theorem BiInject.load_reflect {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    {b bt : Block} (hm : j b = some (bt, 0)) {chunk : MemoryChunk}
    {ofs : Int} {tv : Val} (htl : Mem.load chunk tm bt ofs = some tv) :
    ∃ v, Mem.load chunk m b ofs = some v ∧ ValBi j k v tv := by
  obtain ⟨v, hl, hv⟩ := h.symm.load (h.inv.inv0 hm) htl
  exact ⟨v, hl, hv.symm⟩

theorem BiInject.loadv {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    {chunk : MemoryChunk} {a ta v : Val} (ha : ValBi j k a ta)
    (hl : Mem.loadv chunk m a = some v) :
    ∃ tv, Mem.loadv chunk tm ta = some tv ∧ ValBi j k v tv := by
  cases a with
  | Vptr b ofs =>
      have hl' : Mem.load chunk m b (Ptrofs.unsigned ofs) = some v := hl
      have hsize : 0 < chunk.size := by cases chunk <;> decide
      obtain ⟨bt, hm, rfl⟩ :=
        h.ptr_anchored ha (Mem.rangePerm_first (by omega) (load_max h.wf hl'))
      exact h.load hm hl'
  | _ => simp [Mem.loadv] at hl

theorem BiInject.loadv_reflect {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    {chunk : MemoryChunk} {a ta tv : Val} (ha : ValBi j k a ta)
    (htl : Mem.loadv chunk tm ta = some tv) :
    ∃ v, Mem.loadv chunk m a = some v ∧ ValBi j k v tv := by
  obtain ⟨v, hl, hv⟩ := h.symm.loadv ha.symm htl
  exact ⟨v, hl, hv.symm⟩

theorem BiInject.loadbytes {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    {b bt : Block} (hm : j b = some (bt, 0)) {ofs n : Int}
    {bytes : List Memval} (hl : Mem.loadbytes m b ofs n = some bytes) :
    ∃ tbytes, Mem.loadbytes tm bt ofs n = some tbytes ∧ MemvalListBi j k bytes tbytes := by
  obtain ⟨tb, htl, hinj⟩ := Mem.loadbytes_inject h.fwd hm hl
  rw [Int.add_zero] at htl
  obtain ⟨b', hl', hinj'⟩ := Mem.loadbytes_inject h.bwd (h.inv.inv0 hm) htl
  rw [Int.add_zero, hl] at hl'
  cases hl'
  exact ⟨tb, htl, hinj, hinj'⟩

theorem BiInject.loadbytes_reflect {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    {b bt : Block} (hm : j b = some (bt, 0)) {ofs n : Int}
    {tbytes : List Memval} (htl : Mem.loadbytes tm bt ofs n = some tbytes) :
    ∃ bytes, Mem.loadbytes m b ofs n = some bytes ∧ MemvalListBi j k bytes tbytes := by
  obtain ⟨bs, hl, hb⟩ := h.symm.loadbytes (h.inv.inv0 hm) htl
  exact ⟨bs, hl, hb.symm⟩

/-- Byte load through a related pointer (possibly empty). -/
theorem BiInject.loadbytes_ptr {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    {b : Block} {ofs : Ptrofs} {ta : Val} (ha : ValBi j k (.Vptr b ofs) ta) {n : Int}
    {bytes : List Memval} (hl : Mem.loadbytes m b (Ptrofs.unsigned ofs) n = some bytes) :
    ∃ bt tofs tbytes, ta = .Vptr bt tofs ∧
      Mem.loadbytes tm bt (Ptrofs.unsigned tofs) n = some tbytes ∧
      MemvalListBi j k bytes tbytes := by
  by_cases hn : n ≤ 0
  · obtain ⟨bt, δ, _, rfl⟩ := ha.ptr_left
    have hz : n.toNat = 0 := by omega
    have e1 : Mem.loadbytes m b (Ptrofs.unsigned ofs) n = some [] := by
      simp [Mem.loadbytes, rangePerm_of_le (show Ptrofs.unsigned ofs + n ≤ Ptrofs.unsigned ofs
        by omega), hz, Mem.getN]
    refine ⟨bt, _, [], rfl, ?_, ?_⟩
    · simp [Mem.loadbytes, rangePerm_of_le (show
        Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr δ)) + n ≤
          Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr δ)) by omega), hz, Mem.getN]
    · rw [hl] at e1; cases e1; exact ⟨.nil, .nil⟩
  · have hr : Mem.rangePerm m b (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs + n) .Cur
        .Readable = true := by
      unfold Mem.loadbytes at hl
      split at hl
      · assumption
      · contradiction
    obtain ⟨bt, hm, rfl⟩ := h.ptr_anchored ha (Mem.rangePerm_first (by omega) hr)
    obtain ⟨tb, htl, hb⟩ := h.loadbytes hm hl
    exact ⟨bt, ofs, tb, rfl, htl, hb⟩

theorem BiInject.loadbytes_ptr_reflect {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    {a : Val} {bt : Block} {tofs : Ptrofs} (ha : ValBi j k a (.Vptr bt tofs)) {n : Int}
    {tbytes : List Memval} (htl : Mem.loadbytes tm bt (Ptrofs.unsigned tofs) n = some tbytes) :
    ∃ b ofs bytes, a = .Vptr b ofs ∧
      Mem.loadbytes m b (Ptrofs.unsigned ofs) n = some bytes ∧
      MemvalListBi j k bytes tbytes := by
  obtain ⟨b, ofs, bytes, ha', hl, hb⟩ := h.symm.loadbytes_ptr ha.symm htl
  exact ⟨b, ofs, bytes, ha', hl, hb.symm⟩

/-! ## Stores -/

theorem store_block_pos {m m' : Mem} (hwf : Mem.Wf m) {chunk : MemoryChunk}
    {b : Block} {ofs : Int} {v : Val} (hs : Mem.store chunk m b ofs v = some m') :
    1 ≤ b := by
  unfold Mem.store at hs
  split at hs
  · rename_i hva
    simp only [Mem.validAccess, Bool.and_eq_true] at hva
    have hsize : 0 < chunk.size := by cases chunk <;> decide
    exact hwf.block_pos_of_perm (Mem.rangePerm_first (by omega) hva.1)
  · contradiction

/-- Forward store at a mapped block: the target store at the renamed block is
defined and the bi-injection is preserved. -/
theorem BiInject.store {j k : MemInj} {m tm m' : Mem} (h : BiInject j k m tm)
    {b bt : Block} (hm : j b = some (bt, 0)) {chunk : MemoryChunk}
    {ofs : Int} {v tv : Val} (hv : ValBi j k v tv)
    (hs : Mem.store chunk m b ofs v = some m') :
    ∃ tm', Mem.store chunk tm bt ofs tv = some tm' ∧ BiInject j k m' tm' := by
  have hva : Mem.validAccess m chunk b ofs .Writable = true := by
    unfold Mem.store at hs
    split at hs
    · assumption
    · contradiction
  have htva : Mem.validAccess tm chunk bt ofs .Writable = true := by
    rw [← h.validAccess_eq hm]; exact hva
  have hts : ∃ tm', Mem.store chunk tm bt ofs tv = some tm' := by
    unfold Mem.store
    rw [if_pos htva]
    exact ⟨_, rfl⟩
  obtain ⟨tm', hts⟩ := hts
  have hpos := store_block_pos h.wf hs
  have htpos := store_block_pos h.twf hts
  refine ⟨tm', hts, h.inv, ?_, ?_, Mem.wf_store h.wf hpos hs, Mem.wf_store h.twf htpos hts⟩
  · exact Mem.store_mapped_inject_wf h.wf hpos htpos h.fwd hs
      (by rw [Int.add_zero]; exact hts) hm hv.1
  · exact Mem.store_mapped_inject_wf h.twf htpos hpos h.bwd hts
      (by rw [Int.add_zero]; exact hs) (h.inv.inv0 hm) hv.2

/-- Reflection of a target store at the image of a source block. -/
theorem BiInject.store_reflect {j k : MemInj} {m tm tm' : Mem} (h : BiInject j k m tm)
    {b bt : Block} (hm : j b = some (bt, 0)) {chunk : MemoryChunk}
    {ofs : Int} {v tv : Val} (hv : ValBi j k v tv)
    (hts : Mem.store chunk tm bt ofs tv = some tm') :
    ∃ m', Mem.store chunk m b ofs v = some m' ∧ BiInject j k m' tm' := by
  obtain ⟨m', hs, h'⟩ := h.symm.store (h.inv.inv0 hm) hv.symm hts
  exact ⟨m', hs, h'.symm⟩

theorem BiInject.storev {j k : MemInj} {m tm m' : Mem} (h : BiInject j k m tm)
    {chunk : MemoryChunk} {a ta v tv : Val} (ha : ValBi j k a ta) (hv : ValBi j k v tv)
    (hs : Mem.storev chunk m a v = some m') :
    ∃ tm', Mem.storev chunk tm ta tv = some tm' ∧ BiInject j k m' tm' := by
  cases a with
  | Vptr b ofs =>
      have hs' : Mem.store chunk m b (Ptrofs.unsigned ofs) v = some m' := hs
      have hva : Mem.validAccess m chunk b (Ptrofs.unsigned ofs) .Writable = true := by
        unfold Mem.store at hs'
        split at hs'
        · assumption
        · contradiction
      simp only [Mem.validAccess, Bool.and_eq_true] at hva
      have hsize : 0 < chunk.size := by cases chunk <;> decide
      obtain ⟨bt, hm, rfl⟩ := h.ptr_anchored ha (Mem.rangePerm_first (by omega) hva.1)
      exact h.store hm hv hs'
  | _ => simp [Mem.storev] at hs

theorem BiInject.storev_reflect {j k : MemInj} {m tm tm' : Mem} (h : BiInject j k m tm)
    {chunk : MemoryChunk} {a ta v tv : Val} (ha : ValBi j k a ta) (hv : ValBi j k v tv)
    (hts : Mem.storev chunk tm ta tv = some tm') :
    ∃ m', Mem.storev chunk m a v = some m' ∧ BiInject j k m' tm' := by
  obtain ⟨m', hs, h'⟩ := h.symm.storev ha.symm hv.symm hts
  exact ⟨m', hs, h'.symm⟩

theorem ptree_set_zero {A : Type} (v : A) (t : PTree A) : PTree.set 0 v t = t := by
  rw [PTree.set.eq_def]
  simp

/-- A byte store into the artificial block `0` leaves the memory unchanged. -/
theorem storebytes_zero_eq {m m' : Mem} {ofs : Int} {bytes : List Memval}
    (hs : Mem.storebytes m 0 ofs bytes = some m') : m' = m := by
  unfold Mem.storebytes at hs
  split at hs
  · cases hs
    cases m with
    | mk c a n =>
        simp only [PMap.set, ptree_set_zero]
  · contradiction

private theorem wf_storebytes_any {m m' : Mem} (hwf : Mem.Wf m) {b : Block}
    {ofs : Int} {bytes : List Memval} (hs : Mem.storebytes m b ofs bytes = some m') :
    Mem.Wf m' := by
  cases b with
  | zero => rw [storebytes_zero_eq hs]; exact hwf
  | succ n => exact Mem.wf_storebytes hwf (Nat.succ_le_succ (Nat.zero_le n)) hs

/-- Two memories that agree on everything an injection observes. -/
structure SameMem (m m' : Mem) : Prop where
  nextblock : m'.nextblock = m.nextblock
  perm : ∀ b ofs kd p, Mem.perm m' b ofs kd p = Mem.perm m b ofs kd p
  contents : ∀ b, PMap.get b m'.memContents = PMap.get b m.memContents

theorem SameMem.rangePerm {m m' : Mem} (h : SameMem m m') (b : Block) (lo hi : Int)
    (kd : PermKind) (p : Permission) :
    Mem.rangePerm m' b lo hi kd p = Mem.rangePerm m b lo hi kd p :=
  rangePerm_congr (fun ofs => h.perm b ofs kd p) lo hi

theorem inject_sameMem {f : MemInj} {m₁ n₁ m₂ n₂ : Mem} (hi : Mem.Inject f m₁ m₂)
    (h₁ : SameMem m₁ n₁) (h₂ : SameMem m₂ n₂) : Mem.Inject f n₁ n₂ where
  core := {
    perm := by
      intro b₁ b₂ delta ofs kd p hm hp
      rw [h₂.perm]; rw [h₁.perm] at hp
      exact hi.core.perm b₁ b₂ delta ofs kd p hm hp
    align := by
      intro b₁ b₂ delta chunk ofs p hm hr
      rw [h₁.rangePerm] at hr
      exact hi.core.align b₁ b₂ delta chunk ofs p hm hr
    memval := by
      intro b₁ ofs b₂ delta hm hp
      rw [h₁.contents, h₂.contents]; rw [h₁.perm] at hp
      exact hi.core.memval b₁ ofs b₂ delta hm hp }
  freeblocks := by
    intro b hb
    apply hi.freeblocks b
    unfold Mem.validBlock at hb ⊢
    rwa [h₁.nextblock] at hb
  mappedblocks := by
    intro b b' delta hm
    have := hi.mappedblocks b b' delta hm
    unfold Mem.validBlock at this ⊢
    rwa [h₂.nextblock]
  noOverlap := by
    intro b₁ b₁' d₁ b₂ b₂' d₂ o₁ o₂ hne hm₁ hm₂ hp₁ hp₂
    rw [h₁.perm] at hp₁ hp₂
    exact hi.noOverlap b₁ b₁' d₁ b₂ b₂' d₂ o₁ o₂ hne hm₁ hm₂ hp₁ hp₂
  representable := by
    intro b b' delta ofs hm hp
    rw [h₁.perm, h₁.perm] at hp
    exact hi.representable b b' delta ofs hm hp
  permInv := by
    intro b₁ ofs b₂ delta kd p hm hp
    rw [h₂.perm] at hp
    rw [h₁.perm, h₁.perm]
    exact hi.permInv b₁ ofs b₂ delta kd p hm hp

private theorem pmap_get_set_get {A : Type} (b s : Block) (c : PMap A) :
    PMap.get b (PMap.set s (PMap.get s c) c) = PMap.get b c := by
  cases s with
  | zero => simp only [PMap.set, ptree_set_zero]
  | succ n =>
      by_cases hb : b = n + 1
      · subst hb
        simp only [PMap.get, PMap.set]
        rw [PTree.get_set_same (Nat.succ_le_succ (Nat.zero_le n))]
        rfl
      · simp only [PMap.get, PMap.set]
        rw [PTree.get_set_ne hb]

/-- An empty byte store changes nothing observable. -/
theorem storebytes_nil_sameMem {m m' : Mem} {b : Block} {ofs : Int}
    (hs : Mem.storebytes m b ofs [] = some m') : SameMem m m' := by
  refine ⟨Mem.nextblock_storebytes hs, fun _ _ _ _ => Mem.perm_storebytes hs, ?_⟩
  intro b'
  unfold Mem.storebytes at hs
  split at hs
  · cases hs
    simp only [Mem.setN]
    exact pmap_get_set_get b' b m.memContents
  · contradiction

private theorem inject_storebytes_pair {f : MemInj} {m₁ n₁ m₂ n₂ : Mem}
    {b₁ b₂ : Block} {ofs : Int} {bytes₁ bytes₂ : List Memval}
    (hwf₁ : Mem.Wf m₁) (hwf₂ : Mem.Wf m₂) (hinj : Mem.Inject f m₁ m₂)
    (hs₁ : Mem.storebytes m₁ b₁ ofs bytes₁ = some n₁)
    (hs₂ : Mem.storebytes m₂ b₂ ofs bytes₂ = some n₂)
    (hm : f b₁ = some (b₂, 0)) (hbytes : Memval.InjectList f bytes₁ bytes₂) :
    Mem.Inject f n₁ n₂ := by
  cases bytes₁ with
  | cons x xs =>
      have hne₂ : bytes₂ ≠ [] := by
        intro he; subst he; cases hbytes
      have hpos₁ := Mem.storebytesBlockPositive hwf₁ (by simp) hs₁
      have hpos₂ := Mem.storebytesBlockPositive hwf₂ hne₂ hs₂
      exact Mem.storebytes_mapped_inject_wf hwf₁ hpos₁ hpos₂ hinj hs₁
        (by rw [Int.add_zero]; exact hs₂) hm hbytes
  | nil =>
      cases hbytes
      exact inject_sameMem hinj (storebytes_nil_sameMem hs₁) (storebytes_nil_sameMem hs₂)

/-- Forward byte store at a mapped block. -/
theorem BiInject.storebytes {j k : MemInj} {m tm m' : Mem} (h : BiInject j k m tm)
    {b bt : Block} (hm : j b = some (bt, 0)) {ofs : Int}
    {bytes tbytes : List Memval} (hb : MemvalListBi j k bytes tbytes)
    (hs : Mem.storebytes m b ofs bytes = some m') :
    ∃ tm', Mem.storebytes tm bt ofs tbytes = some tm' ∧ BiInject j k m' tm' := by
  have hlen := Memval.injectList_length hb.1
  have hr := Mem.storebytes_rangePerm hs
  have htr : Mem.rangePerm tm bt ofs (ofs + (tbytes.length : Int)) .Cur .Writable = true := by
    rw [← hlen, ← h.rangePerm_eq hm]; exact hr
  have hts : ∃ tm', Mem.storebytes tm bt ofs tbytes = some tm' := by
    unfold Mem.storebytes
    rw [if_pos htr]
    exact ⟨_, rfl⟩
  obtain ⟨tm', hts⟩ := hts
  exact ⟨tm', hts, h.inv,
    inject_storebytes_pair h.wf h.twf h.fwd hs hts hm hb.1,
    inject_storebytes_pair h.twf h.wf h.bwd hts hs (h.inv.inv0 hm) hb.2,
    wf_storebytes_any h.wf hs, wf_storebytes_any h.twf hts⟩

theorem BiInject.storebytes_reflect {j k : MemInj} {m tm tm' : Mem} (h : BiInject j k m tm)
    {b bt : Block} (hm : j b = some (bt, 0)) {ofs : Int}
    {bytes tbytes : List Memval} (hb : MemvalListBi j k bytes tbytes)
    (hts : Mem.storebytes tm bt ofs tbytes = some tm') :
    ∃ m', Mem.storebytes m b ofs bytes = some m' ∧ BiInject j k m' tm' := by
  obtain ⟨m', hs, h'⟩ := h.symm.storebytes (h.inv.inv0 hm) hb.symm hts
  exact ⟨m', hs, h'.symm⟩

/-- Byte store through a related pointer (possibly empty). -/
theorem BiInject.storebytes_ptr {j k : MemInj} {m tm m' : Mem} (h : BiInject j k m tm)
    {b : Block} {ofs : Ptrofs} {ta : Val} (ha : ValBi j k (.Vptr b ofs) ta)
    {bytes tbytes : List Memval} (hb : MemvalListBi j k bytes tbytes)
    (hs : Mem.storebytes m b (Ptrofs.unsigned ofs) bytes = some m') :
    ∃ bt tofs tm', ta = .Vptr bt tofs ∧
      Mem.storebytes tm bt (Ptrofs.unsigned tofs) tbytes = some tm' ∧ BiInject j k m' tm' := by
  cases bytes with
  | nil =>
      have htb : tbytes = [] := by cases hb.1; rfl
      subst htb
      obtain ⟨bt, δ, _, rfl⟩ := ha.ptr_left
      have hts : ∃ tm', Mem.storebytes tm bt
          (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr δ))) [] = some tm' := by
        unfold Mem.storebytes
        rw [if_pos (rangePerm_of_le (by simp))]
        exact ⟨_, rfl⟩
      obtain ⟨tm', hts⟩ := hts
      have s₁ := storebytes_nil_sameMem hs
      have s₂ := storebytes_nil_sameMem hts
      exact ⟨bt, _, tm', rfl, hts, h.inv, inject_sameMem h.fwd s₁ s₂,
        inject_sameMem h.bwd s₂ s₁, wf_storebytes_any h.wf hs, wf_storebytes_any h.twf hts⟩
  | cons x xs =>
      have hr := Mem.storebytes_rangePerm hs
      have hlt : Ptrofs.unsigned ofs < Ptrofs.unsigned ofs + ((x :: xs).length : Int) := by
        simp only [List.length_cons]; omega
      obtain ⟨bt, hm, rfl⟩ := h.ptr_anchored ha (Mem.rangePerm_first hlt hr)
      obtain ⟨tm', hts, h'⟩ := h.storebytes hm hb hs
      exact ⟨bt, ofs, tm', rfl, hts, h'⟩

theorem BiInject.storebytes_ptr_reflect {j k : MemInj} {m tm tm' : Mem}
    (h : BiInject j k m tm) {a : Val} {bt : Block} {tofs : Ptrofs}
    (ha : ValBi j k a (.Vptr bt tofs)) {bytes tbytes : List Memval}
    (hb : MemvalListBi j k bytes tbytes)
    (hts : Mem.storebytes tm bt (Ptrofs.unsigned tofs) tbytes = some tm') :
    ∃ b ofs m', a = .Vptr b ofs ∧
      Mem.storebytes m b (Ptrofs.unsigned ofs) bytes = some m' ∧ BiInject j k m' tm' := by
  obtain ⟨b, ofs, m', ha', hs, h'⟩ := h.symm.storebytes_ptr ha.symm hb.symm hts
  exact ⟨b, ofs, m', ha', hs, h'.symm⟩

/-! ## Pointer comparisons -/

/-- Shape of related values: identical non-pointers, renamed pointers with
displacement zero, or pointers that are invalid on both sides. -/
theorem BiInject.valCases {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm) {v tv : Val}
    (hv : ValBi j k v tv) :
    (tv = v ∧ ∀ b ofs, v ≠ .Vptr b ofs) ∨
    (∃ b bt ofs, v = .Vptr b ofs ∧ tv = .Vptr bt ofs ∧ j b = some (bt, 0)) ∨
    (∃ b bt o to δ, v = .Vptr b o ∧ tv = .Vptr bt to ∧ j b = some (bt, δ) ∧
      Mem.validPointer m b (Ptrofs.unsigned o) = false ∧
      Mem.validPointer m b (Ptrofs.unsigned o - 1) = false ∧
      Mem.validPointer tm bt (Ptrofs.unsigned to) = false ∧
      Mem.validPointer tm bt (Ptrofs.unsigned to - 1) = false) := by
  cases v with
  | Vptr b ofs =>
      rcases h.ptr_cases hv with ⟨bt, hm, rfl⟩ | ⟨bt, to, δ, hm, rfl, h₁, h₂, h₃, h₄⟩
      · exact .inr (.inl ⟨b, bt, ofs, rfl, rfl, hm⟩)
      · exact .inr (.inr ⟨b, bt, ofs, to, δ, rfl, rfl, hm, h₁, h₂, h₃, h₄⟩)
  | Vundef => exact .inl ⟨hv.undef_left, fun _ _ h => nomatch h⟩
  | _ => cases hv.1; exact .inl ⟨rfl, fun _ _ h => nomatch h⟩

private theorem beq_block_iff {j k : MemInj} (hinv : InvPair j k) {b₁ b₂ bt₁ bt₂ : Block}
    {d₁ d₂ : Int} (h₁ : j b₁ = some (bt₁, d₁)) (h₂ : j b₂ = some (bt₂, d₂)) :
    (b₁ == b₂) = (bt₁ == bt₂) := by
  by_cases hb : b₁ = b₂
  · subst hb; rw [h₁] at h₂; cases h₂; simp
  · have : bt₁ ≠ bt₂ := by
      intro he; subst he; exact hb (hinv.injective h₁ h₂)
    have e₁ : (b₁ == b₂) = false := by simpa using hb
    have e₂ : (bt₁ == bt₂) = false := by simpa using this
    rw [e₁, e₂]

/-- Unsigned 32-bit comparisons agree on related arguments (both directions,
since this is an equality of `Option Bool`). -/
theorem BiInject.cmpuBool_eq {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    (c : Comparison) {v₁ v₂ tv₁ tv₂ : Val} (h₁ : ValBi j k v₁ tv₁) (h₂ : ValBi j k v₂ tv₂) :
    Val.cmpuBool (Mem.validPointer m) c v₁ v₂ = Val.cmpuBool (Mem.validPointer tm) c tv₁ tv₂ := by
  rcases h.valCases h₁ with ⟨rfl, hn₁⟩ | ⟨b₁, bt₁, o₁, rfl, rfl, hm₁⟩ |
      ⟨b₁, bt₁, o₁, to₁, d₁, rfl, rfl, hm₁, a₁, a₂, a₃, a₄⟩ <;>
  rcases h.valCases h₂ with ⟨rfl, hn₂⟩ | ⟨b₂, bt₂, o₂, rfl, rfl, hm₂⟩ |
      ⟨b₂, bt₂, o₂, to₂, d₂, rfl, rfl, hm₂, c₁, c₂, c₃, c₄⟩
  · cases tv₁ <;> cases tv₂ <;> first
      | rfl
      | exact absurd rfl (hn₁ _ _)
      | exact absurd rfl (hn₂ _ _)
  · cases tv₁ <;> simp only [Val.cmpuBool, h.validPointer_eq hm₂]
    exact absurd rfl (hn₁ _ _)
  · cases tv₁ <;> simp [Val.cmpuBool, c₁, c₂, c₃, c₄]
  · cases tv₂ <;> simp only [Val.cmpuBool, h.validPointer_eq hm₁]
    exact absurd rfl (hn₂ _ _)
  · simp only [Val.cmpuBool, h.validPointer_eq hm₁, h.validPointer_eq hm₂,
      beq_block_iff h.inv hm₁ hm₂]
  · simp [Val.cmpuBool, c₁, c₂, c₃, c₄]
  · cases tv₂ <;> simp [Val.cmpuBool, a₁, a₂, a₃, a₄]
  · simp [Val.cmpuBool, a₁, a₂, a₃, a₄]
  · simp [Val.cmpuBool, a₁, a₂, a₃, a₄]

/-- Unsigned 64-bit comparisons agree on related arguments. -/
theorem BiInject.cmpluBool_eq {j k : MemInj} {m tm : Mem} (h : BiInject j k m tm)
    (c : Comparison) {v₁ v₂ tv₁ tv₂ : Val} (h₁ : ValBi j k v₁ tv₁) (h₂ : ValBi j k v₂ tv₂) :
    Val.cmpluBool (Mem.validPointer m) c v₁ v₂ = Val.cmpluBool (Mem.validPointer tm) c tv₁ tv₂ := by
  rcases h.valCases h₁ with ⟨rfl, hn₁⟩ | ⟨b₁, bt₁, o₁, rfl, rfl, hm₁⟩ |
      ⟨b₁, bt₁, o₁, to₁, d₁, rfl, rfl, hm₁, a₁, a₂, a₃, a₄⟩ <;>
  rcases h.valCases h₂ with ⟨rfl, hn₂⟩ | ⟨b₂, bt₂, o₂, rfl, rfl, hm₂⟩ |
      ⟨b₂, bt₂, o₂, to₂, d₂, rfl, rfl, hm₂, c₁, c₂, c₃, c₄⟩
  · cases tv₁ <;> cases tv₂ <;> first
      | rfl
      | exact absurd rfl (hn₁ _ _)
      | exact absurd rfl (hn₂ _ _)
  · cases tv₁ <;> simp only [Val.cmpluBool, h.validPointer_eq hm₂]
    exact absurd rfl (hn₁ _ _)
  · cases tv₁ <;> simp [Val.cmpluBool, c₁, c₂, c₃, c₄]
  · cases tv₂ <;> simp only [Val.cmpluBool, h.validPointer_eq hm₁]
    exact absurd rfl (hn₂ _ _)
  · simp only [Val.cmpluBool, h.validPointer_eq hm₁, h.validPointer_eq hm₂,
      beq_block_iff h.inv hm₁ hm₂]
  · simp [Val.cmpluBool, c₁, c₂, c₃, c₄]
  · cases tv₂ <;> simp [Val.cmpluBool, a₁, a₂, a₃, a₄]
  · simp [Val.cmpluBool, a₁, a₂, a₃, a₄]
  · simp [Val.cmpluBool, a₁, a₂, a₃, a₄]

end MemBiInject
end SafeCompCert
