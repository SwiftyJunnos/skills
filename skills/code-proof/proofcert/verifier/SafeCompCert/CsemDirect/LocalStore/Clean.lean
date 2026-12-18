/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.PointerInjectProof
import CompCert.Common.MemoryWf
import CompCert.Common.MemoryInjectStoreProof

/-!
# Local store, memory side: values that do not point into protected blocks

Vocabulary of the local-store invariant (`CsemDirect.LocalStore`), for a set `B` of
*protected* blocks (the blocks of the promotable locals of the active frames) and a bound
`n` (the next block of the current memory):

* `hide B n`: the flat injection that is the identity on the blocks below `n` outside `B`
  and unmaps every other block.
* `ValOk B n v`: `v` is not a pointer into `B` nor beyond `n` (`valOk_iff`); it is
  `Val.Inject (hide B n) v v`, so the injection lemmas of the port (`Cop` operators,
  `decodeVal`, `encodeVal`) give the value facts for free.
* `MvOk B n c` for memvals, `MemOk B m` for every cell of every block of `m`.
* `selfInject`: a well-formed `MemOk` memory injects into itself through `hide B nextblock`,
  hence `cast_ok`, `unop_ok`, `binop_ok`, `load_ok`, ...: the operators of `Cop` and the loads
  never produce a pointer into `B`.
* preservation of `MemOk` by `store`, `storebytes`, `alloc`, `free`, `freeList`;
* `Mem.UnchangedOn` helpers: an operation on a block outside `P` leaves `P` unchanged.

Written from CompCert's `Memory.v`/`Values.v` vocabulary (LGPL part of the port); no pass
of the compiler is used.
-/

namespace SafeCompCert
namespace CsemDirect
namespace LocalStore

open CompCert

/-- The fast path of `bomega`: `omega` after unfolding `Block`/`Positive` only in the target and in the
hypotheses `omega` reads (elaborator in `WP/BOmega.lean`, imported by `WP/Tactics.lean`; track
compile-perf/wptac2).  Declared here without an elaborator: in a module that does not import
`WP/BOmega.lean` it fails at once. -/
syntax (name := bomegaFast) "bomega_fast" : tactic

/-- `omega` through the `Block`/`Positive` abbreviations (which `omega` does not unfold):
`simp only [Block, Positive] at *`, then `omega`.  The fast path `bomega_fast` is tried first; when it
fails (or is not available), the original script runs from the same state, so `bomega` closes every
goal it closed before, with a proof the kernel checks. -/
macro "bomega" : tactic =>
  `(tactic| first
    | bomega_fast
    | ((try simp only [CompCert.Block, CompCert.Positive] at *) ; omega))

/-! ## Maps -/

theorem pmap_get_set_ne {A : Type} {p q : Positive} (h : p ≠ q) (v : A) (m : PMap A) :
    PMap.get p (PMap.set q v m) = PMap.get p m := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_ne h]

theorem pmap_get_set_same {A : Type} {p : Positive} (hp : 1 ≤ p) (v : A) (m : PMap A) :
    PMap.get p (PMap.set p v m) = v := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_same hp]
  rfl

theorem pmap_get_set_cases {A : Type} (p q : Positive) (v : A) (m : PMap A) :
    PMap.get p (PMap.set q v m) = v ∨ PMap.get p (PMap.set q v m) = PMap.get p m := by
  by_cases h : p = q
  · subst h
    by_cases h1 : 1 ≤ p
    · left; exact pmap_get_set_same h1 v m
    · right
      have h0 : p = 0 := Nat.le_zero.mp (Nat.not_lt.mp h1)
      subst h0
      simp only [PMap.get, PMap.set, PTree.get_zero]
  · right; exact pmap_get_set_ne h v m

theorem zIndex_pos (z : Int) : 1 ≤ zIndex z := by
  show 1 ≤ ((if z == 0 then 1 else if z > 0 then 2 * z.toNat else 2 * (-z).toNat + 1 : Nat))
  split <;> (try split) <;> simp only [beq_iff_eq] at * <;> omega

theorem zIndex_inj {z z' : Int} (h : zIndex z = zIndex z') : z = z' := by
  have h' : ((if z == 0 then 1 else if z > 0 then 2 * z.toNat else 2 * (-z).toNat + 1 : Nat)) =
      (if z' == 0 then 1 else if z' > 0 then 2 * z'.toNat else 2 * (-z').toNat + 1 : Nat) := h
  split at h' <;> split at h' <;> (try split at h') <;> (try split at h') <;>
    simp only [beq_iff_eq] at * <;> omega

theorem ptrofs_add_repr_zero (o : Ptrofs) : Ptrofs.add o (Ptrofs.repr 0) = o := by
  simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr]

theorem ptrofs_unsigned_range (o : Ptrofs) :
    0 ≤ Ptrofs.unsigned o ∧ Ptrofs.unsigned o ≤ Ptrofs.maxUnsigned := by
  simp only [Ptrofs.unsigned, Wrd.unsigned, Ptrofs.maxUnsigned, Wrd.maxUnsigned, Wrd.modulus]
  have := o.isLt
  have h2 : twoPowerNat 64 = 18446744073709551616 := by decide
  rw [h2]
  omega

theorem zmap_get_set (p q : Int) (v : A) (c : ZMap A) :
    ZMap.get q (ZMap.set p v c) = if q = p then v else ZMap.get q c := by
  simp only [ZMap.get, ZMap.set]
  by_cases h : q = p
  · subst h; simp [pmap_get_set_same (zIndex_pos q)]
  · rw [pmap_get_set_ne (fun he => h (zIndex_inj he))]; simp [h]

theorem zmap_get_init (q : Int) (v : A) : ZMap.get q (ZMap.init v) = v := by
  simp [ZMap.get, ZMap.init, PMap.get, PMap.init, PTree.empty, PTree.get]

/-- A cell of `setN l p c` comes from `l` or from `c`. -/
theorem get_setN_mem (l : List Memval) (p q : Int) (c : ZMap Memval) :
    ZMap.get q (Mem.setN l p c) ∈ l ∨ ZMap.get q (Mem.setN l p c) = ZMap.get q c := by
  induction l generalizing p c with
  | nil => right; rfl
  | cons v vl ih =>
      simp only [Mem.setN]
      rcases ih (p + 1) (ZMap.set p v c) with h | h
      · left; exact List.mem_cons_of_mem _ h
      · rw [h, zmap_get_set]
        split
        · left; exact List.mem_cons_self
        · right; rfl

/-! ## The hiding injection -/

open Classical in
/-- Identity on the blocks below `n` outside `B`; unmapped elsewhere. -/
noncomputable def hide (B : Block → Prop) (n : Block) : MemInj :=
  fun b => if b < n ∧ ¬ B b then some (b, 0) else none

theorem hide_some {B : Block → Prop} {n b : Block} (h : b < n) (hb : ¬ B b) :
    hide B n b = some (b, 0) := by
  simp [hide, h, hb]

theorem hide_eq_some {B : Block → Prop} {n b b' : Block} {d : Int}
    (h : hide B n b = some (b', d)) : b' = b ∧ d = 0 ∧ b < n ∧ ¬ B b := by
  unfold hide at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm, hc.1, hc.2⟩
  · cases h

theorem hide_none {B : Block → Prop} {n b : Block} (h : ¬ b < n ∨ B b) :
    hide B n b = none := by
  unfold hide
  split
  · rename_i hc; rcases h with h | h
    · exact absurd hc.1 h
    · exact absurd h hc.2
  · rfl

theorem hide_incr {B B' : Block → Prop} {n n' : Block} (hB : ∀ b, B' b → B b)
    (hn : n ≤ n') : MemInj.Incr (hide B n) (hide B' n') := by
  intro b b' d h
  obtain ⟨rfl, rfl, hlt, hnb⟩ := hide_eq_some h
  exact hide_some (Nat.lt_of_lt_of_le hlt hn) (fun h' => hnb (hB _ h'))

/-- The general form: `B'` may add blocks not below `n`. -/
theorem hide_incr' {B B' : Block → Prop} {n n' : Block} (hB : ∀ b, b < n → B' b → B b)
    (hn : n ≤ n') : MemInj.Incr (hide B n) (hide B' n') := by
  intro b b' d h
  obtain ⟨rfl, rfl, hlt, hnb⟩ := hide_eq_some h
  exact hide_some (Nat.lt_of_lt_of_le hlt hn) (fun h' => hnb (hB _ hlt h'))

/-! ## Clean values, memvals and memories -/

/-- `v` is not a pointer into `B` nor beyond `n`. -/
def ValOk (B : Block → Prop) (n : Block) (v : Val) : Prop := Val.Inject (hide B n) v v

/-- Every value of the list is `ValOk`. -/
def ValsOk (B : Block → Prop) (n : Block) (vs : List Val) : Prop := ∀ v ∈ vs, ValOk B n v

/-- A memval holds no fragment of a pointer into `B` or beyond `n`. -/
def MvOk (B : Block → Prop) (n : Block) (c : Memval) : Prop := Memval.Inject (hide B n) c c

/-- The cell at offset `ofs` of block `b`. -/
def cell (m : Mem) (b : Block) (ofs : Int) : Memval := ZMap.get ofs (PMap.get b m.memContents)

/-- No cell of any block of `m` holds a pointer into `B` or beyond `m.nextblock`. -/
def MemOk (B : Block → Prop) (m : Mem) : Prop := ∀ b ofs, MvOk B m.nextblock (cell m b ofs)

theorem valOk_iff {B : Block → Prop} {n : Block} {v : Val} :
    ValOk B n v ↔ ∀ b o, v = .Vptr b o → b < n ∧ ¬ B b := by
  constructor
  · intro h b o he
    subst he
    cases h with
    | ptr _ _ _ _ _ hm _ =>
        obtain ⟨_, _, hlt, hnb⟩ := hide_eq_some hm
        exact ⟨hlt, hnb⟩
  · intro h
    cases v with
    | Vundef => exact .undef _
    | Vint i => exact .int i
    | Vlong i => exact .long i
    | Vfloat x => exact .float x
    | Vsingle x => exact .single x
    | Vptr b o =>
        obtain ⟨hlt, hnb⟩ := h b o rfl
        exact .ptr b o b o 0 (hide_some hlt hnb) (ptrofs_add_repr_zero o).symm

theorem valOk_ptr {B : Block → Prop} {n b : Block} {o : Ptrofs} :
    ValOk B n (.Vptr b o) ↔ b < n ∧ ¬ B b :=
  ⟨fun h => valOk_iff.1 h b o rfl, fun h => valOk_iff.2 fun _ _ he => by cases he; exact h⟩

theorem valOk_of_nonptr {B : Block → Prop} {n : Block} {v : Val}
    (h : ∀ b o, v ≠ .Vptr b o) : ValOk B n v := Val.inject_of_eq_nonptr _ h

@[simp] theorem valOk_undef {B : Block → Prop} {n : Block} : ValOk B n .Vundef := .undef _
@[simp] theorem valOk_int {B : Block → Prop} {n : Block} {i : I32} : ValOk B n (.Vint i) :=
  .int i
@[simp] theorem valOk_long {B : Block → Prop} {n : Block} {i : I64} : ValOk B n (.Vlong i) :=
  .long i
@[simp] theorem valOk_float {B : Block → Prop} {n : Block} {x : CFloat} :
    ValOk B n (.Vfloat x) := .float x
@[simp] theorem valOk_single {B : Block → Prop} {n : Block} {x : CFloat32} :
    ValOk B n (.Vsingle x) := .single x

theorem valOk_vptrofs {B : Block → Prop} {n : Block} (o : Ptrofs) :
    ValOk B n (Val.Vptrofs o) := by
  unfold Val.Vptrofs; split <;> simp

theorem valOk_mono {B B' : Block → Prop} {n n' : Block} (hB : ∀ b, B' b → B b)
    (hn : n ≤ n') {v : Val} (h : ValOk B n v) : ValOk B' n' v :=
  Val.inject_incr (hide_incr hB hn) h

theorem valOk_mono' {B B' : Block → Prop} {n n' : Block} (hB : ∀ b, b < n → B' b → B b)
    (hn : n ≤ n') {v : Val} (h : ValOk B n v) : ValOk B' n' v :=
  Val.inject_incr (hide_incr' hB hn) h

theorem valsOk_mono' {B B' : Block → Prop} {n n' : Block} (hB : ∀ b, b < n → B' b → B b)
    (hn : n ≤ n') {vs : List Val} (h : ValsOk B n vs) : ValsOk B' n' vs :=
  fun v hv => valOk_mono' hB hn (h v hv)

theorem valsOk_mono {B B' : Block → Prop} {n n' : Block} (hB : ∀ b, B' b → B b)
    (hn : n ≤ n') {vs : List Val} (h : ValsOk B n vs) : ValsOk B' n' vs :=
  fun v hv => valOk_mono hB hn (h v hv)

theorem mvOk_mono {B B' : Block → Prop} {n n' : Block} (hB : ∀ b, B' b → B b)
    (hn : n ≤ n') {c : Memval} (h : MvOk B n c) : MvOk B' n' c :=
  Memval.inject_incr (hide_incr hB hn) h

theorem memOk_mono {B B' : Block → Prop} {m : Mem} (hB : ∀ b, B' b → B b) (h : MemOk B m) :
    MemOk B' m := fun b ofs => mvOk_mono hB (Nat.le_refl _) (h b ofs)

theorem memOk_mono' {B B' : Block → Prop} {m : Mem} (hB : ∀ b, b < m.nextblock → B' b → B b)
    (h : MemOk B m) : MemOk B' m :=
  fun b ofs => Memval.inject_incr (hide_incr' hB (Nat.le_refl _)) (h b ofs)

@[simp] theorem mvOk_undef {B : Block → Prop} {n : Block} : MvOk B n .Undef := .undef _
@[simp] theorem mvOk_byte {B : Block → Prop} {n : Block} {x : CompCert.Byte} :
    MvOk B n (.Byte x) := .byte x

theorem mvOk_fragment {B : Block → Prop} {n : Block} {v : Val} {q : Quantity} {k : Nat} :
    MvOk B n (.Fragment v q k) ↔ ValOk B n v := by
  constructor
  · intro h; cases h with | fragment _ _ hv => exact hv
  · intro h; exact .fragment q k h

/-- A list of memvals all `MvOk` injects into itself. -/
theorem injectList_self {B : Block → Prop} {n : Block} :
    ∀ {l : List Memval}, (∀ c ∈ l, MvOk B n c) → Memval.InjectList (hide B n) l l
  | [], _ => .nil
  | c :: _, h => .cons (h c List.mem_cons_self)
      (injectList_self fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

theorem mvOk_of_injectList_self {f : MemInj} :
    ∀ {l : List Memval}, Memval.InjectList f l l → ∀ c ∈ l, Memval.Inject f c c
  | [], _, _, hc => by cases hc
  | _ :: _, .cons h ht, c, hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h
      · exact mvOk_of_injectList_self ht c hc

/-! ## Self-injection -/

theorem zdivides_zero {al : Int} (h : al ≠ 0) : zdivides al 0 = true := by
  simp [zdivides, h, zmod]

theorem chunk_align_ne_zero (chunk : MemoryChunk) : chunk.align ≠ 0 := by
  cases chunk <;> decide

/-- A `MemOk` memory injects into itself through `hide B m.nextblock`. -/
theorem selfInject {B : Block → Prop} {m : Mem} (hok : MemOk B m) :
    Mem.Inject (hide B m.nextblock) m m where
  core := {
    perm := by
      intro b₁ b₂ d ofs k p hm hp
      obtain ⟨rfl, rfl, _, _⟩ := hide_eq_some hm
      simpa using hp
    align := by
      intro b₁ b₂ d chunk ofs p hm _
      obtain ⟨rfl, rfl, _, _⟩ := hide_eq_some hm
      exact zdivides_zero (chunk_align_ne_zero chunk)
    memval := by
      intro b₁ ofs b₂ d hm _
      obtain ⟨rfl, rfl, _, _⟩ := hide_eq_some hm
      simp only [Int.add_zero]
      exact hok b₂ ofs }
  freeblocks := by
    intro b hb
    apply hide_none
    left
    simpa [Mem.validBlock] using hb
  mappedblocks := by
    intro b b' d hm
    obtain ⟨rfl, rfl, hlt, _⟩ := hide_eq_some hm
    simpa [Mem.validBlock] using hlt
  noOverlap := by
    intro b₁ b₁' d₁ b₂ b₂' d₂ _ _ hne hm₁ hm₂ _ _
    obtain ⟨rfl, rfl, _, _⟩ := hide_eq_some hm₁
    obtain ⟨rfl, rfl, _, _⟩ := hide_eq_some hm₂
    exact .inl hne
  representable := by
    intro b b' d ofs hm _
    obtain ⟨rfl, rfl, _, _⟩ := hide_eq_some hm
    have := ptrofs_unsigned_range ofs
    refine ⟨Int.le_refl _, ?_, ?_⟩ <;> omega
  permInv := by
    intro b₁ ofs b₂ d k p hm hp
    obtain ⟨rfl, rfl, _, _⟩ := hide_eq_some hm
    left; simpa using hp

/-! ## Operators of `Cop` -/

section Ops

variable {B : Block → Prop} {m : Mem}

theorem cast_ok (hwf : Mem.Wf m) (hok : MemOk B m) {v r : Val} {ty ty' : CType}
    (hs : semCast v ty ty' m = some r) (hv : ValOk B m.nextblock v) :
    ValOk B m.nextblock r := by
  obtain ⟨tr, htr, hinj⟩ := semCast_inject hwf (selfInject hok) hs hv
  rw [hs] at htr; cases htr; exact hinj

theorem unop_ok (hwf : Mem.Wf m) (hok : MemOk B m) {op : UnaryOperation} {v r : Val}
    {ty : CType} (hs : semUnaryOperation op v ty m = some r) (hv : ValOk B m.nextblock v) :
    ValOk B m.nextblock r := by
  obtain ⟨tr, htr, hinj⟩ := semUnaryOperation_inject hwf (selfInject hok) hs hv
  rw [hs] at htr; cases htr; exact hinj

theorem binop_ok (hwf : Mem.Wf m) (hok : MemOk B m) {cenv : CompositeEnv}
    {op : BinaryOperation} {v₁ v₂ r : Val} {ty₁ ty₂ : CType}
    (hs : semBinaryOperation cenv op v₁ ty₁ v₂ ty₂ m = some r)
    (hv₁ : ValOk B m.nextblock v₁) (hv₂ : ValOk B m.nextblock v₂) :
    ValOk B m.nextblock r := by
  obtain ⟨tr, htr, hinj⟩ := semBinaryOperation_inject_full hwf (selfInject hok) hs hv₁ hv₂
  rw [hs] at htr; cases htr; exact hinj

theorem incrdecr_ok (hwf : Mem.Wf m) (hok : MemOk B m) {cenv : CompositeEnv}
    {id : IncrOrDecr} {v r : Val} {ty : CType}
    (hs : semIncrdecr cenv id v ty m = some r) (hv : ValOk B m.nextblock v) :
    ValOk B m.nextblock r := by
  have hp := pointerBinaryInject_of_inject hwf (selfInject hok)
  cases id with
  | Incr =>
      obtain ⟨tr, htr, hinj⟩ := hp.add _ _ _ _ _ _ _ _ hs hv (.int _)
      simp only [semIncrdecr] at hs
      rw [hs] at htr; cases htr; exact hinj
  | Decr =>
      obtain ⟨tr, htr, hinj⟩ := hp.sub _ _ _ _ _ _ _ _ hs hv (.int _)
      simp only [semIncrdecr] at hs
      rw [hs] at htr; cases htr; exact hinj

end Ops

/-! ## Loads -/

theorem getN_ok {B : Block → Prop} {m : Mem} (hok : MemOk B m) (b : Block) :
    ∀ (k : Nat) (ofs : Int), ∀ c ∈ Mem.getN k ofs (PMap.get b m.memContents),
      MvOk B m.nextblock c
  | 0, _, c, hc => by cases hc
  | k + 1, ofs, c, hc => by
      simp only [Mem.getN] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hok b ofs
      · exact getN_ok hok b k (ofs + 1) c hc

theorem load_ok {B : Block → Prop} {m : Mem} (hok : MemOk B m) {chunk : MemoryChunk}
    {b : Block} {ofs : Int} {v : Val} (hl : Mem.load chunk m b ofs = some v) :
    ValOk B m.nextblock v := by
  unfold Mem.load at hl
  split at hl
  · cases hl
    exact Memval.decodeVal_inject (injectList_self (getN_ok hok b _ ofs)) chunk
  · cases hl

theorem loadv_ok {B : Block → Prop} {m : Mem} (hok : MemOk B m) {chunk : MemoryChunk}
    {a v : Val} (hl : Mem.loadv chunk m a = some v) : ValOk B m.nextblock v := by
  cases a <;> simp only [Mem.loadv] at hl <;> first | cases hl | exact load_ok hok hl

theorem loadbytes_ok {B : Block → Prop} {m : Mem} (hok : MemOk B m) {b : Block}
    {ofs sz : Int} {bytes : List Memval} (hl : Mem.loadbytes m b ofs sz = some bytes) :
    ∀ c ∈ bytes, MvOk B m.nextblock c := by
  unfold Mem.loadbytes at hl
  split at hl
  · cases hl; exact getN_ok hok b _ ofs
  · cases hl

/-! ## Preservation of `MemOk` -/

theorem setN_ok {B : Block → Prop} {n : Block} {l : List Memval} {p : Int} {c : ZMap Memval}
    (hl : ∀ x ∈ l, MvOk B n x) (hc : ∀ q, MvOk B n (ZMap.get q c)) :
    ∀ q, MvOk B n (ZMap.get q (Mem.setN l p c)) := by
  intro q
  rcases get_setN_mem l p q c with h | h
  · exact hl _ h
  · rw [h]; exact hc q

theorem store_memOk {B : Block → Prop} {m m' : Mem} {chunk : MemoryChunk} {b : Block}
    {ofs : Int} {v : Val} (hs : Mem.store chunk m b ofs v = some m') (hok : MemOk B m)
    (hv : ValOk B m.nextblock v) : MemOk B m' := by
  unfold Mem.store at hs
  split at hs
  · cases hs
    intro b' q
    show MvOk B m.nextblock (ZMap.get q (PMap.get b' (PMap.set b _ m.memContents)))
    rcases pmap_get_set_cases b' b
        (Mem.setN (encodeVal chunk v) ofs (PMap.get b m.memContents)) m.memContents with h | h
    · rw [h]
      exact setN_ok (mvOk_of_injectList_self (Memval.encodeVal_inject chunk hv))
        (hok b) q
    · rw [h]; exact hok b' q
  · cases hs

theorem storebytes_memOk {B : Block → Prop} {m m' : Mem} {b : Block} {ofs : Int}
    {bytes : List Memval} (hs : Mem.storebytes m b ofs bytes = some m') (hok : MemOk B m)
    (hb : ∀ c ∈ bytes, MvOk B m.nextblock c) : MemOk B m' := by
  unfold Mem.storebytes at hs
  split at hs
  · cases hs
    intro b' q
    show MvOk B m.nextblock (ZMap.get q (PMap.get b' (PMap.set b _ m.memContents)))
    rcases pmap_get_set_cases b' b
        (Mem.setN bytes ofs (PMap.get b m.memContents)) m.memContents with h | h
    · rw [h]; exact setN_ok hb (hok b) q
    · rw [h]; exact hok b' q
  · cases hs

theorem free_memOk {B : Block → Prop} {m m' : Mem} {b : Block} {lo hi : Int}
    (hf : Mem.free m b lo hi = some m') (hok : MemOk B m) : MemOk B m' := by
  intro b' q
  rw [Mem.nextblock_free hf]
  simp only [cell, Mem.memContents_free hf]
  exact hok b' q

theorem freeList_memOk {B : Block → Prop} :
    ∀ {l : List (Block × Int × Int)} {m m' : Mem}, Mem.freeList m l = some m' →
      MemOk B m → MemOk B m'
  | [], m, m', h, hok => by cases h; exact hok
  | (b, lo, hi) :: l, m, m', h, hok => by
      simp only [Mem.freeList] at h
      split at h
      · cases h
      · rename_i m₁ hf
        exact freeList_memOk h (free_memOk hf hok)

/-- After an allocation, `MemOk` holds for every protected set `B'` that adds only blocks
not below the old `nextblock` (the new block, typically). -/
theorem alloc_memOk {B B' : Block → Prop} {m : Mem} (lo hi : Int) (hok : MemOk B m)
    (hB : ∀ b, B' b → B b ∨ m.nextblock ≤ b) : MemOk B' (Mem.alloc m lo hi).1 := by
  have hinc : MemInj.Incr (hide B m.nextblock) (hide B' (Mem.alloc m lo hi).1.nextblock) := by
    intro b b' d h
    obtain ⟨rfl, rfl, hlt, hnb⟩ := hide_eq_some h
    refine hide_some (Nat.lt_succ_of_lt hlt) ?_
    intro hB'
    rcases hB _ hB' with h | h
    · exact hnb h
    · exact absurd hlt (Nat.not_lt.mpr h)
  intro b q
  show MvOk B' _ (ZMap.get q (PMap.get b (PMap.set m.nextblock _ m.memContents)))
  rcases pmap_get_set_cases b m.nextblock (ZMap.init Memval.Undef) m.memContents with h | h
  · rw [h, zmap_get_init]; exact .undef _
  · rw [h]; exact Memval.inject_incr hinc (hok b q)

/-! ## Unchanged blocks -/

/-- An operation that keeps the contents and permissions of every block satisfying `P`
leaves `P` unchanged. -/
theorem unchangedOn_of_get {P : Block → Prop} {m m' : Mem} (hn : m.nextblock ≤ m'.nextblock)
    (h : ∀ b, P b → PMap.get b m'.memContents = PMap.get b m.memContents ∧
      PMap.get b m'.memAccess = PMap.get b m.memAccess) :
    Mem.UnchangedOn (fun b _ => P b) m m' where
  nextblock := hn
  perm := by
    intro b ofs k p hP _
    simp only [Mem.perm, (h b hP).2]
  contents := by
    intro b ofs hP _ _
    rw [(h b hP).1]

theorem store_unchanged {P : Block → Prop} {m m' : Mem} {chunk : MemoryChunk} {b : Block}
    {ofs : Int} {v : Val} (hs : Mem.store chunk m b ofs v = some m') (hP : ¬ P b) :
    Mem.UnchangedOn (fun b _ => P b) m m' := by
  have hn := Mem.nextblock_store hs
  apply unchangedOn_of_get (Nat.le_of_eq hn.symm)
  intro b' hb'
  have hne : b' ≠ b := fun h => hP (h ▸ hb')
  unfold Mem.store at hs
  split at hs
  · cases hs; exact ⟨pmap_get_set_ne hne _ _, rfl⟩
  · cases hs

theorem storebytes_unchanged {P : Block → Prop} {m m' : Mem} {b : Block} {ofs : Int}
    {bytes : List Memval} (hs : Mem.storebytes m b ofs bytes = some m') (hP : ¬ P b) :
    Mem.UnchangedOn (fun b _ => P b) m m' := by
  have hn := Mem.nextblock_storebytes hs
  apply unchangedOn_of_get (Nat.le_of_eq hn.symm)
  intro b' hb'
  have hne : b' ≠ b := fun h => hP (h ▸ hb')
  unfold Mem.storebytes at hs
  split at hs
  · cases hs; exact ⟨pmap_get_set_ne hne _ _, rfl⟩
  · cases hs

theorem free_unchanged {P : Block → Prop} {m m' : Mem} {b : Block} {lo hi : Int}
    (hf : Mem.free m b lo hi = some m') (hP : ¬ P b) :
    Mem.UnchangedOn (fun b _ => P b) m m' := by
  have hn := Mem.nextblock_free hf
  apply unchangedOn_of_get (Nat.le_of_eq hn.symm)
  intro b' hb'
  have hne : b' ≠ b := fun h => hP (h ▸ hb')
  rw [Mem.free_result hf]
  exact ⟨rfl, pmap_get_set_ne hne _ _⟩

theorem freeList_unchanged {P : Block → Prop} :
    ∀ {l : List (Block × Int × Int)} {m m' : Mem}, Mem.freeList m l = some m' →
      (∀ x ∈ l, ¬ P x.1) → Mem.UnchangedOn (fun b _ => P b) m m'
  | [], m, m', h, _ => by cases h; exact Mem.unchangedOn_refl _ _
  | (b, lo, hi) :: l, m, m', h, hl => by
      simp only [Mem.freeList] at h
      split at h
      · cases h
      · rename_i m₁ hf
        exact Mem.unchangedOn_trans (free_unchanged hf (hl _ List.mem_cons_self))
          (freeList_unchanged h fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem alloc_unchanged {P : Block → Prop} (m : Mem) (lo hi : Int)
    (hP : ¬ P m.nextblock) : Mem.UnchangedOn (fun b _ => P b) m (Mem.alloc m lo hi).1 := by
  apply unchangedOn_of_get (by simp)
  intro b hb
  have hne : b ≠ m.nextblock := fun h => hP (h ▸ hb)
  exact ⟨pmap_get_set_ne hne _ _, pmap_get_set_ne hne _ _⟩

theorem freeList_nextblock :
    ∀ {l : List (Block × Int × Int)} {m m' : Mem}, Mem.freeList m l = some m' →
      m'.nextblock = m.nextblock
  | [], m, m', h => by cases h; rfl
  | (b, lo, hi) :: l, m, m', h => by
      simp only [Mem.freeList] at h
      split at h
      · cases h
      · rename_i m₁ hf
        rw [freeList_nextblock h, Mem.nextblock_free hf]

theorem freeList_wf :
    ∀ {l : List (Block × Int × Int)} {m m' : Mem}, Mem.freeList m l = some m' →
      Mem.Wf m → Mem.Wf m'
  | [], m, m', h, hwf => by cases h; exact hwf
  | (b, lo, hi) :: l, m, m', h, hwf => by
      simp only [Mem.freeList] at h
      split at h
      · cases h
      · rename_i m₁ hf
        refine freeList_wf h ?_
        by_cases hb : 1 ≤ b
        · exact Mem.wf_free hwf hb hf
        · have h0 : b = 0 := Nat.le_zero.mp (Nat.not_lt.mp hb)
          subst h0
          rw [Mem.free_result hf]
          have : Mem.uncheckedFree m 0 lo hi = m := by
            cases m with
            | mk c a nb =>
                cases a with
                | mk d t =>
                    simp only [Mem.uncheckedFree, PMap.set]
                    congr 2
                    rw [PTree.set.eq_def]; simp
          rw [this]; exact hwf

end LocalStore
end CsemDirect
end SafeCompCert
