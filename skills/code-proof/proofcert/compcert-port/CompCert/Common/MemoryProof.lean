/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Memory.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Memory.v`, verbatim:

(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*          Sandrine Blazy, ENSIIE and INRIA Paris-Rocquencourt        *)
(*          with contributions from Andrew Appel, Rob Dockins,         *)
(*          and Gordon Stewart (Princeton University)                  *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the GNU Lesser General Public License as        *)
(*  published by the Free Software Foundation, either version 2.1 of   *)
(*  the License, or  (at your option) any later version.               *)
(*  This file is also distributed under the terms of the               *)
(*  INRIA Non-Commercial License Agreement.                            *)
(*                                                                     *)
(* *********************************************************************)

MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file was translated from Coq into Lean 4
and modified (adapted to Lean 4, with definitions and proofs added or changed for the port) for
the CompCert port of the development repository of this package; changes made
from 2026-09-26 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Lib.MapsProof
import CompCert.Common.Memory
import CompCert.Common.ValuesProof

/-!
# Relational theory of memory

This is the proof-oriented counterpart of `Memory.lean`.  It introduces the
relations used by compiler-correctness proofs without changing the executable
memory representation.

Unlike Coq's `mem`, the Lean `Mem` deliberately omits proof fields.  In
particular, an arbitrary inhabitant may grant permissions to a block beyond
`nextblock`.  Places where CompCert silently derives block validity from a
permission therefore take validity explicitly below.
-/

namespace CompCert

namespace Memval

/-- Byte-level lifting of a memory injection (`memval_inject` in CompCert). -/
inductive Inject (f : MemInj) : Memval → Memval → Prop where
  | byte (b : CompCert.Byte) : Inject f (.Byte b) (.Byte b)
  | fragment {v v' : Val} (q : Quantity) (n : Nat) :
      Val.Inject f v v' → Inject f (.Fragment v q n) (.Fragment v' q n)
  | undef (mv : Memval) : Inject f .Undef mv

inductive InjectList (f : MemInj) : List Memval → List Memval → Prop where
  | nil : InjectList f [] []
  | cons {mv mv' : Memval} {mvl mvl' : List Memval} :
      Inject f mv mv' → InjectList f mvl mvl' →
      InjectList f (mv :: mvl) (mv' :: mvl')

theorem inject_incr {f g : MemInj} {mv mv' : Memval}
    (hfg : MemInj.Incr f g) (h : Inject f mv mv') : Inject g mv mv' := by
  cases h with
  | byte b => exact .byte b
  | fragment q n hv => exact .fragment q n (Val.inject_incr hfg hv)
  | undef _ => exact Inject.undef _

theorem injectList_incr {f g : MemInj} {mvl mvl' : List Memval}
    (hfg : MemInj.Incr f g) (h : InjectList f mvl mvl') : InjectList g mvl mvl' := by
  induction h with
  | nil => exact .nil
  | cons hmv _ ih => exact .cons (inject_incr hfg hmv) ih

theorem projBytes_inject {f : MemInj} {mvl mvl' : List Memval}
    (h : InjectList f mvl mvl') :
    ∀ bytes, projBytes mvl = some bytes → projBytes mvl' = some bytes := by
  induction h with
  | nil => simp [projBytes]
  | @cons mv mv' l l' hmv ht ih =>
      cases hmv with
      | byte b =>
          intro bytes hp
          simp only [projBytes] at hp ⊢
          cases he : projBytes l with
          | none => simp [he] at hp
          | some bs =>
              have he' := ih bs he
              simp [he] at hp
              subst bytes
              simp [he']
      | fragment q n hv => simp [projBytes]
      | undef mv => simp [projBytes]

theorem checkValue_inject {f : MemInj} {mvl mvl' : List Memval}
    (h : InjectList f mvl mvl') : ∀ v v' q n,
    checkValue n v q mvl = true → Val.Inject f v v' → v ≠ .Vundef →
    checkValue n v' q mvl' = true := by
  induction h with
  | nil =>
      intro v v' q n hc _ _
      cases n <;> simp [checkValue] at hc ⊢
  | @cons mv mv' l l' hmv ht ih =>
      intro v v' q n hc hv hdef
      cases n with
      | zero => simp [checkValue] at hc
      | succ n =>
          cases hmv with
          | byte b => simp [checkValue] at hc
          | undef x => simp [checkValue] at hc
          | @fragment x x' q' i hx =>
              simp only [checkValue, Bool.and_eq_true] at hc ⊢
              rcases hc with ⟨⟨⟨heq, hq⟩, hi⟩, htail⟩
              have hxv : v = x := Val.eq_eq_true heq
              subst x
              have hv' : v' = x' := Val.inject_right_unique hv hx hdef
              subst x'
              exact ⟨⟨⟨Val.eq_self v', hq⟩, hi⟩, ih v v' q n htail hv hdef⟩

theorem projValue_inject {f : MemInj} {mvl mvl' : List Memval}
    (h : InjectList f mvl mvl') (q : Quantity) :
    Val.Inject f (projValue q mvl) (projValue q mvl') := by
  cases h with
  | nil => simp [projValue]; exact .undef _
  | @cons mv mv' l l' hmv ht =>
      cases hmv with
      | byte b => simp [projValue]; exact .undef _
      | undef x => simp [projValue]; exact .undef _
      | @fragment v v' q' i hv =>
          simp only [projValue]
          by_cases hc : checkValue q.sizeNat v q (.Fragment v q' i :: l) = true
          · by_cases hd : v = .Vundef
            · subst v
              simp only [ite_self]
              exact .undef _
            · have hc' := checkValue_inject
                (InjectList.cons (Inject.fragment q' i hv) ht)
                v v' q q.sizeNat hc hv hd
              rw [hc, hc']
              exact hv
          · have hc0 : checkValue q.sizeNat v q (.Fragment v q' i :: l) = false := by
              cases he : checkValue q.sizeNat v q (.Fragment v q' i :: l)
              · rfl
              · exact absurd he hc
            rw [hc0]
            exact .undef _

theorem checkValue_eq_false_of_undef_mem (n : Nat) (v : Val) (q : Quantity)
    (mvl : List Memval) (hmem : .Undef ∈ mvl) : checkValue n v q mvl = false := by
  induction n generalizing mvl with
  | zero =>
      cases mvl with
      | nil => contradiction
      | cons mv l => cases mv <;> rfl
  | succ n ih =>
      cases mvl with
      | nil => rfl
      | cons mv l =>
          cases mv with
          | Undef => rfl
          | Byte b => rfl
          | Fragment x q' i =>
              have hm : .Undef ∈ l := by simpa using hmem
              simp only [checkValue]
              rw [ih l hm]
              simp

theorem projValue_eq_undef_of_mem (q : Quantity) (mvl : List Memval)
    (hmem : .Undef ∈ mvl) : projValue q mvl = .Vundef := by
  unfold projValue
  cases mvl with
  | nil => contradiction
  | cons mv l =>
      cases mv with
      | Undef => rfl
      | Byte b => rfl
      | Fragment v q' i =>
          simp [
            checkValue_eq_false_of_undef_mem q.sizeNat v q (.Fragment v q' i :: l) hmem]

theorem undef_mem_of_projBytes {f : MemInj} {mvl mvl' : List Memval}
    (h : InjectList f mvl mvl')
    (hs : projBytes mvl = none) (ht : projBytes mvl' ≠ none) : .Undef ∈ mvl := by
  induction h with
  | nil => simp [projBytes] at hs
  | @cons mv mv' l l' hmv rel ih =>
      cases hmv with
      | undef x => exact List.mem_cons_self
      | fragment q n hv =>
          simp [projBytes] at ht
      | byte b =>
          simp only [projBytes] at hs ht
          cases hsl : projBytes l with
          | some bs => simp [hsl] at hs
          | none =>
              have htl : projBytes l' ≠ none := by
                intro he
                simp [he] at ht
              exact List.mem_cons_of_mem _ (ih hsl htl)

theorem decodeVal_inject {f : MemInj} {mvl mvl' : List Memval}
    (h : InjectList f mvl mvl') (chunk : MemoryChunk) :
    Val.Inject f (decodeVal chunk mvl) (decodeVal chunk mvl') := by
  unfold decodeVal
  cases hs : projBytes mvl with
  | some bytes =>
      have ht := projBytes_inject h bytes hs
      rw [ht]
      simp only
      cases chunk <;> simp only
      case Mbool =>
        by_cases hb : Val.isBool (.Vint (Wrd.zeroExt 8 (Wrd.repr 32 (decodeInt bytes))))
        · simp [Val.normBool, hb]; exact .int _
        · simp [Val.normBool, hb]; exact .undef _
      all_goals constructor
  | none =>
      cases ht : projBytes mvl' with
      | some bytes =>
          have hmem := undef_mem_of_projBytes h hs (by simp [ht])
          have hp32 := projValue_eq_undef_of_mem .Q32 mvl hmem
          have hp64 := projValue_eq_undef_of_mem .Q64 mvl hmem
          cases chunk <;> simp [hp32, hp64, Val.loadResult] <;> exact .undef _
      | none =>
          have hp32 := projValue_inject h .Q32
          have hp64 := projValue_inject h .Q64
          cases chunk <;> simp only
          all_goals first
            | exact .undef _
            | exact Val.loadResult_inject _ hp32
            | exact Val.loadResult_inject _ hp64

end Memval

namespace Mem

/-- A predicate on byte locations. -/
abbrev LocPred := Block → Int → Prop

/-- Identity mapping below `thr`, and no mapping above it. -/
def flatInj (thr : Block) : MemInj := fun b =>
  if b < thr then some (b, 0) else none

@[simp] theorem flatInj_mapped {thr b : Block} (h : b < thr) :
    flatInj thr b = some (b, 0) := by simp [flatInj, h]

@[simp] theorem flatInj_unmapped {thr b : Block} (h : ¬ b < thr) :
    flatInj thr b = none := by simp [flatInj, h]

theorem flatInj_incr {thr thr' : Block} (h : thr ≤ thr') :
    MemInj.Incr (flatInj thr) (flatInj thr') := by
  intro b b' delta hm
  simp only [flatInj] at hm ⊢
  split at hm
  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    simp [Nat.lt_of_lt_of_le hb h]
  · contradiction

/-- Locations in source blocks that are not mapped by `f`. -/
def LocUnmapped (f : MemInj) : LocPred := fun b _ => MemInj.Unmapped f b

/-- Locations in source blocks that are mapped by `f`. -/
def LocMapped (f : MemInj) : LocPred := fun b _ => MemInj.Mapped f b

/-- Target locations which cannot be reached from any readable source
location.  This is `Events.v`'s `loc_out_of_reach`. -/
def LocOutOfReach (f : MemInj) (m : Mem) : LocPred := fun b ofs =>
  ∀ b₀ delta, f b₀ = some (b, delta) →
    Mem.perm m b₀ (ofs - delta) .Max .Nonempty = false

/-- Newly introduced mappings relate blocks that were fresh on both sides. -/
def InjectSeparated (f f' : MemInj) (m₁ m₂ : Mem) : Prop :=
  ∀ b₁ b₂ delta,
    f b₁ = none → f' b₁ = some (b₂, delta) →
    Mem.validBlock m₁ b₁ = false ∧ Mem.validBlock m₂ b₂ = false

/-- The byte ranges of two distinct mapped source blocks do not overlap. -/
def NoOverlap (f : MemInj) (m : Mem) : Prop :=
  ∀ b₁ b₁' delta₁ b₂ b₂' delta₂ ofs₁ ofs₂,
    b₁ ≠ b₂ →
    f b₁ = some (b₁', delta₁) →
    f b₂ = some (b₂', delta₂) →
    Mem.perm m b₁ ofs₁ .Max .Nonempty = true →
    Mem.perm m b₂ ofs₂ .Max .Nonempty = true →
    b₁' ≠ b₂' ∨ ofs₁ + delta₁ ≠ ofs₂ + delta₂

theorem flatInj_noOverlap (thr : Block) (m : Mem) : NoOverlap (flatInj thr) m := by
  intro b₁ b₁' delta₁ b₂ b₂' delta₂ ofs₁ ofs₂ hne hm₁ hm₂ _ _
  simp only [flatInj] at hm₁ hm₂
  split at hm₁ <;> try contradiction
  split at hm₂ <;> try contradiction
  simp only [Option.some.injEq, Prod.mk.injEq] at hm₁ hm₂
  rcases hm₁ with ⟨rfl, rfl⟩
  rcases hm₂ with ⟨rfl, rfl⟩
  exact Or.inl hne

/-- The three local conditions called `mem_inj` in CompCert: permissions,
alignment, and related readable memory contents. -/
structure InjectCore (f : MemInj) (m₁ m₂ : Mem) : Prop where
  perm : ∀ b₁ b₂ delta ofs k p,
    f b₁ = some (b₂, delta) →
    Mem.perm m₁ b₁ ofs k p = true →
    Mem.perm m₂ b₂ (ofs + delta) k p = true
  align : ∀ b₁ b₂ delta (chunk : MemoryChunk) ofs p,
    f b₁ = some (b₂, delta) →
    Mem.rangePerm m₁ b₁ ofs (ofs + chunk.size) .Max p = true →
    zdivides chunk.align delta = true
  memval : ∀ b₁ ofs b₂ delta,
    f b₁ = some (b₂, delta) →
    Mem.perm m₁ b₁ ofs .Cur .Readable = true →
    Memval.Inject f
      (ZMap.get ofs (PMap.get b₁ m₁.memContents))
      (ZMap.get (ofs + delta) (PMap.get b₂ m₂.memContents))

/-- Full CompCert memory injection. -/
structure Inject (f : MemInj) (m₁ m₂ : Mem) : Prop where
  core : InjectCore f m₁ m₂
  freeblocks : ∀ b, Mem.validBlock m₁ b = false → f b = none
  mappedblocks : ∀ b b' delta,
    f b = some (b', delta) → Mem.validBlock m₂ b' = true
  noOverlap : NoOverlap f m₁
  representable : ∀ b b' delta ofs,
    f b = some (b', delta) →
    (Mem.perm m₁ b (Ptrofs.unsigned ofs) .Max .Nonempty = true ∨
      Mem.perm m₁ b (Ptrofs.unsigned ofs - 1) .Max .Nonempty = true) →
    0 ≤ delta ∧
      0 ≤ Ptrofs.unsigned ofs + delta ∧
      Ptrofs.unsigned ofs + delta ≤ Ptrofs.maxUnsigned
  permInv : ∀ b₁ ofs b₂ delta k p,
    f b₁ = some (b₂, delta) →
    Mem.perm m₂ b₂ (ofs + delta) k p = true →
    Mem.perm m₁ b₁ ofs k p = true ∨
      Mem.perm m₁ b₁ ofs .Max .Nonempty = false

theorem validBlock_inject_source {f : MemInj} {m₁ m₂ : Mem}
    (hi : Inject f m₁ m₂) {b₁ b₂ : Block} {delta : Int}
    (hm : f b₁ = some (b₂, delta)) : Mem.validBlock m₁ b₁ = true := by
  cases hv : Mem.validBlock m₁ b₁ with
  | true => rfl
  | false =>
      have hn := hi.freeblocks b₁ hv
      rw [hm] at hn
      contradiction

theorem validBlock_inject_target {f : MemInj} {m₁ m₂ : Mem}
    (hi : Inject f m₁ m₂) {b₁ b₂ : Block} {delta : Int}
    (hm : f b₁ = some (b₂, delta)) : Mem.validBlock m₂ b₂ = true :=
  hi.mappedblocks b₁ b₂ delta hm

theorem perm_inject {f : MemInj} {m₁ m₂ : Mem}
    (hi : Inject f m₁ m₂) {b₁ b₂ : Block} {delta ofs : Int}
    {k : PermKind} {p : Permission}
    (hm : f b₁ = some (b₂, delta))
    (hp : Mem.perm m₁ b₁ ofs k p = true) :
    Mem.perm m₂ b₂ (ofs + delta) k p = true :=
  hi.core.perm b₁ b₂ delta ofs k p hm hp

/-- Pointwise permission injection lifted to an interval. -/
theorem rangePerm_inject {f : MemInj} {m₁ m₂ : Mem}
    (hi : Inject f m₁ m₂) {b₁ b₂ : Block} {delta : Int}
    (hm : f b₁ = some (b₂, delta)) (lo hiOfs : Int)
    (k : PermKind) (p : Permission)
    (hr : Mem.rangePerm m₁ b₁ lo hiOfs k p = true) :
    Mem.rangePerm m₂ b₂ (lo + delta) (hiOfs + delta) k p = true := by
  rw [Mem.rangePerm] at hr ⊢
  split at hr
  · rename_i hlt
    split
    · simp only [Bool.and_eq_true] at hr ⊢
      refine ⟨perm_inject hi hm hr.1, ?_⟩
      simpa only [Int.add_assoc, Int.add_comm, Int.add_left_comm] using
        rangePerm_inject hi hm (lo + 1) hiOfs k p hr.2
    · rename_i hnlt
      omega
  · rename_i hnlt
    split
    · rename_i hlt
      omega
    · rfl
termination_by (hiOfs - lo).toNat
decreasing_by omega

private theorem zdivides_add {p x y : Int}
    (hx : zdivides p x = true) (hy : zdivides p y = true) :
    zdivides p (x + y) = true := by
  simp only [zdivides, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hx hy ⊢
  refine ⟨hx.1, ?_⟩
  have hxmod : x.fmod p = 0 := by simpa [zmod] using hx.2
  have hymod : y.fmod p = 0 := by simpa [zmod] using hy.2
  rw [zmod, Int.add_fmod, hxmod, hymod]
  simp [Int.fmod]

theorem validAccess_inject {f : MemInj} {m₁ m₂ : Mem}
    (hi : Inject f m₁ m₂) {b₁ b₂ : Block} {delta ofs : Int}
    {chunk : MemoryChunk} {p : Permission}
    (hm : f b₁ = some (b₂, delta))
    (hmax : Mem.rangePerm m₁ b₁ ofs (ofs + chunk.size) .Max p = true)
    (ha : Mem.validAccess m₁ chunk b₁ ofs p = true) :
    Mem.validAccess m₂ chunk b₂ (ofs + delta) p = true := by
  simp only [Mem.validAccess, Bool.and_eq_true] at ha ⊢
  constructor
  · have hr := rangePerm_inject hi hm ofs (ofs + chunk.size) .Cur p ha.1
    have heq : ofs + delta + chunk.size = ofs + chunk.size + delta := by omega
    rw [heq]
    exact hr
  · exact zdivides_add ha.2 (hi.core.align b₁ b₂ delta chunk ofs p hm hmax)

theorem unsigned_add_repr_of_inBounds (ofs : Ptrofs) (delta : Int)
    (hdelta : 0 ≤ delta)
    (_hlo : 0 ≤ Ptrofs.unsigned ofs + delta)
    (hhi : Ptrofs.unsigned ofs + delta ≤ Ptrofs.maxUnsigned) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta)) =
      Ptrofs.unsigned ofs + delta := by
  simp only [Ptrofs.unsigned, Wrd.unsigned, Ptrofs.add, Wrd.add, Ptrofs.repr,
    Wrd.repr, BitVec.toNat_add, BitVec.toNat_ofInt]
  have hofs : 0 ≤ (ofs.toNat : Int) := by omega
  have hdlt : delta < ((2 ^ 64 : Nat) : Int) := by
    simp only [Ptrofs.maxUnsigned, Wrd.maxUnsigned, Wrd.modulus, twoPowerNat,
      Ptrofs.unsigned, Wrd.unsigned] at hhi
    omega
  have hdmod : delta % ((2 ^ 64 : Nat) : Int) = delta :=
    Int.emod_eq_of_lt hdelta hdlt
  rw [hdmod]
  have hdeltaCast : (delta.toNat : Int) = delta := Int.toNat_of_nonneg hdelta
  have hsum : ofs.toNat + delta.toNat < 2 ^ 64 := by
    simp only [Ptrofs.maxUnsigned, Wrd.maxUnsigned, Wrd.modulus, twoPowerNat,
      Ptrofs.unsigned, Wrd.unsigned] at hhi
    omega
  rw [Nat.mod_eq_of_lt hsum]
  simp [hdeltaCast]

theorem rangePerm_first {m : Mem} {b : Block} {lo hi : Int}
    {k : PermKind} {p : Permission} (hlt : lo < hi)
    (hr : Mem.rangePerm m b lo hi k p = true) : Mem.perm m b lo k p = true := by
  rw [Mem.rangePerm] at hr
  split at hr
  · simp only [Bool.and_eq_true] at hr
    exact hr.1
  · contradiction

theorem perm_readable_nonempty {m : Mem} {b : Block} {ofs : Int} {k : PermKind}
    (hp : Mem.perm m b ofs k .Readable = true) :
    Mem.perm m b ofs k .Nonempty = true := by
  unfold Mem.perm permOrder' Permission.order Permission.rank at hp ⊢
  cases hacc : PMap.get b m.memAccess ofs k with
  | none => simp [hacc] at hp
  | some p =>
      cases p <;> simp [hacc] at hp ⊢

theorem address_inject {f : MemInj} {m₁ m₂ : Mem}
    (hi : Inject f m₁ m₂) {b₁ b₂ : Block} {delta : Int}
    (ofs : Ptrofs) (hm : f b₁ = some (b₂, delta))
    (hp : Mem.perm m₁ b₁ (Ptrofs.unsigned ofs) .Max .Nonempty = true ∨
      Mem.perm m₁ b₁ (Ptrofs.unsigned ofs - 1) .Max .Nonempty = true) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta)) =
      Ptrofs.unsigned ofs + delta := by
  rcases hi.representable b₁ b₂ delta ofs hm hp with ⟨hd, hlo, hhi⟩
  exact unsigned_add_repr_of_inBounds ofs delta hd hlo hhi

/-- Injection of the byte sequence read from a permitted interval. -/
theorem getN_inject {f : MemInj} {m₁ m₂ : Mem}
    (hi : Inject f m₁ m₂) {b₁ b₂ : Block} {delta : Int}
    (hm : f b₁ = some (b₂, delta)) :
    ∀ (n : Nat) (ofs : Int),
      Mem.rangePerm m₁ b₁ ofs (ofs + (n : Int)) .Cur .Readable = true →
      Memval.InjectList f
        (Mem.getN n ofs (PMap.get b₁ m₁.memContents))
        (Mem.getN n (ofs + delta) (PMap.get b₂ m₂.memContents)) := by
  intro n
  induction n with
  | zero =>
      intro ofs _
      exact .nil
  | succ n ih =>
      intro ofs hr
      rw [Mem.rangePerm] at hr
      split at hr
      · simp only [Bool.and_eq_true] at hr
        simp only [Mem.getN]
        constructor
        · exact hi.core.memval b₁ ofs b₂ delta hm hr.1
        · have htail :
              Mem.rangePerm m₁ b₁ (ofs + 1) ((ofs + 1) + (n : Int))
                .Cur .Readable = true := by
            have heq : (ofs + 1) + (n : Int) = ofs + ((n + 1 : Nat) : Int) := by omega
            rw [heq]
            exact hr.2
          have ht := ih (ofs + 1) htail
          have heq : ofs + 1 + delta = ofs + delta + 1 := by omega
          rw [heq] at ht
          exact ht
      · rename_i hn
        omega

/-- `loadbytes` is preserved by a memory injection. -/
theorem loadbytes_inject {f : MemInj} {m₁ m₂ : Mem}
    (hi : Inject f m₁ m₂) {b₁ b₂ : Block} {delta ofs n : Int}
    {bytes₁ : List Memval} (hm : f b₁ = some (b₂, delta))
    (hl : Mem.loadbytes m₁ b₁ ofs n = some bytes₁) :
    ∃ bytes₂, Mem.loadbytes m₂ b₂ (ofs + delta) n = some bytes₂ ∧
      Memval.InjectList f bytes₁ bytes₂ := by
  unfold Mem.loadbytes at hl ⊢
  split at hl
  · rename_i hr
    cases hl
    have hr' : Mem.rangePerm m₂ b₂ (ofs + delta) (ofs + n + delta)
        .Cur .Readable = true := rangePerm_inject hi hm ofs (ofs + n) .Cur .Readable hr
    have hr'' : Mem.rangePerm m₂ b₂ (ofs + delta) (ofs + delta + n)
        .Cur .Readable = true := by
      have heq : ofs + delta + n = ofs + n + delta := by omega
      rw [heq]
      exact hr'
    rw [if_pos hr'']
    refine ⟨_, rfl, ?_⟩
    by_cases hn : 0 ≤ n
    · have hnat : ((n.toNat : Nat) : Int) = n := by omega
      apply getN_inject hi hm
      simpa [hnat] using hr
    · have hz : n.toNat = 0 := by omega
      simp only [hz, Mem.getN]
      exact .nil
  · contradiction

/-- `load` is preserved by injection.  `hmax` is explicit because the Lean
memory structure erases CompCert's invariant that current permissions imply
maximal permissions. -/
theorem load_inject_of_max {f : MemInj} {m₁ m₂ : Mem}
    (hi : Inject f m₁ m₂) {chunk : MemoryChunk} {b₁ b₂ : Block}
    {delta ofs : Int} {v₁ : Val} (hm : f b₁ = some (b₂, delta))
    (hmax : Mem.rangePerm m₁ b₁ ofs (ofs + chunk.size) .Max .Readable = true)
    (hl : Mem.load chunk m₁ b₁ ofs = some v₁) :
    ∃ v₂, Mem.load chunk m₂ b₂ (ofs + delta) = some v₂ ∧
      Val.Inject f v₁ v₂ := by
  unfold Mem.load at hl ⊢
  split at hl
  · rename_i hva
    cases hl
    have hva' := validAccess_inject hi hm hmax hva
    rw [if_pos hva']
    refine ⟨_, rfl, Memval.decodeVal_inject ?_ chunk⟩
    apply getN_inject hi hm
    simp only [Mem.validAccess, Bool.and_eq_true] at hva
    have hsize : ((sizeChunkNat chunk : Nat) : Int) = chunk.size := by
      cases chunk <;> rfl
    simpa [hsize] using hva.1
  · contradiction

theorem loadv_inject_of_max {f : MemInj} {m₁ m₂ : Mem}
    (hi : Inject f m₁ m₂) {chunk : MemoryChunk} {a₁ a₂ : Val} {v₁ : Val}
    (ha : Val.Inject f a₁ a₂)
    (hmax : ∀ b ofs, a₁ = .Vptr b ofs →
      Mem.rangePerm m₁ b (Ptrofs.unsigned ofs)
        (Ptrofs.unsigned ofs + chunk.size) .Max .Readable = true)
    (hl : Mem.loadv chunk m₁ a₁ = some v₁) :
    ∃ v₂, Mem.loadv chunk m₂ a₂ = some v₂ ∧ Val.Inject f v₁ v₂ := by
  cases ha with
  | int i => simp [Mem.loadv] at hl
  | long i => simp [Mem.loadv] at hl
  | float x => simp [Mem.loadv] at hl
  | single x => simp [Mem.loadv] at hl
  | undef v => simp [Mem.loadv] at hl
  | ptr b₁ ofs₁ b₂ ofs₂ delta hm ho =>
      simp only [Mem.loadv] at hl ⊢
      have hmr := hmax b₁ ofs₁ rfl
      have hsz : 0 < chunk.size := by cases chunk <;> decide
      have hp := rangePerm_first (show Ptrofs.unsigned ofs₁ <
        Ptrofs.unsigned ofs₁ + chunk.size by omega) hmr
      have haddr := address_inject hi ofs₁ hm (Or.inl (perm_readable_nonempty hp))
      rw [ho, haddr]
      exact load_inject_of_max hi hm hmr hl

theorem perm_inject_inv {f : MemInj} {m₁ m₂ : Mem}
    (hi : Inject f m₁ m₂) {b₁ b₂ : Block} {delta ofs : Int}
    {k : PermKind} {p : Permission}
    (hm : f b₁ = some (b₂, delta))
    (hp : Mem.perm m₂ b₂ (ofs + delta) k p = true) :
    Mem.perm m₁ b₁ ofs k p = true ∨
      Mem.perm m₁ b₁ ofs .Max .Nonempty = false :=
  hi.permInv b₁ ofs b₂ delta k p hm hp

/-- Memory is unchanged at locations satisfying `P`.  The explicit
`validBlock` premise on `contents` replaces CompCert's erased `mem` invariant
that readable locations always belong to valid blocks. -/
structure UnchangedOn (P : LocPred) (mBefore mAfter : Mem) : Prop where
  nextblock : mBefore.nextblock ≤ mAfter.nextblock
  perm : ∀ b ofs k p,
    P b ofs → Mem.validBlock mBefore b = true →
    Mem.perm mBefore b ofs k p = Mem.perm mAfter b ofs k p
  contents : ∀ b ofs,
    P b ofs → Mem.validBlock mBefore b = true →
    Mem.perm mBefore b ofs .Cur .Readable = true →
    ZMap.get ofs (PMap.get b mAfter.memContents) =
      ZMap.get ofs (PMap.get b mBefore.memContents)

theorem unchangedOn_refl (P : LocPred) (m : Mem) : UnchangedOn P m m where
  nextblock := Nat.le_refl _
  perm := by intros; rfl
  contents := by intros; rfl

theorem validBlock_unchangedOn {P : LocPred} {m m' : Mem}
    (hu : UnchangedOn P m m') {b : Block}
    (hb : Mem.validBlock m b = true) : Mem.validBlock m' b = true := by
  simp only [Mem.validBlock, decide_eq_true_eq] at hb ⊢
  exact Nat.lt_of_lt_of_le hb hu.nextblock

theorem perm_unchangedOn {P : LocPred} {m m' : Mem}
    (hu : UnchangedOn P m m') {b : Block} {ofs : Int}
    {k : PermKind} {p : Permission} (hP : P b ofs)
    (hb : Mem.validBlock m b = true)
    (hp : Mem.perm m b ofs k p = true) : Mem.perm m' b ofs k p = true := by
  rw [← hu.perm b ofs k p hP hb]
  exact hp

theorem perm_unchangedOn_inv {P : LocPred} {m m' : Mem}
    (hu : UnchangedOn P m m') {b : Block} {ofs : Int}
    {k : PermKind} {p : Permission} (hP : P b ofs)
    (hb : Mem.validBlock m b = true)
    (hp : Mem.perm m' b ofs k p = true) : Mem.perm m b ofs k p = true := by
  rw [hu.perm b ofs k p hP hb]
  exact hp

private theorem rangePerm_of_imp {m₁ m₂ : Mem} {b : Block}
    (lo hi : Int) (k : PermKind) (p : Permission)
    (hperm : ∀ i, lo ≤ i → i < hi →
      Mem.perm m₁ b i k p = true → Mem.perm m₂ b i k p = true)
    (hr : Mem.rangePerm m₁ b lo hi k p = true) :
    Mem.rangePerm m₂ b lo hi k p = true := by
  rw [Mem.rangePerm] at hr ⊢
  split at hr
  · rename_i hlt
    split
    · simp only [Bool.and_eq_true] at hr ⊢
      refine ⟨hperm lo (by omega) hlt hr.1, ?_⟩
      exact rangePerm_of_imp (lo + 1) hi k p
        (fun i hlo hhi hp => hperm i (by omega) hhi hp) hr.2
    · rename_i hn
      omega
  · rename_i hn
    split
    · rename_i hlt
      omega
    · rfl
termination_by (hi - lo).toNat
decreasing_by omega

theorem rangePerm_unchangedOn {P : LocPred} {m m' : Mem}
    (hu : UnchangedOn P m m') {b : Block} (hb : Mem.validBlock m b = true)
    (lo hi : Int) (k : PermKind) (p : Permission)
    (hP : ∀ i, lo ≤ i → i < hi → P b i) :
    Mem.rangePerm m b lo hi k p = Mem.rangePerm m' b lo hi k p := by
  cases hs : Mem.rangePerm m b lo hi k p <;>
    cases ht : Mem.rangePerm m' b lo hi k p <;> try rfl
  · have hback := rangePerm_of_imp (m₁ := m') (m₂ := m) lo hi k p
        (fun i hlo hhi hp => by
          rw [hu.perm b i k p (hP i hlo hhi) hb]
          exact hp) ht
    simp [hs] at hback
  · have hfwd := rangePerm_of_imp (m₁ := m) (m₂ := m') lo hi k p
        (fun i hlo hhi hp => by
          rw [← hu.perm b i k p (hP i hlo hhi) hb]
          exact hp) hs
    simp [ht] at hfwd

private theorem getN_unchangedOn {P : LocPred} {m m' : Mem}
    (hu : UnchangedOn P m m') {b : Block} (hb : Mem.validBlock m b = true) :
    ∀ (n : Nat) (ofs : Int),
      (∀ i, ofs ≤ i → i < ofs + (n : Int) → P b i) →
      Mem.rangePerm m b ofs (ofs + (n : Int)) .Cur .Readable = true →
      Mem.getN n ofs (PMap.get b m'.memContents) =
        Mem.getN n ofs (PMap.get b m.memContents) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
      intro ofs hP hr
      rw [Mem.rangePerm] at hr
      split at hr
      · simp only [Bool.and_eq_true] at hr
        simp only [Mem.getN]
        congr 1
        · exact hu.contents b ofs (hP ofs (by omega) (by omega)) hb hr.1
        · apply ih (ofs + 1)
          · intro i hlo hhi
            apply hP i <;> omega
          · have heq : ofs + 1 + (n : Int) = ofs + ((n + 1 : Nat) : Int) := by omega
            rw [heq]
            exact hr.2
      · rename_i hn
        omega

theorem load_unchangedOn {P : LocPred} {m m' : Mem}
    (hu : UnchangedOn P m m') {chunk : MemoryChunk} {b : Block} {ofs : Int} {v : Val}
    (hb : Mem.validBlock m b = true)
    (hP : ∀ i, ofs ≤ i → i < ofs + chunk.size → P b i)
    (hl : Mem.load chunk m b ofs = some v) : Mem.load chunk m' b ofs = some v := by
  unfold Mem.load at hl ⊢
  split at hl
  · rename_i hva
    have hrEq := rangePerm_unchangedOn hu hb ofs (ofs + chunk.size) .Cur .Readable hP
    have hva' : Mem.validAccess m' chunk b ofs .Readable = true := by
      simp only [Mem.validAccess, Bool.and_eq_true] at hva ⊢
      rw [← hrEq]
      exact hva
    rw [if_pos hva']
    cases hl
    congr 1
    apply congrArg (decodeVal chunk)
    apply getN_unchangedOn hu hb
    · intro i hlo hhi
      apply hP i hlo
      have hsize : ((sizeChunkNat chunk : Nat) : Int) = chunk.size := by
        cases chunk <;> rfl
      simpa [hsize] using hhi
    · simp only [Mem.validAccess, Bool.and_eq_true] at hva
      have hsize : ((sizeChunkNat chunk : Nat) : Int) = chunk.size := by
        cases chunk <;> rfl
      simpa [hsize] using hva.1
  · contradiction

theorem loadbytes_unchangedOn {P : LocPred} {m m' : Mem}
    (hu : UnchangedOn P m m') {b : Block} {ofs n : Int} {bytes : List Memval}
    (hb : Mem.validBlock m b = true)
    (hP : ∀ i, ofs ≤ i → i < ofs + n → P b i)
    (hl : Mem.loadbytes m b ofs n = some bytes) :
    Mem.loadbytes m' b ofs n = some bytes := by
  unfold Mem.loadbytes at hl ⊢
  split at hl
  · rename_i hr
    have hrEq := rangePerm_unchangedOn hu hb ofs (ofs + n) .Cur .Readable hP
    have hr' : Mem.rangePerm m' b ofs (ofs + n) .Cur .Readable = true := by
      rw [← hrEq]
      exact hr
    rw [if_pos hr']
    cases hl
    congr 1
    by_cases hn : 0 ≤ n
    · apply getN_unchangedOn hu hb
      · intro i hlo hhi
        have hnat : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg hn
        apply hP i hlo
        simpa [hnat] using hhi
      · have hnat : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg hn
        simpa [hnat] using hr
    · have hz : n.toNat = 0 := by omega
      simp [hz, Mem.getN]
  · contradiction

private theorem pmap_get_set_ne {A : Type} {p q : Positive} (h : p ≠ q)
    (v : A) (m : PMap A) : PMap.get p (PMap.set q v m) = PMap.get p m := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_ne h]

private theorem pmap_get_set_same {A : Type} {p : Positive} (hp : 1 ≤ p)
    (v : A) (m : PMap A) : PMap.get p (PMap.set p v m) = v := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_same hp]
  simp

private theorem zIndex_injective : Function.Injective zIndex := by
  intro x y hxy
  unfold zIndex at hxy
  split at hxy <;> rename_i hx0
  · simp only [beq_iff_eq] at hx0
    subst x
    split at hxy <;> rename_i hy0
    · have hy : y = 0 := by simpa only [beq_iff_eq] using hy0
      omega
    · have hyne : y ≠ 0 := by
        intro hy
        subst y
        simp at hy0
      split at hxy <;> rename_i hyp
      · have hycast : (y.toNat : Int) = y := Int.toNat_of_nonneg (by omega)
        have hxyZ := congrArg (fun n : Nat => (n : Int)) hxy
        simp at hxyZ
        omega
      · have hycast : ((-y).toNat : Int) = -y := Int.toNat_of_nonneg (by omega)
        have hxyZ := congrArg (fun n : Nat => (n : Int)) hxy
        simp at hxyZ
        omega
  · have hxne : x ≠ 0 := by
      intro hx
      subst x
      simp at hx0
    split at hxy <;> rename_i hxp
    · have hxcast : (x.toNat : Int) = x := Int.toNat_of_nonneg (by omega)
      split at hxy <;> rename_i hy0
      · have hy : y = 0 := by simpa only [beq_iff_eq] using hy0
        subst y
        have hxyZ := congrArg (fun n : Nat => (n : Int)) hxy
        simp at hxyZ
        omega
      · have hyne : y ≠ 0 := by
          intro hy
          subst y
          simp at hy0
        split at hxy <;> rename_i hyp
        · have hycast : (y.toNat : Int) = y := Int.toNat_of_nonneg (by omega)
          have hxyZ := congrArg (fun n : Nat => (n : Int)) hxy
          simp at hxyZ
          omega
        · have hxyZ := congrArg (fun n : Nat => (n : Int)) hxy
          simp at hxyZ
          omega
    · have hxcast : ((-x).toNat : Int) = -x := Int.toNat_of_nonneg (by omega)
      split at hxy <;> rename_i hy0
      · have hy : y = 0 := by simpa only [beq_iff_eq] using hy0
        subst y
        have hxyZ := congrArg (fun n : Nat => (n : Int)) hxy
        simp at hxyZ
        omega
      · have hyne : y ≠ 0 := by
          intro hy
          subst y
          simp at hy0
        split at hxy <;> rename_i hyp
        · have hxyZ := congrArg (fun n : Nat => (n : Int)) hxy
          simp at hxyZ
          omega
        · have hycast : ((-y).toNat : Int) = -y := Int.toNat_of_nonneg (by omega)
          have hxyZ := congrArg (fun n : Nat => (n : Int)) hxy
          simp at hxyZ
          omega

private theorem zIndex_pos (p : Int) : 1 ≤ zIndex p := by
  unfold zIndex
  split
  · exact Nat.le_refl 1
  · rename_i hp0
    split
    · rename_i hp
      have hpcast : (p.toNat : Int) = p := Int.toNat_of_nonneg (by omega)
      have hn : 1 ≤ p.toNat := by omega
      have hmul : 1 ≤ 2 * p.toNat := by omega
      exact hmul
    · exact Nat.le_add_left 1 (2 * (-p).toNat)

private theorem zmap_get_set_ne {A : Type} {p q : Int} (h : p ≠ q)
    (v : A) (m : ZMap A) : ZMap.get p (ZMap.set q v m) = ZMap.get p m := by
  apply pmap_get_set_ne
  exact fun he => h (zIndex_injective he)

private theorem zmap_get_set_same {A : Type} (p : Int) (v : A) (m : ZMap A) :
    ZMap.get p (ZMap.set p v m) = v := by
  simp only [ZMap.get, ZMap.set, PMap.get, PMap.set]
  rw [PTree.get_set_same (zIndex_pos p)]
  simp

theorem get_setN_outside (vl : List Memval) (p q : Int) (c : ZMap Memval)
    (hout : q < p ∨ p + (vl.length : Int) ≤ q) :
    ZMap.get q (Mem.setN vl p c) = ZMap.get q c := by
  induction vl generalizing p c with
  | nil => rfl
  | cons v vl ih =>
      simp at hout
      simp only [Mem.setN]
      rw [ih]
      · apply zmap_get_set_ne
        omega
      · rcases hout with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)

theorem getN_setN_same (vl : List Memval) (p : Int) (c : ZMap Memval) :
    Mem.getN vl.length p (Mem.setN vl p c) = vl := by
  induction vl generalizing p c with
  | nil => rfl
  | cons v vl ih =>
      simp only [List.length_cons, Mem.setN, Mem.getN]
      congr 1
      · rw [get_setN_outside]
        · exact zmap_get_set_same p v c
        · exact Or.inl (by omega)
      · exact ih (p + 1) (ZMap.set p v c)

theorem getN_setN_outside (written : List Memval) (p : Int) (c : ZMap Memval)
    (n : Nat) (q : Int)
    (hout : q + (n : Int) ≤ p ∨ p + (written.length : Int) ≤ q) :
    Mem.getN n q (Mem.setN written p c) = Mem.getN n q c := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
      simp only [Mem.getN]
      congr 1
      · apply get_setN_outside
        rcases hout with h | h
        · exact Or.inl (by omega)
        · exact Or.inr h
      · apply ih (q + 1)
        rcases hout with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)

@[simp] theorem encodeVal_length (chunk : MemoryChunk) (v : Val) :
    (encodeVal chunk v).length = sizeChunkNat chunk := by
  cases v <;> cases chunk <;>
    simp [encodeVal, injBytes, encodeInt, bytesOfInt, injValue, injValueRec,
      sizeChunkNat, Quantity.sizeNat, MemoryChunk.size, revIfBe, Archi.ptr64]
  all_goals cases Archi.bigEndian <;> rfl

@[simp] theorem nextblock_alloc (m : Mem) (lo hi : Int) :
    (Mem.alloc m lo hi).1.nextblock = m.nextblock + 1 := rfl

@[simp] theorem alloc_result (m : Mem) (lo hi : Int) :
    (Mem.alloc m lo hi).2 = m.nextblock := rfl

theorem valid_new_block_alloc (m : Mem) (lo hi : Int) :
    Mem.validBlock (Mem.alloc m lo hi).1 (Mem.alloc m lo hi).2 = true := by
  simp [Mem.validBlock]

theorem fresh_block_alloc (m : Mem) (lo hi : Int) :
    Mem.validBlock m (Mem.alloc m lo hi).2 = false := by
  simp [Mem.validBlock]

theorem alloc_unchangedOn (P : LocPred) (m : Mem) (lo hi : Int) :
    UnchangedOn P m (Mem.alloc m lo hi).1 where
  nextblock := Nat.le_succ _
  perm := by
    intro b ofs k p _ hb
    have hne : b ≠ m.nextblock := by
      intro he
      subst b
      simp [Mem.validBlock] at hb
    simp only [Mem.alloc, Mem.perm, permOrder']
    rw [pmap_get_set_ne hne]
  contents := by
    intro b ofs _ hb _
    have hne : b ≠ m.nextblock := by
      intro he
      subst b
      simp [Mem.validBlock] at hb
    simp only [Mem.alloc]
    rw [pmap_get_set_ne hne]

theorem nextblock_store {chunk : MemoryChunk} {m m' : Mem} {b : Block}
    {ofs : Int} {v : Val} (hs : Mem.store chunk m b ofs v = some m') :
    m'.nextblock = m.nextblock := by
  unfold Mem.store at hs
  split at hs
  · cases hs; rfl
  · contradiction

theorem nextblock_storebytes {m m' : Mem} {b : Block} {ofs : Int}
    {bytes : List Memval} (hs : Mem.storebytes m b ofs bytes = some m') :
    m'.nextblock = m.nextblock := by
  unfold Mem.storebytes at hs
  split at hs
  · cases hs; rfl
  · contradiction

theorem nextblock_free {m m' : Mem} {b : Block} {lo hi : Int}
    (hf : Mem.free m b lo hi = some m') : m'.nextblock = m.nextblock := by
  unfold Mem.free at hf
  split at hf
  · cases hf; rfl
  · contradiction

theorem nextblock_dropPerm {m m' : Mem} {b : Block} {lo hi : Int}
    {p : Permission} (hd : Mem.dropPerm m b lo hi p = some m') :
    m'.nextblock = m.nextblock := by
  unfold Mem.dropPerm at hd
  split at hd
  · cases hd; rfl
  · contradiction

theorem perm_store {chunk : MemoryChunk} {m m' : Mem} {b b' : Block}
    {ofs ofs' : Int} {v : Val} {k : PermKind} {p : Permission}
    (hs : Mem.store chunk m b ofs v = some m') :
    Mem.perm m' b' ofs' k p = Mem.perm m b' ofs' k p := by
  unfold Mem.store at hs
  split at hs
  · cases hs; rfl
  · contradiction

theorem memContents_store_other {chunk : MemoryChunk} {m m' : Mem} {b b' : Block}
    {ofs : Int} {v : Val} (hs : Mem.store chunk m b ofs v = some m')
    (hne : b' ≠ b) : PMap.get b' m'.memContents = PMap.get b' m.memContents := by
  unfold Mem.store at hs
  split at hs
  · cases hs
    simp only
    rw [pmap_get_set_ne hne]
  · contradiction

theorem rangePerm_store {chunk : MemoryChunk} {m m' : Mem} {b b' : Block}
    {ofs lo hi : Int} {v : Val} {k : PermKind} {p : Permission}
    (hs : Mem.store chunk m b ofs v = some m') :
    Mem.rangePerm m' b' lo hi k p = Mem.rangePerm m b' lo hi k p := by
  cases hnew : Mem.rangePerm m' b' lo hi k p <;>
    cases hold : Mem.rangePerm m b' lo hi k p <;> try rfl
  · have hback := rangePerm_of_imp (m₁ := m) (m₂ := m') lo hi k p
        (fun i _ _ hp => by rwa [perm_store hs]) hold
    simp [hnew] at hback
  · have hfwd := rangePerm_of_imp (m₁ := m') (m₂ := m) lo hi k p
        (fun i _ _ hp => by rwa [← perm_store hs]) hnew
    simp [hold] at hfwd

theorem load_store_other {storeChunk loadChunk : MemoryChunk} {m m' : Mem}
    {storeBlock loadBlock : Block} {storeOfs loadOfs : Int} {stored : Val} {loaded : Val}
    (hpos : 1 ≤ storeBlock)
    (hs : Mem.store storeChunk m storeBlock storeOfs stored = some m')
    (hl : Mem.load loadChunk m loadBlock loadOfs = some loaded)
    (hsep : loadBlock ≠ storeBlock ∨
      loadOfs + loadChunk.size ≤ storeOfs ∨
      storeOfs + storeChunk.size ≤ loadOfs) :
    Mem.load loadChunk m' loadBlock loadOfs = some loaded := by
  unfold Mem.load at hl ⊢
  split at hl
  · rename_i hva
    have hva' : Mem.validAccess m' loadChunk loadBlock loadOfs .Readable = true := by
      unfold Mem.validAccess at hva ⊢
      rw [rangePerm_store hs]
      exact hva
    rw [if_pos hva']
    cases hl
    congr 2
    rcases hsep with hblock | hrange
    · rw [memContents_store_other hs hblock]
    · by_cases heq : loadBlock = storeBlock
      · subst loadBlock
        unfold Mem.store at hs
        split at hs
        · cases hs
          simp only
          rw [pmap_get_set_same hpos]
          apply getN_setN_outside
          have hloadSize : ((sizeChunkNat loadChunk : Nat) : Int) = loadChunk.size := by
            cases loadChunk <;> rfl
          have hstoreSize : (((encodeVal storeChunk stored).length : Nat) : Int) =
              storeChunk.size := by
            rw [encodeVal_length]
            cases storeChunk <;> rfl
          rw [hloadSize, hstoreSize]
          exact hrange
        · contradiction
      · rw [memContents_store_other hs heq]
  · contradiction

theorem store_unmapped_inject {f : MemInj} {chunk : MemoryChunk}
    {m₁ n₁ m₂ : Mem} {b : Block} {ofs : Int} {v : Val}
    (hi : Inject f m₁ m₂) (hs : Mem.store chunk m₁ b ofs v = some n₁)
    (hunmapped : f b = none) : Inject f n₁ m₂ where
  core := {
    perm := by
      intro b₁ b₂ delta ofs' k p hm hp
      apply hi.core.perm b₁ b₂ delta ofs' k p hm
      rwa [perm_store hs] at hp
    align := by
      intro b₁ b₂ delta chunk' ofs' p hm hr
      apply hi.core.align b₁ b₂ delta chunk' ofs' p hm
      rwa [rangePerm_store hs] at hr
    memval := by
      intro b₁ ofs' b₂ delta hm hp
      have hne : b₁ ≠ b := by
        intro he
        subst b₁
        rw [hunmapped] at hm
        contradiction
      rw [memContents_store_other hs hne]
      apply hi.core.memval b₁ ofs' b₂ delta hm
      rwa [perm_store hs] at hp
  }
  freeblocks := by
    intro b' hb'
    apply hi.freeblocks b'
    unfold Mem.validBlock at hb' ⊢
    rwa [nextblock_store hs] at hb'
  mappedblocks := hi.mappedblocks
  noOverlap := by
    intro b₁ b₁' d₁ b₂ b₂' d₂ o₁ o₂ hne hm₁ hm₂ hp₁ hp₂
    apply hi.noOverlap b₁ b₁' d₁ b₂ b₂' d₂ o₁ o₂ hne hm₁ hm₂
    · rwa [perm_store hs] at hp₁
    · rwa [perm_store hs] at hp₂
  representable := by
    intro b₁ b₂ delta o hm hp
    apply hi.representable b₁ b₂ delta o hm
    rcases hp with hp | hp
    · left; rwa [perm_store hs] at hp
    · right; rwa [perm_store hs] at hp
  permInv := by
    intro b₁ ofs' b₂ delta k p hm hp
    rcases hi.permInv b₁ ofs' b₂ delta k p hm hp with h | h
    · left; rwa [perm_store hs]
    · right; rwa [perm_store hs]

theorem perm_storebytes {m m' : Mem} {b b' : Block} {ofs ofs' : Int}
    {bytes : List Memval} {k : PermKind} {p : Permission}
    (hs : Mem.storebytes m b ofs bytes = some m') :
    Mem.perm m' b' ofs' k p = Mem.perm m b' ofs' k p := by
  unfold Mem.storebytes at hs
  split at hs
  · cases hs; rfl
  · contradiction

theorem validBlock_store {chunk : MemoryChunk} {m m' : Mem} {b b' : Block}
    {ofs : Int} {v : Val} (hs : Mem.store chunk m b ofs v = some m') :
    Mem.validBlock m' b' = Mem.validBlock m b' := by
  simp only [Mem.validBlock, nextblock_store hs]

theorem validBlock_storebytes {m m' : Mem} {b b' : Block} {ofs : Int}
    {bytes : List Memval} (hs : Mem.storebytes m b ofs bytes = some m') :
    Mem.validBlock m' b' = Mem.validBlock m b' := by
  simp only [Mem.validBlock, nextblock_storebytes hs]

theorem validBlock_free {m m' : Mem} {b b' : Block} {lo hi : Int}
    (hf : Mem.free m b lo hi = some m') :
    Mem.validBlock m' b' = Mem.validBlock m b' := by
  simp only [Mem.validBlock, nextblock_free hf]

theorem unchangedOn_trans {P : LocPred} {m₁ m₂ m₃ : Mem}
    (h₁₂ : UnchangedOn P m₁ m₂) (h₂₃ : UnchangedOn P m₂ m₃) :
    UnchangedOn P m₁ m₃ where
  nextblock := Nat.le_trans h₁₂.nextblock h₂₃.nextblock
  perm := by
    intro b ofs k p hP hb
    rw [h₁₂.perm b ofs k p hP hb]
    exact h₂₃.perm b ofs k p hP (validBlock_unchangedOn h₁₂ hb)
  contents := by
    intro b ofs hP hb hp
    rw [h₂₃.contents b ofs hP (validBlock_unchangedOn h₁₂ hb)
      (perm_unchangedOn h₁₂ hP hb hp)]
    exact h₁₂.contents b ofs hP hb hp

theorem unchangedOn_mono {P Q : LocPred} {m m' : Mem}
    (hu : UnchangedOn P m m')
    (hQP : ∀ b ofs, Q b ofs → Mem.validBlock m b = true → P b ofs) :
    UnchangedOn Q m m' where
  nextblock := hu.nextblock
  perm := by
    intro b ofs k p hQ hb
    exact hu.perm b ofs k p (hQP b ofs hQ hb) hb
  contents := by
    intro b ofs hQ hb hp
    exact hu.contents b ofs (hQP b ofs hQ hb) hb hp

end Mem

end CompCert
