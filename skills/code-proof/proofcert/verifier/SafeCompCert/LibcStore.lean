/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcRealloc
import CompCert.Common.MemoryUnchangedLoadProof
import CompCert.Common.MemoryInjectWfProof
import CompCert.Common.MemoryExtendsProof

/-!
# Helpers for the libc functions that write bytes or read byte ranges

`memset`, `memmove` and `calloc` end with one `Mem.storebytes`; `memcmp`
reads two ranges with `Mem.loadbytes` and needs every memval to be a `Byte`.
This module proves, once, the facts these specifications share:

* `storeStep`: a `storebytes` into a block of positive number is a
  `LibcRealloc.MemStep` (next block, `Mem.Wf`, maximal permissions, readonly);
* `storebytes_injPost`: a `storebytes` at a mapped block is matched, in the
  target memory of an injection, by a `storebytes` of injected bytes at the
  injected address, with the `ExtcallInjectWf` post-condition
  (`LibcRealloc.InjPost`) for the same injection;
* `weakValid_pos`, `weakValid_addr`: a weakly valid pointer of a well-formed
  memory lies in a block of positive number, and its injected offset is the
  offset plus the injection delta (no wrap-around);
* `bytesOf`: the bytes of a list of memvals that are all `Byte`s; such a list
  is only injected (or extended) into itself (`bytesOf_inject`).
-/

namespace SafeCompCert
namespace LibcStore

open CompCert
open LibcRealloc

/-! ## Weakly valid pointers -/

theorem weakValid_perm {m : Mem} {b : Block} {o : Int}
    (h : Mem.weakValidPointer m b o = true) :
    Mem.perm m b o .Cur .Nonempty = true ∨ Mem.perm m b (o - 1) .Cur .Nonempty = true := by
  simpa only [Mem.weakValidPointer, Mem.validPointer, Bool.or_eq_true] using h

theorem weakValid_pos {m : Mem} (hwf : Mem.Wf m) {b : Block} {o : Int}
    (h : Mem.weakValidPointer m b o = true) : 1 ≤ b := by
  rcases weakValid_perm h with hp | hp
  · exact hwf.block_pos_of_perm hp
  · exact hwf.block_pos_of_perm hp

/-- The injected offset of a weakly valid pointer. -/
theorem weakValid_addr {f : MemInj} {m tm : Mem} (hwf : Mem.Wf m) (hinj : Mem.Inject f m tm)
    {b tb : Block} {d : Int} (o to : Ptrofs) (hmap : f b = some (tb, d))
    (ho : to = Ptrofs.add o (Ptrofs.repr d))
    (hv : Mem.weakValidPointer m b (Ptrofs.unsigned o) = true) :
    Ptrofs.unsigned to = Ptrofs.unsigned o + d := by
  rw [ho]
  exact Mem.address_inject hinj o hmap
    ((weakValid_perm hv).imp (hwf.cur_perm_implies_max ·) (hwf.cur_perm_implies_max ·))

/-! ## One `storebytes` -/

theorem storebytes_readonly {m m' : Mem} {stored : Block} {storedOfs : Int}
    {storedBytes : List Memval} (hwf : Mem.Wf m) (hpos : 1 ≤ stored)
    (hstore : Mem.storebytes m stored storedOfs storedBytes = some m')
    {b : Block} {ofs size : Int} {bytes : List Memval}
    (hb : Mem.validBlock m b = true)
    (hload : Mem.loadbytes m' b ofs size = some bytes)
    (hreadonly : ∀ i, ofs ≤ i → i < ofs + size → Mem.perm m b i .Max .Writable = false) :
    Mem.loadbytes m b ofs size = some bytes := by
  have hr := Mem.storebytes_rangePerm hstore
  have hu : Mem.UnchangedOn (fun block i => Mem.perm m block i .Max .Writable = false) m m' :=
    storebytesUnchangedOn hpos hstore (by
      intro i hlo hhi hP
      have hpmax := hwf.cur_perm_implies_max (rangePermAt hr hlo hhi)
      rw [hP] at hpmax
      contradiction)
  exact Mem.loadbytesUnchangedOnInv hu hb hreadonly hload

/-- A `storebytes` into a block of positive number is a memory step. -/
theorem storeStep {m m' : Mem} {b : Block} {o : Int} {bytes : List Memval}
    (hpos : Mem.Wf m → 1 ≤ b) (hs : Mem.storebytes m b o bytes = some m') : MemStep m m' where
  nextblock := Nat.le_of_eq (Mem.nextblock_storebytes hs).symm
  wf hw := Mem.wf_storebytes hw (hpos hw) hs
  maxPerm _ _ _ _ hp := by rwa [Mem.perm_storebytes hs] at hp
  readonly _ _ _ _ hw hv hl hp := storebytes_readonly hw (hpos hw) hs hv hl hp

/-- A `storebytes` at a mapped block, transported through an injection. -/
theorem storebytes_injPost {f : MemInj} {m₁ tm₁ m₂ : Mem} {bd tbd : Block} {δ od : Int}
    {bytes tbytes : List Memval}
    (hinj : Mem.Inject f m₁ tm₁) (hwf : Mem.Wf m₁) (htwf : Mem.Wf tm₁)
    (hpos : 1 ≤ bd) (htpos : 1 ≤ tbd) (hmap : f bd = some (tbd, δ))
    (hs : Mem.storebytes m₁ bd od bytes = some m₂) (hbytes : Memval.InjectList f bytes tbytes) :
    ∃ tm₂, Mem.storebytes tm₁ tbd (od + δ) tbytes = some tm₂ ∧ InjPost f m₁ tm₁ f m₂ tm₂ := by
  have hlen := Memval.injectList_length hbytes
  have hr := Mem.storebytes_rangePerm hs
  have hw := Mem.rangePerm_inject hinj hmap od (od + (bytes.length : Int)) .Cur .Writable hr
  have hw' : Mem.rangePerm tm₁ tbd (od + δ) (od + δ + (tbytes.length : Int)) .Cur .Writable =
      true := by
    rw [← hlen, show od + δ + (bytes.length : Int) = od + (bytes.length : Int) + δ by omega]
    exact hw
  have hex : ∃ tm₂, Mem.storebytes tm₁ tbd (od + δ) tbytes = some tm₂ := by
    unfold Mem.storebytes; rw [if_pos hw']; exact ⟨_, rfl⟩
  obtain ⟨tm₂, hts⟩ := hex
  refine ⟨tm₂, hts, Mem.storebytes_mapped_inject_wf hwf hpos htpos hinj hs hts hmap hbytes,
    ?_, ?_, MemInj.incr_refl f, LibcExtSpec.injectSeparated_refl f m₁ tm₁,
    Mem.wf_storebytes hwf hpos hs, Mem.wf_storebytes htwf htpos hts⟩
  · apply storebytesUnchangedOn hpos hs
    intro i _ _ hun
    unfold Mem.LocUnmapped MemInj.Unmapped at hun
    rw [hmap] at hun
    contradiction
  · apply storebytesUnchangedOn htpos hts
    intro i hlo hhi hout
    rw [← hlen] at hhi
    have hpcur : Mem.perm m₁ bd (i - δ) .Cur .Nonempty = true :=
      permNonempty_of (rangePermAt hr (by omega) (by omega))
    have hfalse := hout bd δ hmap
    rw [hwf.cur_perm_implies_max hpcur] at hfalse
    contradiction

/-! ## Byte lists -/

/-- A list of bytes, as memvals, injects into itself. -/
theorem injectList_bytes (f : MemInj) (l : List Byte) :
    Memval.InjectList f (l.map Memval.Byte) (l.map Memval.Byte) := by
  induction l with
  | nil => exact .nil
  | cons c l ih => exact .cons (.byte c) ih

/-- The bytes of a list of memvals that are all `Byte`s. -/
def bytesOf : List Memval → Option (List Byte)
  | [] => some []
  | .Byte c :: l => (bytesOf l).map (c :: ·)
  | _ :: _ => none

theorem bytesOf_spec {l : List Memval} {cs : List Byte} (h : bytesOf l = some cs) :
    l = cs.map Memval.Byte := by
  induction l generalizing cs with
  | nil => cases h; rfl
  | cons mv l ih =>
      cases mv with
      | Byte c =>
          cases hl : bytesOf l with
          | none => simp [bytesOf, hl] at h
          | some cs' =>
              simp only [bytesOf, hl, Option.map_some, Option.some.injEq] at h
              subst h
              rw [ih hl]
              rfl
      | Undef => cases h
      | Fragment => cases h

theorem bytesOf_map (cs : List Byte) : bytesOf (cs.map Memval.Byte) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [bytesOf, ih]

/-- A list of `Byte`s is injected only into itself. -/
theorem bytesOf_inject {f : MemInj} {l l' : List Memval} {cs : List Byte}
    (h : bytesOf l = some cs) (hi : Memval.InjectList f l l') : l' = l := by
  rw [bytesOf_spec h] at hi ⊢
  clear h
  induction cs generalizing l' with
  | nil => cases hi; rfl
  | cons c cs ih =>
      cases hi with
      | cons hv ht =>
          cases hv
          rw [ih ht]
          rfl

/-! ## A small concrete memory for the non-vacuity examples -/

/-- One block (block 1) holding the bytes `0, 1, 2` at offsets `0, 1, 2`. -/
def mem012 : Mem :=
  let m₁ := (Mem.alloc Mem.empty 0 3).1
  match Mem.storebytes m₁ 1 0 [.Byte 0, .Byte 1, .Byte 2] with
  | some m => m
  | none => m₁

theorem mem012_wf : Mem.Wf mem012 := by
  have hw₁ := Mem.wf_alloc Mem.empty Mem.wf_empty 0 3
  have hsome : (Mem.storebytes (Mem.alloc Mem.empty 0 3).1 1 0
      [.Byte 0, .Byte 1, .Byte 2]).isSome = true := by
    decide +kernel
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
  have : mem012 = m := by simp only [mem012, hm]
  rw [this]
  exact Mem.wf_storebytes hw₁ (by decide) hm

/-- The three bytes at offsets `0, 1, 2` of block `1`, if they are bytes. -/
def threeBytes (m : Mem) : Option (Byte × Byte × Byte) :=
  match Mem.loadbytes m 1 0 3 with
  | some [.Byte x, .Byte y, .Byte z] => some (x, y, z)
  | _ => none

theorem threeBytes_spec {m : Mem} {x y z : Byte} (h : threeBytes m = some (x, y, z)) :
    Mem.loadbytes m 1 0 3 = some [.Byte x, .Byte y, .Byte z] := by
  unfold threeBytes at h
  split at h
  · rename_i x' y' z' hl; cases h; exact hl
  · cases h

end LibcStore
end SafeCompCert
