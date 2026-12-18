/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcStore

/-!
# `calloc` as an external-call specification

C11 7.22.3.2: `void *calloc(size_t nmemb, size_t size)` allocates space for
an array of `nmemb` objects of `size` bytes each, all bits zero, and returns
a pointer to it or a null pointer.

The exporter compiles a call to `calloc` declared by `<stdlib.h>` on x86-64
to `EF_external "calloc" (sig (xlong xlong) xptr (cc none f f))`
(`callocSig`).

`CallocSem`, with `total = nmemb * size` computed on unbounded integers
(`nmemb` and `size` read as unsigned):

* `CallocSem.alloc`, when `total < 2^64`: the builtin `EF_malloc`
  (`ExtcallMallocSem`) for size `total` returns `Vptr b 0` in a fresh block
  `b` with the size header at offset `-8`, then the `total` bytes `[0, total)`
  are set to `Byte 0` with `Mem.storebytes`; the result is `Vptr b 0`.  Since
  the header is the one written by `EF_malloc`, `free` (`EF_free`) and
  `realloc` accept the result.
* `CallocSem.overflow`, when `total ≥ 2^64` (the product does not fit in a
  `size_t`): the result is the null pointer and the memory is unchanged.
  This is what glibc does, and it is deterministic.

Choices: as for `EF_malloc` and `realloc`, allocation otherwise never fails
(no "out of memory" outcome); `calloc(n, 0)` and `calloc(0, n)` return a fresh
block of size `0`, as `EF_malloc(0)` does (C11 allows either a null pointer or
a unique pointer that must not be used to access an object).  There is no
stuck case for `Vlong` arguments on a well-formed memory (`calloc_total`).

Limitation (shared with `EF_free` and `realloc`): `free` reads the block size
from the 8 bytes before the pointer, and zero bytes read as the size `0`.  In
the zero-filled block returned by `calloc`, every 8-aligned interior pointer
therefore passes that check: `p = calloc(16, 1); free(p + 8);` has a
transition that frees bytes `[0, 8)` of the block, although C11 7.22.3.3p2
makes the call undefined (`calloc_interior_free`).  The same holds after
`memset(p, 0, n)` or after ordinary stores of zero, without any libc function
(`store_interior_free`: `long *q = malloc(16); q[0] = 0; free(q + 1);`).
Such a call is not detected.

Results:

* `callocSem_props : LibcExtSpec.FunPropsDet CallocSem callocSig`, by composing
  the port's proofs for `EF_malloc` with the `storebytes` lemmas
  (`LibcRealloc.InjPost.trans`, `LibcRealloc.MemStep.trans`);
* `callocExec` with `callocExec_sound` / `callocExec_complete`;
* `calloc_total` / `calloc_total_wf`: a transition exists for any two `Vlong`
  arguments;
* `calloc_nonvacuous`: on a well-formed memory, `calloc(2, 3)` returns a fresh
  block whose six bytes are `Byte 0` (where `EF_malloc(6)` alone leaves
  `Undef`), and `EF_free` accepts it; `calloc(2^32, 2^32)` returns the null
  pointer;
* `calloc_interior_free`, `store_interior_free`: the limitation above.
-/

namespace SafeCompCert
namespace LibcCalloc

open CompCert
open ExternalDeterminacy
open LibcExtSpec
open LibcRealloc

/-- The CompCert signature of `void *calloc(size_t, size_t)` on x86-64, as
produced by the exporter: `(sig (xlong xlong) xptr (cc none f f))`. -/
def callocSig : Signature := ⟨[.Xlong, .Xlong], .Xptr, ccDefault⟩

/-- `2^64`: the products `nmemb * size` from this value on overflow `size_t`. -/
def sizeLimit : Int := 18446744073709551616

/-- `nmemb * size` on unbounded integers. -/
def total (nm sz : I64) : Int := Wrd.unsigned nm * Wrd.unsigned sz

/-- The `n` zero bytes written by `calloc`. -/
def zeros (n : Int) : List Memval := (List.replicate n.toNat (0 : Byte)).map Memval.Byte

/-- The relational specification of `calloc`. -/
inductive CallocSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  /-- `EF_malloc(total)`, then `total` zero bytes from offset `0`. -/
  | alloc (nm sz : I64) (m mA : Mem) (b : Block) (mB : Mem) :
      total nm sz < sizeLimit →
      ExtcallMallocSem ge [.Vlong (Wrd.repr 64 (total nm sz))] m E0 (.Vptr b Ptrofs.zero) mA →
      Mem.storebytes mA b 0 (zeros (total nm sz)) = some mB →
      CallocSem ge [.Vlong nm, .Vlong sz] m E0 (.Vptr b Ptrofs.zero) mB
  /-- `nmemb * size` does not fit in a `size_t`: null pointer. -/
  | overflow (nm sz : I64) (m : Mem) :
      sizeLimit ≤ total nm sz →
      CallocSem ge [.Vlong nm, .Vlong sz] m E0 Val.Vnullptr m

/-- The table entry. -/
def callocSpec : FunSpec := ⟨"calloc", callocSig, CallocSem⟩

/-! ## The block returned by `EF_malloc` -/

/-- The header byte at offset `-1` of the block returned by `EF_malloc` is
writable. -/
theorem malloc_header_perm {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {b : Block}
    {o : Ptrofs} {m' : Mem} (h : ExtcallMallocSem ge vargs m t (.Vptr b o) m') :
    Mem.perm m' b (-1) .Cur .Writable = true := by
  generalize hv : Val.Vptr b o = v at h
  cases h with
  | extcall_malloc_sem_intro sz _ ma b' _ ha hs =>
      cases hv
      rw [Mem.perm_store hs]
      unfold Mem.store at hs
      split at hs
      · rename_i hva
        simp only [Mem.validAccess, Bool.and_eq_true] at hva
        exact rangePermAt hva.1 (by decide) (by decide)
      · cases hs

theorem malloc_vptr {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val} {m' : Mem}
    (h : ExtcallMallocSem ge vargs m t v m') : ∃ b, v = .Vptr b Ptrofs.zero := by
  cases h; exact ⟨_, rfl⟩

theorem malloc_pos {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {b : Block}
    {o : Ptrofs} {m' : Mem} (h : ExtcallMallocSem ge vargs m t (.Vptr b o) m')
    (hw : Mem.Wf m') : 1 ≤ b :=
  hw.block_pos_of_perm (malloc_header_perm h)

/-! ## The obligations -/

theorem callocStep {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val} {m' : Mem}
    (h : CallocSem ge vargs m t v m') : MemStep m m' := by
  cases h with
  | alloc nm sz m mA b mB _ hm hs =>
      refine (mallocStep hm).trans (LibcStore.storeStep (fun hw => malloc_pos hm hw) hs)
  | overflow =>
      exact ⟨Nat.le_refl _, id, fun _ _ _ _ hp => hp, fun _ _ _ _ _ _ hl _ => hl⟩

theorem calloc_injectWf : ExtcallInjectWf CallocSem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f tm₁ vargs₂ _ hcall hinj hargs hwf htwf
  obtain ⟨nm₀, sz₀, rfl⟩ : ∃ nm sz, vargs₁ = [.Vlong nm, .Vlong sz] := by
    cases hcall <;> exact ⟨_, _, rfl⟩
  cases hargs with
  | cons hn htl =>
  cases htl with
  | cons hs hnil =>
  cases hnil
  have hn' := inject_vlong hn
  have hs' := inject_vlong hs
  subst hn' hs'
  cases hcall with
  | overflow _ _ _ hov =>
      refine ⟨f, Val.Vnullptr, tm₁, .overflow nm₀ sz₀ tm₁ hov, ?_, hinj,
        Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _, MemInj.incr_refl f,
        injectSeparated_refl f m₁ tm₁, hwf, htwf⟩
      rw [vnullptr_eq]
      exact .long _
  | alloc _ _ _ mA b mB hlt hmal hst =>
      obtain ⟨fA, vA, tmA, htmal, hvA, hpostA⟩ :=
        injectWf_geIndep (ge₂ := ge₂) malloc_geIndep extcallMallocSem_inject_wf hmal hinj
          (.cons (.long _) .nil) hwf htwf
      obtain ⟨tb, hvAeq⟩ := malloc_vptr htmal
      subst hvAeq
      have hinjA := hpostA.1
      have hwfA := hpostA.2.2.2.2.2.1
      have htwfA := hpostA.2.2.2.2.2.2
      cases hvA with
      | ptr _ _ _ _ δ hmapA hoffA =>
      have hmax : Mem.perm mA b (Ptrofs.unsigned Ptrofs.zero - 1) .Max .Nonempty = true :=
        hwfA.cur_perm_implies_max (permNonempty_of (malloc_header_perm hmal))
      have haddr := Mem.address_inject hinjA Ptrofs.zero hmapA (Or.inr hmax)
      rw [← hoffA] at haddr
      have hδ : δ = 0 := by omega
      subst hδ
      obtain ⟨tmB, hts, hpostB⟩ := LibcStore.storebytes_injPost hinjA hwfA htwfA
        (malloc_pos hmal hwfA) (malloc_pos htmal htwfA) hmapA hst
        (LibcStore.injectList_bytes fA _)
      rw [Int.add_zero] at hts
      exact ⟨fA, _, tmB, .alloc nm₀ sz₀ tm₁ tmA tb tmB hlt htmal hts, .ptr _ _ _ _ _ hmapA hoffA,
        InjPost.trans hinj (mallocStep hmal).maxPerm hpostA hpostB⟩

theorem calloc_memExtends : ExtcallMemExtends CallocSem := by
  intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
  obtain ⟨nm₀, sz₀, rfl⟩ : ∃ nm sz, args = [.Vlong nm, .Vlong sz] := by
    cases hcall <;> exact ⟨_, _, rfl⟩
  cases hargs with
  | cons hn htl =>
  cases htl with
  | cons hs hnil =>
  cases hnil
  have hn' := lessdef_vlong hn
  have hs' := lessdef_vlong hs
  subst hn' hs'
  cases hcall with
  | overflow _ _ _ hov =>
      exact ⟨_, m₁', .overflow nm₀ sz₀ m₁' hov, .refl _, hext⟩
  | alloc _ _ _ mA b mB hlt hmal hst =>
      obtain ⟨vA, tmA, htmal, hvA, hextA⟩ :=
        extcallMallocSemMemExtends ge _ m₁ E0 _ mA m₁' _ hmal hext (.cons (.refl _) .nil)
      have hvA' := lessdef_vptr hvA
      subst hvA'
      obtain ⟨tmB, hts, hextB⟩ :=
        Mem.storebytesExtends hextA hst (LibcStore.injectList_bytes MemInj.id _)
      exact ⟨_, tmB, .alloc nm₀ sz₀ m₁' tmA b tmB hlt htmal hts, .refl _, hextB⟩

theorem calloc_determ : SemDeterminate CallocSem := by
  intro ge vargs m t₁ v₁ m₁ t₂ v₂ m₂ h₁ h₂
  cases h₁ with
  | alloc nm sz _ mA b mB hlt hm hs =>
      cases h₂ with
      | alloc _ _ _ mA₂ b₂ mB₂ _ hm₂ hs₂ =>
          obtain ⟨_, hv, hmA⟩ := malloc_determ (ge := ge) _ _ _ _ _ _ _ _ hm hm₂
          cases hv; subst hmA
          rw [hs] at hs₂
          cases hs₂
          exact ⟨rfl, rfl, rfl⟩
      | overflow _ _ _ hov => exact absurd hlt (Int.not_lt.mpr hov)
  | overflow nm sz _ hov =>
      cases h₂ with
      | alloc _ _ _ _ _ _ hlt _ _ => exact absurd hlt (Int.not_lt.mpr hov)
      | overflow => exact ⟨rfl, rfl, rfl⟩

theorem callocSem_props : FunPropsDet CallocSem callocSig where
  nextblock _ _ _ _ _ _ h := (callocStep h).nextblock
  inject := calloc_injectWf
  preservesWf _ _ _ _ _ _ h := (callocStep h).wf
  wellTyped := by
    intro _ _ _ _ _ _ h
    cases h <;> rfl
  maxPerm _ _ _ _ _ _ h := (callocStep h).maxPerm
  readonly _ _ _ _ _ _ b ofs size bytes h := (callocStep h).readonly b ofs size bytes
  memExtends := calloc_memExtends
  singleEvents := by
    intro _ _ _ _ _ _ h
    cases h <;> simp [E0]
  determinate := calloc_determ

/-! ## Executable version -/

/-- The executable `calloc`. -/
def callocExec (vargs : List Val) (m : Mem) : Option (Val × Mem) :=
  match vargs with
  | [.Vlong nm, .Vlong sz] =>
      if total nm sz < sizeLimit then
        match mallocExec (Wrd.repr 64 (total nm sz)) m with
        | some (.Vptr b o, mA) =>
            (Mem.storebytes mA b 0 (zeros (total nm sz))).map (fun mB => (.Vptr b o, mB))
        | _ => none
      else some (Val.Vnullptr, m)
  | _ => none

/-- Soundness of the executable version. -/
theorem callocExec_sound {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : callocExec vargs m = some (v, m')) (ge : Senv) :
    CallocSem ge vargs m E0 v m' := by
  unfold callocExec at h
  split at h
  · rename_i nm sz
    split at h
    · rename_i hlt
      split at h
      · rename_i b o mA hmal
        obtain ⟨b', hb'⟩ := mallocExec_ptr hmal
        cases hb'
        cases hs : Mem.storebytes mA b 0 (zeros (total nm sz)) with
        | none => simp only [hs, Option.map_none] at h; cases h
        | some mB =>
            simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .alloc nm sz m mA b mB hlt (mallocExec_sound hmal ge) hs
      · cases h
    · rename_i hge
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .overflow nm sz m (Int.not_lt.mp hge)
  · cases h

/-- Completeness of the executable version. -/
theorem callocExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : CallocSem ge vargs m t v m') :
    t = E0 ∧ callocExec vargs m = some (v, m') := by
  cases h with
  | alloc nm sz m mA b mB hlt hm hs =>
      refine ⟨rfl, ?_⟩
      have hx := (mallocExec_complete hm).2
      simp only [callocExec, hlt, if_true, hx, hs, Option.map_some]
  | overflow nm sz m hov =>
      refine ⟨rfl, ?_⟩
      simp only [callocExec, Int.not_lt.mpr hov, if_false]

/-! ## No stuck case on `Vlong` arguments -/

/-- Pointwise permissions give the range permission. -/
theorem rangePerm_of_pointwise {m : Mem} {b : Block} {lo hi : Int} {k : PermKind}
    {p : Permission} (h : ∀ ofs, lo ≤ ofs → ofs < hi → Mem.perm m b ofs k p = true) :
    Mem.rangePerm m b lo hi k p = true := by
  rw [Mem.rangePerm]
  split
  · rename_i hlt
    simp only [Bool.and_eq_true]
    exact ⟨h lo (Int.le_refl _) hlt,
      rangePerm_of_pointwise (lo := lo + 1) (hi := hi) (fun ofs hlo hhi => h ofs (by omega) hhi)⟩
  · rfl
termination_by (hi - lo).toNat
decreasing_by omega

/-- Every permission holds on `[lo, hi)` of the block created by `Mem.alloc`. -/
theorem perm_alloc_fresh {m : Mem} {lo hi ofs : Int} {k : PermKind} {p : Permission}
    (hpos : 1 ≤ m.nextblock) (hlo : lo ≤ ofs) (hhi : ofs < hi) :
    Mem.perm (Mem.alloc m lo hi).1 (Mem.alloc m lo hi).2 ofs k p = true := by
  simp only [Mem.alloc, Mem.perm, PMap.get, PMap.set]
  rw [PTree.get_set_same hpos]
  simp only [hlo, hhi, decide_true, Bool.and_self, if_true, Option.getD_some]
  cases p <;> decide

theorem unsigned_ofInt64_repr {n : Int} (h0 : 0 ≤ n) (h1 : n < sizeLimit) :
    Ptrofs.unsigned (Ptrofs.ofInt64 (Wrd.repr 64 n)) = n := by
  have h : Wrd.unsigned (Wrd.repr 64 n) = n := by
    simp only [Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt h0 (by unfold sizeLimit at h1; omega)]
    omega
  simp only [Ptrofs.unsigned, Ptrofs.ofInt64, h]

/-- `CallocSem` is never stuck on two `Vlong` arguments, on a memory whose
next block is positive (any well-formed memory). -/
theorem calloc_total (ge : Senv) {m : Mem} (hpos : 1 ≤ m.nextblock) (nm sz : I64) :
    ∃ v m', CallocSem ge [.Vlong nm, .Vlong sz] m E0 v m' := by
  by_cases hlt : total nm sz < sizeLimit
  · have h0 : 0 ≤ total nm sz :=
      Int.mul_nonneg (by simp [Wrd.unsigned]) (by simp [Wrd.unsigned])
    have hu := unsigned_ofInt64_repr h0 hlt
    generalize hn : total nm sz = n at hlt h0 hu
    have hsz : MemoryChunk.Mptr.size = 8 := by decide
    have hal : zdivides MemoryChunk.Mptr.align (-8) = true := by decide
    have hva : Mem.validAccess
        (Mem.alloc m (-MemoryChunk.Mptr.size) (Ptrofs.unsigned (Ptrofs.ofInt64 (Wrd.repr 64 n)))).1
        MemoryChunk.Mptr
        (Mem.alloc m (-MemoryChunk.Mptr.size) (Ptrofs.unsigned (Ptrofs.ofInt64 (Wrd.repr 64 n)))).2
        (-MemoryChunk.Mptr.size) .Writable = true := by
      simp only [Mem.validAccess, Bool.and_eq_true, hsz, hal, and_true]
      exact rangePerm_of_pointwise (fun ofs hlo hhi => perm_alloc_fresh hpos hlo (by omega))
    obtain ⟨mA, hs⟩ : ∃ mA, Mem.store MemoryChunk.Mptr
        (Mem.alloc m (-MemoryChunk.Mptr.size) (Ptrofs.unsigned (Ptrofs.ofInt64 (Wrd.repr 64 n)))).1
        (Mem.alloc m (-MemoryChunk.Mptr.size) (Ptrofs.unsigned (Ptrofs.ofInt64 (Wrd.repr 64 n)))).2
        (-MemoryChunk.Mptr.size) (Val.Vptrofs (Ptrofs.ofInt64 (Wrd.repr 64 n))) = some mA := by
      unfold Mem.store
      rw [if_pos hva]
      exact ⟨_, rfl⟩
    have hmal : mallocExec (Wrd.repr 64 n) m =
        some (.Vptr (Mem.alloc m (-MemoryChunk.Mptr.size)
          (Ptrofs.unsigned (Ptrofs.ofInt64 (Wrd.repr 64 n)))).2 Ptrofs.zero, mA) := by
      unfold mallocExec
      simp only [hs, Option.map_some]
    have hrp : Mem.rangePerm mA (Mem.alloc m (-MemoryChunk.Mptr.size)
          (Ptrofs.unsigned (Ptrofs.ofInt64 (Wrd.repr 64 n)))).2 0
          (0 + ((zeros n).length : Int)) .Cur .Writable = true := by
      rw [Mem.rangePerm_store hs]
      refine rangePerm_of_pointwise (fun ofs hlo hhi => perm_alloc_fresh hpos (by omega) ?_)
      simp only [zeros, List.length_map, List.length_replicate] at hhi
      omega
    obtain ⟨mB, hb⟩ : ∃ mB, Mem.storebytes mA (Mem.alloc m (-MemoryChunk.Mptr.size)
        (Ptrofs.unsigned (Ptrofs.ofInt64 (Wrd.repr 64 n)))).2 0 (zeros n) = some mB := by
      unfold Mem.storebytes
      rw [if_pos hrp]
      exact ⟨_, rfl⟩
    subst hn
    exact ⟨_, _, .alloc nm sz m mA _ mB hlt (mallocExec_sound hmal ge) hb⟩
  · exact ⟨_, _, .overflow nm sz m (Int.not_lt.mp hlt)⟩

theorem calloc_total_wf (ge : Senv) {m : Mem} (hw : Mem.Wf m) (nm sz : I64) :
    ∃ v m', CallocSem ge [.Vlong nm, .Vlong sz] m E0 v m' :=
  calloc_total ge hw.nextblockPos nm sz

/-! ## Non-vacuity -/

/-- The six memvals at offsets `0 … 5` of block `b`, if they are all `Byte 0`. -/
def sixZeros (m : Mem) (b : Block) : Bool :=
  match Mem.loadbytes m b 0 6 with
  | some l => LibcStore.bytesOf l == some (List.replicate 6 0)
  | none => false

theorem sixZeros_spec {m : Mem} {b : Block} (h : sixZeros m b = true) :
    Mem.loadbytes m b 0 6 = some (zeros 6) := by
  unfold sixZeros at h
  split at h
  · rename_i l hl
    simp only [beq_iff_eq] at h
    rw [hl, LibcStore.bytesOf_spec h]
    rfl
  · cases h

/-- `calloc(2, 3)` on `mem012` (one block). -/
def run1 : Option (Val × Mem) := callocExec [.Vlong 2, .Vlong 3] LibcStore.mem012
theorem run1_isSome : run1.isSome = true := by decide +kernel
theorem run1_ptr : ptrOf (optGet _ run1_isSome).1 = some (2, 0) := by decide +kernel

def mem1 : Mem := (optGet _ run1_isSome).2

theorem mem1_zeros : sixZeros mem1 2 = true := by decide +kernel
theorem run2_isSome : (freeExec 2 0 mem1).isSome = true := by decide +kernel

/-- `EF_malloc(6)` alone on `mem012`. -/
def run3 : Option (Val × Mem) := mallocExec 6 LibcStore.mem012
theorem run3_isSome : run3.isSome = true := by decide +kernel
theorem run3_ptr : ptrOf (optGet _ run3_isSome).1 = some (2, 0) := by decide +kernel
theorem run3_undef : (match Mem.loadbytes (optGet _ run3_isSome).2 2 0 1 with
    | some [.Undef] => true
    | _ => false) = true := by
  decide +kernel

/-- `calloc(2^32, 2^32)`: the product is `2^64`. -/
def bigArgs : List Val := [.Vlong (Wrd.repr 64 4294967296), .Vlong (Wrd.repr 64 4294967296)]
theorem run4 : (match callocExec bigArgs LibcStore.mem012 with
    | some (.Vlong z, _) => z == 0
    | _ => false) = true := by
  decide +kernel

/-- **Non-vacuity.**  On the well-formed memory `mem012` (one block),
`calloc(2, 3)` returns a pointer to offset `0` of a fresh block `2`; the
resulting memory is well-formed, its six bytes `[0, 6)` are `Byte 0` (whereas
`EF_malloc(6)` alone leaves `Undef` at offset `0`), and `EF_free` accepts the
pointer.  `calloc(2^32, 2^32)` returns the null pointer with the memory
unchanged. -/
theorem calloc_nonvacuous (ge : Senv) :
    Mem.Wf LibcStore.mem012 ∧
    CallocSem ge [.Vlong 2, .Vlong 3] LibcStore.mem012 E0 (.Vptr 2 0) mem1 ∧
    Mem.Wf mem1 ∧
    Mem.loadbytes mem1 2 0 6 = some (zeros 6) ∧
    (∃ m₂, ExtcallFreeSem ge [.Vptr 2 0] mem1 E0 .Vundef m₂) ∧
    (∃ mA, ExtcallMallocSem ge [.Vlong 6] LibcStore.mem012 E0 (.Vptr 2 0) mA ∧
      Mem.loadbytes mA 2 0 1 = some [.Undef]) ∧
    CallocSem ge bigArgs LibcStore.mem012 E0 Val.Vnullptr LibcStore.mem012 := by
  have h1 := eq_some_optGet _ run1_isSome
  have hm1 : mem1 = (optGet _ run1_isSome).2 := rfl
  have hp1 := run1_ptr
  generalize optGet _ run1_isSome = p at h1 hm1 hp1
  obtain ⟨v1, m1⟩ := p
  dsimp only at hm1 hp1
  rw [ptrOf_spec hp1, ← hm1] at h1
  unfold run1 at h1
  have hc1 := callocExec_sound h1 ge
  obtain ⟨m₂, h2⟩ := Option.isSome_iff_exists.mp run2_isSome
  have h3 := eq_some_optGet _ run3_isSome
  have hu : Mem.loadbytes (optGet _ run3_isSome).2 2 0 1 = some [.Undef] := by
    have h := run3_undef
    split at h
    · assumption
    · cases h
  have hp3 := run3_ptr
  generalize optGet _ run3_isSome = p at h3 hp3 hu
  obtain ⟨v3, m3⟩ := p
  dsimp only at hp3 hu
  rw [ptrOf_spec hp3] at h3
  unfold run3 at h3
  have h4 := run4
  split at h4
  · rename_i z m₄ hex
    simp only [beq_iff_eq] at h4
    subst h4
    rw [← vnullptr_eq] at hex
    have hc4 := callocExec_sound hex ge
    have hm₄ : m₄ = LibcStore.mem012 := by
      cases hc4; rfl
    subst hm₄
    exact ⟨LibcStore.mem012_wf, hc1, (callocStep hc1).wf LibcStore.mem012_wf,
      sixZeros_spec mem1_zeros, ⟨m₂, freeExec_sound h2 ge⟩,
      ⟨_, mallocExec_sound h3 ge, hu⟩, hc4⟩
  · cases h4

/-! ## Limitation: `free` on an interior pointer into zero-filled memory

`EF_free` reads the size from the 8 bytes before the pointer.  Zero bytes read
as the size `0`, so in a block filled with zeros (by `calloc`, by `memset`, or
by ordinary stores) every 8-aligned interior pointer is accepted: `free(p + 8)`
frees `[p, p + 8)`.  C11 7.22.3.3p2 makes such a call undefined; neither
`EF_free` nor the libc table detects it.  The two theorems below state this
limitation, they are not a property one should rely on. -/

/-- `calloc(16, 1)` on `mem012`. -/
def runI : Option (Val × Mem) := callocExec [.Vlong 16, .Vlong 1] LibcStore.mem012
theorem runI_isSome : runI.isSome = true := by decide +kernel
theorem runI_ptr : ptrOf (optGet _ runI_isSome).1 = some (2, 0) := by decide +kernel
theorem runI_free : (freeExec 2 (Ptrofs.repr 8) (optGet _ runI_isSome).2).isSome = true := by
  decide +kernel

/-- **Limitation.**  `p = calloc(16, 1); free(p + 8);` has a transition,
although C11 7.22.3.3p2 makes the `free` undefined. -/
theorem calloc_interior_free (ge : Senv) :
    ∃ m₁ m₂, CallocSem ge [.Vlong 16, .Vlong 1] LibcStore.mem012 E0 (.Vptr 2 0) m₁ ∧
      ExtcallFreeSem ge [.Vptr 2 (Ptrofs.repr 8)] m₁ E0 .Vundef m₂ := by
  have h1 := eq_some_optGet _ runI_isSome
  have hp1 := runI_ptr
  have hf := runI_free
  generalize optGet _ runI_isSome = p at h1 hp1 hf
  obtain ⟨v1, m1⟩ := p
  dsimp only at hp1 hf
  rw [ptrOf_spec hp1] at h1
  unfold runI at h1
  obtain ⟨m₂, h2⟩ := Option.isSome_iff_exists.mp hf
  exact ⟨m1, m₂, callocExec_sound h1 ge, freeExec_sound h2 ge⟩

/-- `long *q = malloc(16); q[0] = 0;` on `mem012`, without any libc function. -/
def runS : Option (Val × Mem) := mallocExec 16 LibcStore.mem012
theorem runS_isSome : runS.isSome = true := by decide +kernel
theorem runS_ptr : ptrOf (optGet _ runS_isSome).1 = some (2, 0) := by decide +kernel
theorem runS_store :
    (Mem.store .Mint64 (optGet _ runS_isSome).2 2 0 (.Vlong 0)).isSome = true := by
  decide +kernel
theorem runS_free :
    (freeExec 2 (Ptrofs.repr 8)
      (optGet _ (runS_store))).isSome = true := by
  decide +kernel

/-- **Limitation, main semantics.**  `long *q = malloc(16); q[0] = 0;
free(q + 1);` has a transition: after the store, the 8 bytes before `q + 1`
read as the size `0`. -/
theorem store_interior_free (ge : Senv) :
    ∃ m₁ m₂ m₃, ExtcallMallocSem ge [.Vlong 16] LibcStore.mem012 E0 (.Vptr 2 0) m₁ ∧
      Mem.store .Mint64 m₁ 2 0 (.Vlong 0) = some m₂ ∧
      ExtcallFreeSem ge [.Vptr 2 (Ptrofs.repr 8)] m₂ E0 .Vundef m₃ := by
  have h1 := eq_some_optGet _ runS_isSome
  have hp1 := runS_ptr
  have hs := eq_some_optGet _ runS_store
  have hf := runS_free
  generalize optGet _ runS_store = m2 at hs hf
  generalize optGet _ runS_isSome = p at h1 hp1 hs
  obtain ⟨v1, m1⟩ := p
  dsimp only at hp1 hs
  rw [ptrOf_spec hp1] at h1
  unfold runS at h1
  obtain ⟨m₃, h3⟩ := Option.isSome_iff_exists.mp hf
  exact ⟨m1, m2, m₃, mallocExec_sound h1 ge, hs, freeExec_sound h3 ge⟩

end LibcCalloc
end SafeCompCert
