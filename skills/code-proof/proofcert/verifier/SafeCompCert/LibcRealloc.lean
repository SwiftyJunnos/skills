/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcExtSpec
import CompCert.Common.EventsBuiltinMemoryProof
import CompCert.Common.EventsReadonlyProof
import CompCert.Common.EventsExtendsProof
import CompCert.Common.EventsCallPropertiesProof
import CompCert.Common.MemoryWf
import CompCert.Common.EventsBuiltinPureProof
import SafeCompCert.ExternalDeterminacy

/-!
# `realloc` as an external-call specification

C11 7.22.3.5: `void *realloc(void *ptr, size_t size)` deallocates the old
object pointed to by `ptr` and returns a pointer to a new object of size
`size`, whose contents are those of the old object up to the lesser of the
new and old sizes; bytes beyond the old size are indeterminate.  If `ptr` is
a null pointer, it behaves as `malloc(size)`.  If `ptr` was not returned by a
memory management function, or the space was deallocated, the behaviour is
undefined.

The exporter compiles a call to `realloc` declared by `<stdlib.h>` on x86-64
to `EF_external "realloc" (sig (xptr xlong) xptr (cc none f f))`
(`reallocSig`).  CompCert's `malloc` and `free` are the builtins `EF_malloc`
(`ExtcallMallocSem`: allocates `[-8, sz)` in a fresh block, stores the size
`sz` at offset `-8`, returns offset `0`) and `EF_free` (`ExtcallFreeSem`:
reads the size at `lo - 8`, frees `[lo - 8, lo + sz)`).  `ReallocSem` is
defined as the composition of these builtins, so that `free` accepts the
result of `realloc`, and `realloc` accepts the result of `malloc`:

* `realloc(NULL, n)` (`ReallocSem.null`) is an `ExtcallMallocSem` transition
  for `n`;
* `realloc(p, n)` with `p = Vptr b lo` (`ReallocSem.move`): the size `sz`
  stored at `lo - 8` is read; then `malloc(n)` returns a fresh block `b'`;
  then `min sz n` bytes are copied from `b` at `lo` to `b'` at `0` (the
  builtin `ExtcallMemcpySem` with alignment `1`, whose overlap premise holds
  since `b'` is fresh); then the old block is freed by `ExtcallFreeSem`.  The
  result is `Vptr b' 0`.

Choices (the relation must be deterministic, `SemDeterminate`):

* allocation never fails, as for `EF_malloc`: the model has no "out of
  memory" outcome and never returns a null pointer;
* `realloc(p, 0)` follows the same rule as for `n > 0`: the old object is
  freed and a fresh block of size `0` is returned (C11 7.22.3p1 allows "as if
  the size were some nonzero value, except that the returned pointer shall
  not be used to access an object"; this is what `EF_malloc` does for size
  `0`; glibc instead frees and returns a null pointer, and C23 makes
  `realloc(p, 0)` undefined);
* the new object always lives in a fresh block (no in-place growth).

As with `EF_free`, a pointer whose `lo - 8` bytes load as a size and whose
range can be freed is accepted even if it was not returned by `malloc`
(CompCert's `free` has the same approximation).  This includes interior
pointers whenever the 8 bytes before them read as a size, whatever wrote
them.  Zero bytes read as the size `0`, so in a block zero-filled by
`calloc`, by `memset(p, 0, n)` or by ordinary stores, every 8-aligned
interior pointer is accepted: after `p = calloc(16, 1);`, `free(p + 8)` and
`realloc(p + 8, 4)` have a transition (C11 7.22.3.3p2, 7.22.3.5p3:
undefined); see `LibcCalloc.calloc_interior_free` and
`LibcCalloc.store_interior_free`.  A stored nonzero value works as well:
after `p = malloc(16); *(long *)p = 8;`, `realloc(p + 8, 4)` frees bytes
`0..15` of the block and leaves the real header allocated, so a later
`free(p)` is stuck, but a program that then drops `p` and returns is safe
under this specification.  A pointer into a stack block can also be
accepted; the block's deallocation at function return then gets stuck.
When a premise fails there is no transition: the call is stuck, which counts
as unsafe.

Results:

* `reallocSem_props : LibcExtSpec.FunPropsDet ReallocSem reallocSig`, by
  composing the port's proofs for the three builtins (`InjPost.trans`,
  `MemStep.trans`);
* `reallocExec` with `reallocExec_sound` / `reallocExec_complete`;
* `realloc_nonvacuous`: a block returned by `EF_malloc`, holding two bytes,
  is reallocated to size 4: the bytes are moved to the new block, the old
  block is no longer valid, and `EF_free` accepts the new pointer; and
  `realloc(NULL, 4)` allocates.
-/

namespace SafeCompCert
namespace LibcRealloc

open CompCert
open ExternalDeterminacy
open LibcExtSpec

/-- The CompCert signature of `void *realloc(void *, size_t)` on x86-64, as
produced by the exporter: `(sig (xptr xlong) xptr (cc none f f))`. -/
def reallocSig : Signature := ⟨[.Xptr, .Xlong], .Xptr, ccDefault⟩

/-- The relational specification of `realloc`. -/
inductive ReallocSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  /-- `realloc(NULL, n)` is `malloc(n)`. -/
  | null (n : I64) (m : Mem) (v : Val) (m' : Mem) :
      ExtcallMallocSem ge [.Vlong n] m E0 v m' →
      ReallocSem ge [Val.Vnullptr, .Vlong n] m E0 v m'
  /-- `realloc(p, n)`: read the old size, `malloc(n)`, copy `min sz n` bytes,
  `free(p)`. -/
  | move (b : Block) (lo sz : Ptrofs) (n : I64) (m mA : Mem) (b' : Block) (vc : Val)
      (mB mC : Mem) :
      Mem.load MemoryChunk.Mptr m b (Ptrofs.unsigned lo - MemoryChunk.Mptr.size) =
        some (Val.Vptrofs sz) →
      ExtcallMallocSem ge [.Vlong n] m E0 (.Vptr b' Ptrofs.zero) mA →
      ExtcallMemcpySem (min (Ptrofs.unsigned sz) (Wrd.unsigned n)) 1 ge
        [.Vptr b' Ptrofs.zero, .Vptr b lo] mA E0 vc mB →
      ExtcallFreeSem ge [.Vptr b lo] mB E0 .Vundef mC →
      ReallocSem ge [.Vptr b lo, .Vlong n] m E0 (.Vptr b' Ptrofs.zero) mC

/-- The table entry. -/
def reallocSpec : FunSpec := ⟨"realloc", reallocSig, ReallocSem⟩

/-! ## Independence from the symbol environment -/

/-- A semantics that does not look at its symbol environment. -/
def GeIndep (sem : ExtcallSem) : Prop :=
  ∀ ge ge' vargs m t v m', sem ge vargs m t v m' → sem ge' vargs m t v m'

theorem malloc_geIndep : GeIndep ExtcallMallocSem := by
  intro _ _ _ _ _ _ _ h; cases h; constructor <;> assumption

theorem free_geIndep : GeIndep ExtcallFreeSem := by
  intro _ _ _ _ _ _ _ h; cases h
  · constructor <;> assumption
  · exact .extcall_free_sem_null _

theorem memcpy_geIndep (sz al : Int) : GeIndep (ExtcallMemcpySem sz al) := by
  intro _ _ _ _ _ _ _ h; cases h; constructor <;> assumption

/-- A symbol environment with no symbols. -/
def emptySenv : Senv where
  findSymbol _ := none
  publicSymbol _ := false
  invertSymbol _ := none
  blockIsVolatile _ := false
  nextBlock := 1

theorem symbolsInject_emptySenv (f : MemInj) : Senv.SymbolsInject f emptySenv emptySenv where
  publicSymbols _ := rfl
  mappedSymbols _ _ _ _ _ h := nomatch h
  publicMapped _ _ h := nomatch h
  volatileSymbols _ _ _ _ := rfl

/-! ## Composition of injection post-conditions -/

/-- The conclusion of `ExtcallInjectWf`, without the target transition and
the result. -/
def InjPost (f : MemInj) (m₁ m₁' : Mem) (f' : MemInj) (m₂ m₂' : Mem) : Prop :=
  Mem.Inject f' m₂ m₂' ∧ Mem.UnchangedOn (Mem.LocUnmapped f) m₁ m₂ ∧
    Mem.UnchangedOn (Mem.LocOutOfReach f m₁) m₁' m₂' ∧ MemInj.Incr f f' ∧
    Mem.InjectSeparated f f' m₁ m₁' ∧ Mem.Wf m₂ ∧ Mem.Wf m₂'

/-- `ExtcallInjectWf` for a semantics independent of the symbol environment,
without the symbol premise. -/
theorem injectWf_geIndep {sem : ExtcallSem} (hind : GeIndep sem) (h : ExtcallInjectWf sem)
    {ge₁ ge₂ : Senv} {vargs₁ : List Val} {m₁ : Mem} {t : Trace} {vres₁ : Val} {m₂ : Mem}
    {f : MemInj} {m₁' : Mem} {vargs₂ : List Val}
    (hcall : sem ge₁ vargs₁ m₁ t vres₁ m₂) (hinj : Mem.Inject f m₁ m₁')
    (hargs : Val.InjectList f vargs₁ vargs₂) (hwf : Mem.Wf m₁) (hwf' : Mem.Wf m₁') :
    ∃ f' vres₂ m₂', sem ge₂ vargs₂ m₁' t vres₂ m₂' ∧ Val.Inject f' vres₁ vres₂ ∧
      InjPost f m₁ m₁' f' m₂ m₂' := by
  obtain ⟨f', vres₂, m₂', hcall₂, hv, hrest⟩ :=
    h emptySenv emptySenv vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ (symbolsInject_emptySenv f)
      (hind _ _ _ _ _ _ _ hcall) hinj hargs hwf hwf'
  exact ⟨f', vres₂, m₂', hind _ _ _ _ _ _ _ hcall₂, hv, hrest⟩

theorem unchangedOn_trans_valid {P Q : Mem.LocPred} {m₁ m₂ m₃ : Mem}
    (h₁ : Mem.UnchangedOn P m₁ m₂) (h₂ : Mem.UnchangedOn Q m₂ m₃)
    (hPQ : ∀ b ofs, P b ofs → Mem.validBlock m₁ b = true → Q b ofs) :
    Mem.UnchangedOn P m₁ m₃ := by
  have h₁' : Mem.UnchangedOn (fun b ofs => P b ofs ∧ Mem.validBlock m₁ b = true) m₁ m₂ :=
    Mem.unchangedOn_mono h₁ (fun _ _ h _ => h.1)
  have h₂' : Mem.UnchangedOn (fun b ofs => P b ofs ∧ Mem.validBlock m₁ b = true) m₂ m₃ :=
    Mem.unchangedOn_mono h₂ (fun b ofs h _ => hPQ b ofs h.1 h.2)
  exact Mem.unchangedOn_mono (Mem.unchangedOn_trans h₁' h₂') (fun _ _ h hv => ⟨h, hv⟩)

theorem validBlock_false_of_unchangedOn {P : Mem.LocPred} {m m' : Mem}
    (h : Mem.UnchangedOn P m m') {b : Block} (hb : Mem.validBlock m' b = false) :
    Mem.validBlock m b = false := by
  cases hv : Mem.validBlock m b with
  | false => rfl
  | true => rw [Mem.validBlock_unchangedOn h hv] at hb; cases hb

/-- Two injection steps compose, given that the first source step does not
increase maximal permissions of valid blocks. -/
theorem InjPost.trans {f f₁ f₂ : MemInj} {m₁ m₁' m₂ m₂' m₃ m₃' : Mem}
    (hinj : Mem.Inject f m₁ m₁')
    (hmax : ∀ b ofs p, Mem.validBlock m₁ b = true →
      Mem.perm m₂ b ofs .Max p = true → Mem.perm m₁ b ofs .Max p = true)
    (h₁ : InjPost f m₁ m₁' f₁ m₂ m₂') (h₂ : InjPost f₁ m₂ m₂' f₂ m₃ m₃') :
    InjPost f m₁ m₁' f₂ m₃ m₃' := by
  obtain ⟨_, hu₁, hu₁', hincr₁, hsep₁, _, _⟩ := h₁
  obtain ⟨hinj₂, hu₂, hu₂', hincr₂, hsep₂, hwf₃, hwf₃'⟩ := h₂
  refine ⟨hinj₂, ?_, ?_, MemInj.incr_trans hincr₁ hincr₂, ?_, hwf₃, hwf₃'⟩
  · refine unchangedOn_trans_valid hu₁ hu₂ ?_
    intro b ofs hun hv
    show f₁ b = none
    cases hf : f₁ b with
    | none => rfl
    | some p =>
        have := (hsep₁ b p.1 p.2 hun hf).1
        rw [hv] at this; cases this
  · refine unchangedOn_trans_valid hu₁' hu₂' ?_
    intro b ofs hout hv b₀ δ hf₁
    cases hf : f b₀ with
    | some p =>
        obtain ⟨b'', δ''⟩ := p
        have h' := hincr₁ _ _ _ hf
        rw [h'] at hf₁
        cases hf₁
        have hp := hout b₀ δ hf
        have hvb := Mem.validBlock_inject_source hinj hf
        cases hq : Mem.perm m₂ b₀ (ofs - δ) .Max .Nonempty with
        | false => rfl
        | true => rw [hmax _ _ _ hvb hq] at hp; cases hp
    | none =>
        have := (hsep₁ b₀ b δ hf hf₁).2
        rw [hv] at this; cases this
  · intro b b₂ δ hf hf₂
    cases hf₁ : f₁ b with
    | none =>
        obtain ⟨h1, h2⟩ := hsep₂ b b₂ δ hf₁ hf₂
        exact ⟨validBlock_false_of_unchangedOn hu₁ h1, validBlock_false_of_unchangedOn hu₁' h2⟩
    | some p =>
        obtain ⟨x, y⟩ := p
        have h' := hincr₂ _ _ _ hf₁
        rw [h'] at hf₂
        cases hf₂
        exact hsep₁ b _ _ hf hf₁

/-! ## Composition of the memory-only properties -/

/-- The memory-only properties of one transition from `m` to `m'`. -/
structure MemStep (m m' : Mem) : Prop where
  nextblock : m.nextblock ≤ m'.nextblock
  wf : Mem.Wf m → Mem.Wf m'
  maxPerm : ∀ b ofs p, Mem.validBlock m b = true →
    Mem.perm m' b ofs .Max p = true → Mem.perm m b ofs .Max p = true
  readonly : ∀ b ofs size bytes, Mem.Wf m → Mem.validBlock m b = true →
    Mem.loadbytes m' b ofs size = some bytes →
    (∀ i, ofs ≤ i → i < ofs + size → Mem.perm m b i .Max .Writable = false) →
    Mem.loadbytes m b ofs size = some bytes

theorem MemStep.of {sem : ExtcallSem} (hnb : ExtcallNextblock sem) (hwf : ExtcallPreservesWf sem)
    (hmax : ExtcallMaxPerm sem) (hro : ExtcallReadonly sem) {ge : Senv} {vargs : List Val}
    {m : Mem} {t : Trace} {v : Val} {m' : Mem} (h : sem ge vargs m t v m') : MemStep m m' where
  nextblock := hnb _ _ _ _ _ _ h
  wf := hwf _ _ _ _ _ _ h
  maxPerm := hmax _ _ _ _ _ _ h
  readonly b ofs size bytes hw hv hl hp := hro _ _ _ _ _ _ b ofs size bytes h hw hv hl hp

theorem validBlock_mono {m m' : Mem} (h : m.nextblock ≤ m'.nextblock) {b : Block}
    (hb : Mem.validBlock m b = true) : Mem.validBlock m' b = true := by
  unfold Mem.validBlock at hb ⊢
  simp only [decide_eq_true_eq] at hb ⊢
  exact Nat.lt_of_lt_of_le hb h

theorem MemStep.trans {m₁ m₂ m₃ : Mem} (h₁ : MemStep m₁ m₂) (h₂ : MemStep m₂ m₃) :
    MemStep m₁ m₃ where
  nextblock := Nat.le_trans h₁.nextblock h₂.nextblock
  wf hw := h₂.wf (h₁.wf hw)
  maxPerm b ofs p hv hp :=
    h₁.maxPerm b ofs p hv (h₂.maxPerm b ofs p (validBlock_mono h₁.nextblock hv) hp)
  readonly b ofs size bytes hw hv hl hp := by
    refine h₁.readonly b ofs size bytes hw hv ?_ hp
    refine h₂.readonly b ofs size bytes (h₁.wf hw) (validBlock_mono h₁.nextblock hv) hl ?_
    intro i hlo hhi
    cases hq : Mem.perm m₂ b i .Max .Writable with
    | false => rfl
    | true =>
        have h' := h₁.maxPerm b i _ hv hq
        rw [hp i hlo hhi] at h'; cases h'

theorem mallocStep {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val} {m' : Mem}
    (h : ExtcallMallocSem ge vargs m t v m') : MemStep m m' :=
  MemStep.of extcallMallocSem_nextblock extcallMallocSem_preservesWf extcallMallocSem_maxPerm
    extcallMallocSemReadonly h

theorem freeStep {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val} {m' : Mem}
    (h : ExtcallFreeSem ge vargs m t v m') : MemStep m m' :=
  MemStep.of extcallFreeSem_nextblock extcallFreeSem_preservesWf extcallFreeSem_maxPerm
    extcallFreeSemReadonly h

theorem memcpyStep {sz al : Int} {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val}
    {m' : Mem} (h : ExtcallMemcpySem sz al ge vargs m t v m') : MemStep m m' :=
  MemStep.of (extcallMemcpySem_nextblock sz al) (extcallMemcpySem_preservesWf sz al)
    (extcallMemcpySem_maxPerm sz al) (extcallMemcpySemReadonly sz al) h

theorem reallocStep {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val} {m' : Mem}
    (h : ReallocSem ge vargs m t v m') : MemStep m m' := by
  cases h with
  | null _ _ _ _ hm => exact mallocStep hm
  | move _ _ _ _ _ _ _ _ _ _ _ hm hc hf =>
      exact (mallocStep hm).trans ((memcpyStep hc).trans (freeStep hf))

/-! ## Values -/

theorem vptrofs_eq (sz : Ptrofs) : Val.Vptrofs sz = .Vlong (Ptrofs.toInt64 sz) := rfl

theorem vnullptr_eq : Val.Vnullptr = .Vlong 0 := rfl

theorem vlong_eq_vptrofs (n : I64) : Val.Vlong n = Val.Vptrofs (Ptrofs.ofInt64 n) := by
  rw [vptrofs_eq, Ptrofs.to_int64_of_int64]

theorem inject_vlong {f : MemInj} {n : I64} {v : Val} (h : Val.Inject f (.Vlong n) v) :
    v = .Vlong n := by
  cases h; rfl

theorem lessdef_vlong {n : I64} {v : Val} (h : Val.Lessdef (.Vlong n) v) : v = .Vlong n := by
  cases h; rfl

theorem lessdef_vptr {b : Block} {o : Ptrofs} {v : Val} (h : Val.Lessdef (.Vptr b o) v) :
    v = .Vptr b o := by
  cases h; rfl

theorem permNonempty_of {m : Mem} {b : Block} {ofs : Int} {k : PermKind} {p : Permission}
    (hp : Mem.perm m b ofs k p = true) : Mem.perm m b ofs k .Nonempty = true := by
  unfold Mem.perm permOrder' Permission.order Permission.rank at hp ⊢
  cases hacc : PMap.get b m.memAccess ofs k with
  | none => simp [hacc] at hp
  | some q => cases q <;> cases p <;> simp_all

/-- The size header read by `free`/`realloc` is read at the injected address
in the target memory. -/
theorem header_inject {f : MemInj} {m₁ tm₁ : Mem} {b tb : Block} {lo tlo sz : Ptrofs}
    {δ : Int} (hwf : Mem.Wf m₁) (hinj : Mem.Inject f m₁ tm₁) (hm : f b = some (tb, δ))
    (hoff : tlo = Ptrofs.add lo (Ptrofs.repr δ))
    (hload : Mem.load MemoryChunk.Mptr m₁ b (Ptrofs.unsigned lo - MemoryChunk.Mptr.size) =
      some (Val.Vptrofs sz)) :
    Mem.load MemoryChunk.Mptr tm₁ tb (Ptrofs.unsigned tlo - MemoryChunk.Mptr.size) =
      some (Val.Vptrofs sz) := by
  have hptrsize : MemoryChunk.Mptr.size = 8 := rfl
  have hloadCur : Mem.rangePerm m₁ b
      (Ptrofs.unsigned lo - MemoryChunk.Mptr.size)
      (Ptrofs.unsigned lo - MemoryChunk.Mptr.size + MemoryChunk.Mptr.size)
      .Cur .Readable = true := by
    unfold Mem.load at hload
    split at hload
    · rename_i hva
      simp only [Mem.validAccess, Bool.and_eq_true] at hva
      exact hva.1
    · contradiction
  have hloadMax := hwf.cur_range_implies_max hloadCur
  have hlast : Mem.perm m₁ b (Ptrofs.unsigned lo - 1) .Max .Nonempty = true :=
    permNonempty_of (rangePermAt hloadMax (by omega) (by omega))
  have haddr := Mem.address_inject hinj lo hm (Or.inr hlast)
  obtain ⟨tv, htload, htv⟩ := Mem.load_inject hinj hm hloadMax hload
  rw [vptrofs_eq] at htv
  have htvEq := inject_vlong htv
  subst htvEq
  rw [hoff, haddr]
  have heq : Ptrofs.unsigned lo + δ - MemoryChunk.Mptr.size =
      Ptrofs.unsigned lo - MemoryChunk.Mptr.size + δ := by omega
  rw [heq, htload]
  rfl

/-! ## The properties -/

theorem realloc_geIndep : GeIndep ReallocSem := by
  intro _ _ _ _ _ _ _ h
  cases h with
  | null n _ _ _ hm => exact .null n _ _ _ (malloc_geIndep _ _ _ _ _ _ _ hm)
  | move b lo sz n _ mA b' vc mB _ hh hm hc hf =>
      exact .move b lo sz n _ mA b' vc mB _ hh (malloc_geIndep _ _ _ _ _ _ _ hm)
        (memcpy_geIndep _ _ _ _ _ _ _ _ _ hc) (free_geIndep _ _ _ _ _ _ _ hf)

theorem realloc_injectWf : ExtcallInjectWf ReallocSem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f tm₁ vargs₂ _ hcall hinj hargs hwf htwf
  cases hcall with
  | null n _ _ _ hmal =>
      cases hargs with
      | cons hp htl =>
          rw [vnullptr_eq] at hp
          have hx := inject_vlong hp
          subst hx
          cases htl with
          | cons hn hnil =>
              cases hnil
              have hn' := inject_vlong hn
              subst hn'
              obtain ⟨f', v₂, tm₂, hcall₂, hv, hrest⟩ :=
                injectWf_geIndep (ge₂ := ge₂) malloc_geIndep extcallMallocSem_inject_wf hmal hinj
                  (.cons (.long n) .nil) hwf htwf
              exact ⟨f', v₂, tm₂, .null n tm₁ v₂ tm₂ hcall₂, hv, hrest⟩
  | move b lo sz n _ mA b' vc mB _ hhdr hmal hcpy hfree =>
      cases hargs with
      | cons hp htl =>
          cases hp with
          | ptr _ _ tb tlo δ hm hoff =>
              cases htl with
              | cons hn hnil =>
                  cases hnil
                  have hn' := inject_vlong hn
                  subst hn'
                  have hthdr := header_inject hwf hinj hm hoff hhdr
                  obtain ⟨fA, vA, tmA, htmal, hvA, hpostA⟩ :=
                    injectWf_geIndep (ge₂ := ge₂) malloc_geIndep extcallMallocSem_inject_wf hmal
                      hinj (.cons (.long n) .nil) hwf htwf
                  obtain ⟨tb', hvAeq⟩ : ∃ tb', vA = .Vptr tb' Ptrofs.zero := by
                    cases htmal; exact ⟨_, rfl⟩
                  subst hvAeq
                  have hinjA := hpostA.1
                  have hincrA := hpostA.2.2.2.1
                  obtain ⟨fB, vB, tmB, htcpy, _, hpostB⟩ :=
                    injectWf_geIndep (ge₂ := ge₂) (memcpy_geIndep _ _)
                      (extcallMemcpySem_inject_wf _ 1) hcpy hinjA
                      (.cons hvA (.cons (Val.inject_incr hincrA (.ptr _ _ _ _ _ hm hoff)) .nil))
                      hpostA.2.2.2.2.2.1 hpostA.2.2.2.2.2.2
                  have hincrB := hpostB.2.2.2.1
                  obtain ⟨fC, vC, tmC, htfree, _, hpostC⟩ :=
                    injectWf_geIndep (ge₂ := ge₂) free_geIndep extcallFreeSem_inject_wf hfree
                      hpostB.1
                      (.cons (Val.inject_incr (MemInj.incr_trans hincrA hincrB)
                        (.ptr _ _ _ _ _ hm hoff)) .nil)
                      hpostB.2.2.2.2.2.1 hpostB.2.2.2.2.2.2
                  have hvCeq : vC = .Vundef := by cases htfree <;> rfl
                  subst hvCeq
                  have hincrC := hpostC.2.2.2.1
                  have hpost : InjPost f m₁ tm₁ fC m₂ tmC :=
                    InjPost.trans hinj (mallocStep hmal).maxPerm hpostA
                      (InjPost.trans hinjA (memcpyStep hcpy).maxPerm hpostB hpostC)
                  refine ⟨fC, .Vptr tb' Ptrofs.zero, tmC,
                    .move tb tlo sz n tm₁ tmA tb' vB tmB tmC hthdr htmal htcpy htfree,
                    Val.inject_incr (MemInj.incr_trans hincrB hincrC) hvA, hpost⟩

theorem realloc_memExtends : ExtcallMemExtends ReallocSem := by
  intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
  cases hcall with
  | null n _ _ _ hmal =>
      cases hargs with
      | cons hp htl =>
          rw [vnullptr_eq] at hp
          have hx := lessdef_vlong hp
          subst hx
          cases htl with
          | cons hn hnil =>
              cases hnil
              have hn' := lessdef_vlong hn
              subst hn'
              obtain ⟨v₂, m₂', h₂, hv, hext'⟩ :=
                extcallMallocSemMemExtends ge _ m₁ E0 res m₂ m₁' [.Vlong n] hmal hext
                  (.cons (.refl _) .nil)
              exact ⟨v₂, m₂', .null n m₁' v₂ m₂' h₂, hv, hext'⟩
  | move b lo sz n _ mA b' vc mB _ hhdr hmal hcpy hfree =>
      cases hargs with
      | cons hp htl =>
          have hp' := lessdef_vptr hp
          subst hp'
          cases htl with
          | cons hn hnil =>
              cases hnil
              have hn' := lessdef_vlong hn
              subst hn'
              obtain ⟨hv', hthdr, hhv⟩ := Mem.loadExtends hext hhdr
              rw [vptrofs_eq] at hhv
              have hhv' := lessdef_vlong hhv
              rw [← vptrofs_eq] at hhv'
              subst hhv'
              obtain ⟨vA, tmA, htmal, hvA, hextA⟩ :=
                extcallMallocSemMemExtends ge _ m₁ E0 _ mA m₁' [.Vlong n] hmal hext
                  (.cons (.refl _) .nil)
              have hvA' := lessdef_vptr hvA
              subst hvA'
              obtain ⟨vB, tmB, htcpy, _, hextB⟩ :=
                extcallMemcpySemMemExtends _ 1 ge _ mA E0 vc mB tmA
                  [.Vptr b' Ptrofs.zero, .Vptr b lo] hcpy hextA (.cons (.refl _) (.cons (.refl _) .nil))
              obtain ⟨vC, tmC, htfree, _, hextC⟩ :=
                extcallFreeSemMemExtends ge _ mB E0 _ m₂ tmB [.Vptr b lo] hfree hextB
                  (.cons (.refl _) .nil)
              have hvCeq : vC = .Vundef := by cases htfree <;> rfl
              subst hvCeq
              exact ⟨_, tmC, .move b lo sz n m₁' tmA b' vB tmB tmC hthdr htmal htcpy htfree,
                .refl _, hextC⟩

theorem realloc_determ : SemDeterminate ReallocSem := by
  intro ge vargs m t₁ v₁ m₁ t₂ v₂ m₂ h₁ h₂
  cases h₁ with
  | null n _ _ _ hm₁ =>
      cases h₂ with
      | null _ _ _ _ hm₂ => exact malloc_determ (ge := ge) _ _ _ _ _ _ _ _ hm₁ hm₂
  | move b lo sz n _ mA b' vc mB _ hh hm hc hf =>
      cases h₂ with
      | move _ _ sz₂ _ _ mA₂ b'₂ vc₂ mB₂ _ hh₂ hm₂ hc₂ hf₂ =>
          rw [hh] at hh₂
          have hsz : sz = sz₂ := by
            have := Option.some.inj hh₂
            rw [vptrofs_eq, vptrofs_eq] at this
            have h' := congrArg Ptrofs.ofInt64 (Val.Vlong.inj this)
            rwa [Ptrofs.of_int64_to_int64, Ptrofs.of_int64_to_int64] at h'
          subst hsz
          obtain ⟨_, hv, hmA⟩ := malloc_determ (ge := ge) _ _ _ _ _ _ _ _ hm hm₂
          cases hv; subst hmA
          obtain ⟨_, _, hmB⟩ := memcpy_determ (ge := ge) _ 1 _ _ _ _ _ _ _ _ hc hc₂
          subst hmB
          obtain ⟨_, _, hmC⟩ := free_determ (ge := ge) _ _ _ _ _ _ _ _ hf hf₂
          exact ⟨rfl, rfl, hmC⟩

theorem reallocSem_props : FunPropsDet ReallocSem reallocSig where
  nextblock _ _ _ _ _ _ h := (reallocStep h).nextblock
  inject := realloc_injectWf
  preservesWf _ _ _ _ _ _ h := (reallocStep h).wf
  wellTyped := by
    intro _ _ _ _ _ _ h
    cases h with
    | null _ _ _ _ hm => cases hm; rfl
    | move => rfl
  maxPerm _ _ _ _ _ _ h := (reallocStep h).maxPerm
  readonly _ _ _ _ _ _ b ofs size bytes h := (reallocStep h).readonly b ofs size bytes
  memExtends := realloc_memExtends
  singleEvents := by
    intro _ _ _ _ _ _ h
    cases h <;> simp [E0]
  determinate := realloc_determ

/-! ## Executable version -/

/-- `EF_malloc` on a `Vlong` size. -/
def mallocExec (n : I64) (m : Mem) : Option (Val × Mem) :=
  let a := Mem.alloc m (-MemoryChunk.Mptr.size) (Ptrofs.unsigned (Ptrofs.ofInt64 n))
  (Mem.store MemoryChunk.Mptr a.1 a.2 (-MemoryChunk.Mptr.size)
    (Val.Vptrofs (Ptrofs.ofInt64 n))).map (fun m' => (.Vptr a.2 Ptrofs.zero, m'))

theorem mallocExec_sound {n : I64} {m : Mem} {v : Val} {m' : Mem}
    (h : mallocExec n m = some (v, m')) (ge : Senv) :
    ExtcallMallocSem ge [.Vlong n] m E0 v m' := by
  unfold mallocExec at h
  cases hs : Mem.store MemoryChunk.Mptr
      (Mem.alloc m (-MemoryChunk.Mptr.size) (Ptrofs.unsigned (Ptrofs.ofInt64 n))).1
      (Mem.alloc m (-MemoryChunk.Mptr.size) (Ptrofs.unsigned (Ptrofs.ofInt64 n))).2
      (-MemoryChunk.Mptr.size) (Val.Vptrofs (Ptrofs.ofInt64 n)) with
  | none => simp only [hs, Option.map_none] at h; cases h
  | some m'' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [vlong_eq_vptrofs]
      exact .extcall_malloc_sem_intro _ m _ _ _ rfl hs

theorem mallocExec_complete {ge : Senv} {n : I64} {m : Mem} {t : Trace} {v : Val} {m' : Mem}
    (h : ExtcallMallocSem ge [.Vlong n] m t v m') : t = E0 ∧ mallocExec n m = some (v, m') := by
  generalize hva : [Val.Vlong n] = va at h
  cases h with
  | extcall_malloc_sem_intro sz _ ma b _ ha hs =>
      have hsz : sz = Ptrofs.ofInt64 n := by
        have h1 := (List.cons.inj hva).1
        rw [vptrofs_eq] at h1
        rw [Val.Vlong.inj h1, Ptrofs.of_int64_to_int64]
      subst hsz
      refine ⟨rfl, ?_⟩
      unfold mallocExec
      simp only [ha, hs, Option.map_some]

/-- The builtin `memcpy` with alignment `1`, `sz ≥ 0`. -/
def copyExec (sz : Int) (bd : Block) (od : Ptrofs) (bs : Block) (os : Ptrofs) (m : Mem) :
    Option Mem :=
  if 0 ≤ sz ∧ (bs ≠ bd ∨ Ptrofs.unsigned os = Ptrofs.unsigned od ∨
      Ptrofs.unsigned os + sz ≤ Ptrofs.unsigned od ∨
      Ptrofs.unsigned od + sz ≤ Ptrofs.unsigned os) then
    match Mem.loadbytes m bs (Ptrofs.unsigned os) sz with
    | some bytes => Mem.storebytes m bd (Ptrofs.unsigned od) bytes
    | none => none
  else none

theorem zdivides_one (z : Int) : zdivides 1 z = true := by
  simp [zdivides, zmod, Int.fmod_eq_emod]

theorem copyExec_sound {sz : Int} {bd : Block} {od : Ptrofs} {bs : Block} {os : Ptrofs}
    {m m' : Mem} (h : copyExec sz bd od bs os m = some m') (ge : Senv) :
    ExtcallMemcpySem sz 1 ge [.Vptr bd od, .Vptr bs os] m E0 .Vundef m' := by
  unfold copyExec at h
  split at h
  · rename_i hc
    cases hl : Mem.loadbytes m bs (Ptrofs.unsigned os) sz with
    | none => simp [hl] at h
    | some bytes =>
        simp only [hl] at h
        exact .extcall_memcpy_sem_intro bd od bs os m bytes m' (Or.inl rfl) hc.1
          (zdivides_one _) (fun _ => zdivides_one _) (fun _ => zdivides_one _) hc.2 hl h
  · cases h

theorem copyExec_complete {sz : Int} {ge : Senv} {bd : Block} {od : Ptrofs} {bs : Block}
    {os : Ptrofs} {m : Mem} {t : Trace} {v : Val} {m' : Mem}
    (h : ExtcallMemcpySem sz 1 ge [.Vptr bd od, .Vptr bs os] m t v m') :
    t = E0 ∧ v = .Vundef ∧ copyExec sz bd od bs os m = some m' := by
  cases h with
  | extcall_memcpy_sem_intro _ _ _ _ _ bytes _ _ hsz _ _ _ hno hl hs =>
      refine ⟨rfl, rfl, ?_⟩
      unfold copyExec
      rw [if_pos ⟨hsz, hno⟩, hl]
      exact hs

/-- `EF_free` on a pointer. -/
def freeExec (b : Block) (lo : Ptrofs) (m : Mem) : Option Mem :=
  match Mem.load MemoryChunk.Mptr m b (Ptrofs.unsigned lo - MemoryChunk.Mptr.size) with
  | some (.Vlong szl) =>
      Mem.free m b (Ptrofs.unsigned lo - MemoryChunk.Mptr.size)
        (Ptrofs.unsigned lo + Ptrofs.unsigned (Ptrofs.ofInt64 szl))
  | _ => none

theorem freeExec_sound {b : Block} {lo : Ptrofs} {m m' : Mem}
    (h : freeExec b lo m = some m') (ge : Senv) :
    ExtcallFreeSem ge [.Vptr b lo] m E0 .Vundef m' := by
  unfold freeExec at h
  split at h
  · rename_i szl hl
    refine .extcall_free_sem_ptr b lo (Ptrofs.ofInt64 szl) m m' ?_ h
    rw [hl, ← vlong_eq_vptrofs]
  · cases h

theorem freeExec_complete {ge : Senv} {b : Block} {lo : Ptrofs} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : ExtcallFreeSem ge [.Vptr b lo] m t v m') :
    t = E0 ∧ v = .Vundef ∧ freeExec b lo m = some m' := by
  generalize hva : [Val.Vptr b lo] = va at h
  cases h with
  | extcall_free_sem_ptr b₁ lo₁ sz _ _ hl hf =>
      simp only [List.cons.injEq, Val.Vptr.injEq, and_true] at hva
      obtain ⟨rfl, rfl⟩ := hva
      refine ⟨rfl, rfl, ?_⟩
      unfold freeExec
      rw [hl, vptrofs_eq]
      simp only [Ptrofs.of_int64_to_int64]
      exact hf
  | extcall_free_sem_null =>
      rw [vnullptr_eq] at hva
      simp at hva

/-- The executable `realloc`. -/
def reallocExec (vargs : List Val) (m : Mem) : Option (Val × Mem) :=
  match vargs with
  | [.Vlong z, .Vlong n] => if z = 0 then mallocExec n m else none
  | [.Vptr b lo, .Vlong n] =>
      match Mem.load MemoryChunk.Mptr m b (Ptrofs.unsigned lo - MemoryChunk.Mptr.size) with
      | some (.Vlong szl) =>
          match mallocExec n m with
          | some (.Vptr b' o', mA) =>
              match copyExec (min (Ptrofs.unsigned (Ptrofs.ofInt64 szl)) (Wrd.unsigned n))
                  b' o' b lo mA with
              | some mB => (freeExec b lo mB).map (fun mC => (.Vptr b' o', mC))
              | none => none
          | _ => none
      | _ => none
  | _ => none

theorem mallocExec_ptr {n : I64} {m : Mem} {v : Val} {m' : Mem}
    (h : mallocExec n m = some (v, m')) : ∃ b, v = .Vptr b Ptrofs.zero := by
  have := mallocExec_sound h emptySenv
  cases this; exact ⟨_, rfl⟩

theorem reallocExec_sound {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : reallocExec vargs m = some (v, m')) (ge : Senv) : ReallocSem ge vargs m E0 v m' := by
  unfold reallocExec at h
  split at h
  · rename_i z n
    split at h
    · rename_i hz
      subst hz
      exact .null n m v m' (mallocExec_sound h ge)
    · cases h
  · rename_i b lo n
    split at h
    · rename_i szl hl
      split at h
      · rename_i b' o' mA hmA
        obtain ⟨b'', hb⟩ := mallocExec_ptr hmA
        cases hb
        split at h
        · rename_i mB hmB
          cases hmC : freeExec b lo mB with
          | none => simp [hmC] at h
          | some mC =>
              simp only [hmC, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine .move b lo (Ptrofs.ofInt64 szl) n m mA b' .Vundef mB mC ?_
                (mallocExec_sound hmA ge) (copyExec_sound hmB ge) (freeExec_sound hmC ge)
              rw [hl, ← vlong_eq_vptrofs]
        · cases h
      · cases h
    · cases h
  · cases h

theorem reallocExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val}
    {m' : Mem} (h : ReallocSem ge vargs m t v m') :
    t = E0 ∧ reallocExec vargs m = some (v, m') := by
  cases h with
  | null n _ _ _ hm =>
      obtain ⟨_, he⟩ := mallocExec_complete hm
      refine ⟨rfl, ?_⟩
      rw [vnullptr_eq]
      simp only [reallocExec, if_true]
      exact he
  | move b lo sz n _ mA b' vc mB mC hh hm hc hf =>
      obtain ⟨_, he⟩ := mallocExec_complete hm
      obtain ⟨_, _, hc'⟩ := copyExec_complete hc
      obtain ⟨_, _, hf'⟩ := freeExec_complete hf
      refine ⟨rfl, ?_⟩
      rw [vptrofs_eq] at hh
      simp only [reallocExec, hh, he, Ptrofs.of_int64_to_int64, hc', hf', Option.map_some]

/-! ## Non-vacuity -/

/-- The value of an option known to be `some`. -/
def optGet {A : Type} : (o : Option A) → o.isSome = true → A
  | some a, _ => a
  | none, h => nomatch h

theorem eq_some_optGet {A : Type} (o : Option A) (h : o.isSome = true) :
    o = some (optGet o h) := by
  cases o with
  | some _ => rfl
  | none => nomatch h

/-- The block and offset of a pointer value. -/
def ptrOf : Val → Option (Block × Ptrofs)
  | .Vptr b o => some (b, o)
  | _ => none

theorem ptrOf_spec {v : Val} {b : Block} {o : Ptrofs} (h : ptrOf v = some (b, o)) :
    v = .Vptr b o := by
  cases v <;> simp [ptrOf] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- The two bytes `x`, `y` at offsets `0`, `1` of block `b`, if they are
bytes. -/
def twoBytes (m : Mem) (b : Block) : Option (Byte × Byte) :=
  match Mem.loadbytes m b 0 2 with
  | some [.Byte x, .Byte y] => some (x, y)
  | _ => none

theorem twoBytes_spec {m : Mem} {b : Block} {x y : Byte} (h : twoBytes m b = some (x, y)) :
    Mem.loadbytes m b 0 2 = some [.Byte x, .Byte y] := by
  unfold twoBytes at h
  split at h
  · rename_i x' y' hl; cases h; exact hl
  · cases h

/-- The bytes stored in the first block. -/
def bytesXY : List Memval := [.Byte 120, .Byte 121]

/-- `malloc(2)` (`EF_malloc`) on the empty memory. -/
def run1 : Option (Val × Mem) := mallocExec 2 Mem.empty
theorem run1_isSome : run1.isSome = true := by decide +kernel
theorem run1_ptr : ptrOf (optGet _ run1_isSome).1 = some (1, 0) := by decide +kernel
/-- The memory after `malloc(2)`. -/
def mem1 : Mem := (optGet _ run1_isSome).2

theorem run2_isSome : (Mem.storebytes mem1 1 0 bytesXY).isSome = true := by decide +kernel
/-- The memory after writing `120, 121` into the allocated block. -/
def mem2 : Mem := optGet _ run2_isSome

/-- `realloc(p, 4)` with `p` the block returned by `malloc(2)`. -/
def run3 : Option (Val × Mem) := reallocExec [.Vptr 1 0, .Vlong 4] mem2
theorem run3_isSome : run3.isSome = true := by decide +kernel
theorem run3_ptr : ptrOf (optGet _ run3_isSome).1 = some (2, 0) := by decide +kernel
/-- The memory after `realloc(p, 4)`. -/
def mem3 : Mem := (optGet _ run3_isSome).2

theorem mem3_bytes : twoBytes mem3 2 = some (120, 121) := by decide +kernel
theorem mem2_valid : Mem.validPointer mem2 1 0 = true := by decide +kernel
theorem mem3_freed : Mem.validPointer mem3 1 0 = false := by decide +kernel
theorem run4_isSome : (freeExec 2 0 mem3).isSome = true := by decide +kernel

/-- `realloc(NULL, 4)` on the same memory. -/
def run5 : Option (Val × Mem) := reallocExec [Val.Vnullptr, .Vlong 4] mem2
theorem run5_isSome : run5.isSome = true := by decide +kernel
theorem run5_ptr : ptrOf (optGet _ run5_isSome).1 = some (2, 0) := by decide +kernel

theorem mem2_wf : Mem.Wf mem2 := by
  have h1 : mallocExec 2 Mem.empty = some ((optGet _ run1_isSome).1, mem1) :=
    eq_some_optGet _ run1_isSome
  have hw1 := (mallocStep (mallocExec_sound h1 emptySenv)).wf Mem.wf_empty
  exact Mem.wf_storebytes hw1 (by decide) (eq_some_optGet _ run2_isSome)

/-- **Non-vacuity.**  On the empty memory, `EF_malloc` with size `2` returns
block `1`; after writing the bytes `120, 121` into it (memory `mem2`,
well-formed), `realloc(p, 4)` returns a pointer to a fresh block `2` that
holds the same two bytes; block `1` is no longer valid afterwards (it was
before); `EF_free` accepts the new pointer; and `realloc(NULL, 4)` returns a
fresh block as `EF_malloc` does. -/
theorem realloc_nonvacuous (ge : Senv) :
    ExtcallMallocSem ge [.Vlong 2] Mem.empty E0 (.Vptr 1 0) mem1 ∧
    Mem.storebytes mem1 1 0 bytesXY = some mem2 ∧ Mem.Wf mem2 ∧
    Mem.validPointer mem2 1 0 = true ∧
    ReallocSem ge [.Vptr 1 0, .Vlong 4] mem2 E0 (.Vptr 2 0) mem3 ∧
    Mem.Wf mem3 ∧
    Mem.loadbytes mem3 2 0 2 = some bytesXY ∧
    Mem.validPointer mem3 1 0 = false ∧
    (∃ m₄, ExtcallFreeSem ge [.Vptr 2 0] mem3 E0 .Vundef m₄) ∧
    (∃ m₅, ExtcallMallocSem ge [.Vlong 4] mem2 E0 (.Vptr 2 0) m₅ ∧
      ReallocSem ge [Val.Vnullptr, .Vlong 4] mem2 E0 (.Vptr 2 0) m₅) := by
  have h1 : mallocExec 2 Mem.empty = some ((optGet _ run1_isSome).1, mem1) :=
    eq_some_optGet _ run1_isSome
  rw [ptrOf_spec run1_ptr] at h1
  have h3 : reallocExec [.Vptr 1 0, .Vlong 4] mem2 = some ((optGet _ run3_isSome).1, mem3) :=
    eq_some_optGet _ run3_isSome
  rw [ptrOf_spec run3_ptr] at h3
  have hr3 := reallocExec_sound h3 ge
  have h5 := eq_some_optGet _ run5_isSome
  have hp5 := ptrOf_spec run5_ptr
  obtain ⟨m₄, h4⟩ := Option.isSome_iff_exists.mp run4_isSome
  have hr5 : ReallocSem ge [Val.Vnullptr, .Vlong 4] mem2 E0 (.Vptr 2 0)
      (optGet _ run5_isSome).2 := by
    have := reallocExec_sound (vargs := [Val.Vnullptr, .Vlong 4]) (m := mem2) (v := .Vptr 2 0)
      (m' := (optGet _ run5_isSome).2) (by rw [← hp5]; exact h5) ge
    exact this
  have hm5 : ExtcallMallocSem ge [.Vlong 4] mem2 E0 (.Vptr 2 0) (optGet _ run5_isSome).2 := by
    cases hr5 with
    | null _ _ _ _ hm => exact hm
  refine ⟨mallocExec_sound h1 ge, eq_some_optGet _ run2_isSome, mem2_wf, mem2_valid, hr3,
    (reallocStep hr3).wf mem2_wf, twoBytes_spec mem3_bytes, mem3_freed,
    ⟨m₄, freeExec_sound h4 ge⟩, ⟨_, hm5, hr5⟩⟩

end LibcRealloc
end SafeCompCert
