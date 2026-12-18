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
import CompCert.Common.MemoryAlignmentProof
import CompCert.Common.MemoryWf
import CompCert.Cfrontend.CopInjectProof

/-!
# `memcpy` as an external-call specification

C11 7.24.2.1: `void *memcpy(void * restrict s1, const void * restrict s2,
size_t n)` copies `n` characters from the object pointed to by `s2` into the
object pointed to by `s1`, and returns `s1`.  If copying takes place between
objects that overlap, the behavior is undefined.  C11 7.24.1p2: even when
`n` is zero, the pointer arguments must have valid values (7.1.4: not null,
not outside the address space).

The exporter compiles a call to `memcpy` declared by `<string.h>` on x86-64 to
`EF_external "memcpy" (sig (xptr xptr xlong) xptr (cc none f f))`
(`memcpySig`); the size is a run-time `Vlong`.  It is not mapped to the
builtin `EF_memcpy`, whose size is a compile-time constant.

`MemcpySem` is that behaviour on CompCert's memory model:

* the arguments are `Vptr bd od` (destination), `Vptr bs os` (source),
  `Vlong n` (size, read as `unsigned n`);
* both pointers are weakly valid (`Mem.weakValidPointer`: the byte at the
  offset or the byte just before it is nonempty), also when `n = 0`;
* the ranges `[os, os+n)` of `bs` and `[od, od+n)` of `bd` do not overlap
  (`NoOverlap`; always true when `n = 0`);
* the `n` source memvals are read with `Mem.loadbytes` (the range must be
  readable) and written at the destination with `Mem.storebytes` (the range
  must be writable);
* the result is `Vptr bd od`, no event.

The memvals are copied as they are (`Undef`, pointer fragments included), as
the builtin `ExtcallMemcpySem` does; nothing else in memory changes.  When a
premise fails there is no transition: the call is stuck, which counts as
unsafe.  Simplifications: a weakly valid pointer to a read-only object is
accepted as destination when `n = 0` (C11 7.1.4 calls it invalid); a pointer
one past the end of an object is accepted when `n = 0`.  Bounds are those of
CompCert blocks, not of C sub-objects: a copy may run from one struct member
into the next one inside the same block, as Csem's own pointer arithmetic
allows.

Every transition of `MemcpySem` is a transition of the builtin
`ExtcallMemcpySem (unsigned n) 1` with the result replaced by the
destination pointer (`toBuiltin`), and conversely under the extra premises
(`ofBuiltin`).  The obligations reuse the port's proofs for the builtin.

Results:

* `memcpySem_props : LibcExtSpec.FunPropsDet MemcpySem memcpySig`;
* `memcpyExec` with `memcpyExec_sound` / `memcpyExec_complete`;
* `memcpy_nonvacuous`: on a well-formed memory, `memcpy(p, p + 1, 1)` replaces
  the byte `0` at `p` with the byte `1`.
-/

namespace SafeCompCert
namespace LibcMemcpy

open CompCert
open ExternalDeterminacy
open LibcExtSpec

/-- The CompCert signature of `void *memcpy(void *, const void *, size_t)` on
x86-64, as produced by the exporter: `(sig (xptr xptr xlong) xptr (cc none f f))`. -/
def memcpySig : Signature := ⟨[.Xptr, .Xptr, .Xlong], .Xptr, ccDefault⟩

/-- The `n` bytes from offset `os` of block `bs` and the `n` bytes from
offset `od` of block `bd` are disjoint. -/
def NoOverlap (bd : Block) (od : Int) (bs : Block) (os : Int) (n : Int) : Prop :=
  bs ≠ bd ∨ os + n ≤ od ∨ od + n ≤ os

instance (bd : Block) (od : Int) (bs : Block) (os : Int) (n : Int) :
    Decidable (NoOverlap bd od bs os n) := by
  unfold NoOverlap; infer_instance

/-- The relational specification of `memcpy`. -/
inductive MemcpySem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | intro (bd : Block) (od : Ptrofs) (bs : Block) (os : Ptrofs) (n : I64) (m : Mem)
      (bytes : List Memval) (m' : Mem) :
      Mem.weakValidPointer m bd (Ptrofs.unsigned od) = true →
      Mem.weakValidPointer m bs (Ptrofs.unsigned os) = true →
      NoOverlap bd (Ptrofs.unsigned od) bs (Ptrofs.unsigned os) (Wrd.unsigned n) →
      Mem.loadbytes m bs (Ptrofs.unsigned os) (Wrd.unsigned n) = some bytes →
      Mem.storebytes m bd (Ptrofs.unsigned od) bytes = some m' →
      MemcpySem ge [.Vptr bd od, .Vptr bs os, .Vlong n] m E0 (.Vptr bd od) m'

/-- The table entry. -/
def memcpySpec : FunSpec := ⟨"memcpy", memcpySig, MemcpySem⟩

/-! ## Relation to the builtin `ExtcallMemcpySem` -/

theorem zdivides_one (z : Int) : zdivides 1 z = true := by
  simp [zdivides, zmod, Int.fmod_eq_emod]

theorem unsigned_nonneg64 (n : I64) : 0 ≤ Wrd.unsigned n := by
  unfold Wrd.unsigned; omega

theorem builtin_of {ge : Senv} {bd : Block} {od : Ptrofs} {bs : Block} {os : Ptrofs}
    {n : I64} {m : Mem} {bytes : List Memval} {m' : Mem}
    (hno : NoOverlap bd (Ptrofs.unsigned od) bs (Ptrofs.unsigned os) (Wrd.unsigned n))
    (hl : Mem.loadbytes m bs (Ptrofs.unsigned os) (Wrd.unsigned n) = some bytes)
    (hs : Mem.storebytes m bd (Ptrofs.unsigned od) bytes = some m') :
    ExtcallMemcpySem (Wrd.unsigned n) 1 ge [.Vptr bd od, .Vptr bs os] m E0 .Vundef m' := by
  refine .extcall_memcpy_sem_intro bd od bs os m bytes m' (Or.inl rfl)
    (by have := unsigned_nonneg64 n; omega) (zdivides_one _)
    (fun _ => zdivides_one _) (fun _ => zdivides_one _) ?_ hl hs
  rcases hno with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Every transition is a builtin `memcpy` transition. -/
theorem toBuiltin {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val} {m' : Mem}
    (h : MemcpySem ge vargs m t v m') :
    ∃ bd od bs os n, vargs = [.Vptr bd od, .Vptr bs os, .Vlong n] ∧ v = .Vptr bd od ∧
      t = E0 ∧
      ExtcallMemcpySem (Wrd.unsigned n) 1 ge [.Vptr bd od, .Vptr bs os] m E0 .Vundef m' := by
  cases h with
  | intro bd od bs os n m bytes m' _ _ hno hl hs =>
      exact ⟨bd, od, bs, os, n, rfl, rfl, rfl, builtin_of hno hl hs⟩

/-- A builtin `memcpy` transition is a transition, under the extra
premises. -/
theorem ofBuiltin {ge : Senv} {bd : Block} {od : Ptrofs} {bs : Block} {os : Ptrofs}
    {n : I64} {m : Mem} {t : Trace} {v : Val} {m' : Mem}
    (hvd : Mem.weakValidPointer m bd (Ptrofs.unsigned od) = true)
    (hvs : Mem.weakValidPointer m bs (Ptrofs.unsigned os) = true)
    (hno : NoOverlap bd (Ptrofs.unsigned od) bs (Ptrofs.unsigned os) (Wrd.unsigned n))
    (h : ExtcallMemcpySem (Wrd.unsigned n) 1 ge [.Vptr bd od, .Vptr bs os] m t v m') :
    MemcpySem ge [.Vptr bd od, .Vptr bs os, .Vlong n] m t (.Vptr bd od) m' := by
  cases h with
  | extcall_memcpy_sem_intro _ _ _ _ _ bytes _ _ _ _ _ _ _ hl hs =>
      exact .intro bd od bs os n m bytes m' hvd hvs hno hl hs

/-! ## Transport of the extra premises -/

theorem noOverlap_inject {f : MemInj} {m tm : Mem} (hwf : Mem.Wf m) (hinj : Mem.Inject f m tm)
    {bd tbd bs tbs : Block} {dd ds : Int} {od os n : Int}
    (hmd : f bd = some (tbd, dd)) (hms : f bs = some (tbs, ds))
    (hsrc : Mem.rangePerm m bs os (os + n) .Cur .Readable = true)
    (hdst : Mem.rangePerm m bd od (od + n) .Cur .Writable = true)
    (hno : NoOverlap bd od bs os n) :
    NoOverlap tbd (od + dd) tbs (os + ds) n := by
  by_cases hn : n ≤ 0
  · unfold NoOverlap; omega
  have hn : 0 < n := by omega
  have hsrcM := hwf.cur_range_implies_max (Mem.rangePermNonemptyOf hsrc)
  have hdstM := hwf.cur_range_implies_max (Mem.rangePermNonemptyOf hdst)
  have h4 := Mem.disjointOrEqualInject hinj hms hmd hsrcM hdstM hn
    (by rcases hno with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h)))
  rcases h4 with h | h | h | h
  · exact Or.inl h
  · -- equal target addresses: only possible in distinct target blocks
    by_cases htb : tbs = tbd
    · exfalso
      subst htb
      have hp₁ := Mem.rangePerm_first (by omega) hsrcM
      have hp₂ := Mem.rangePerm_first (by omega) hdstM
      by_cases hb : bs = bd
      · subst hb
        rw [hms] at hmd
        have hd : ds = dd := congrArg Prod.snd (Option.some.inj hmd)
        subst hd
        rcases hno with h' | h' | h'
        · exact h' rfl
        · omega
        · omega
      · rcases hinj.noOverlap bs tbs ds bd tbs dd os od hb hms hmd hp₁ hp₂ with h' | h'
        · exact h' rfl
        · exact h' h
    · exact Or.inl htb
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem weakValidPointer_extends {m tm : Mem} (h : Mem.Extends m tm) {b : Block} {ofs : Int}
    (hv : Mem.weakValidPointer m b ofs = true) : Mem.weakValidPointer tm b ofs = true := by
  simp only [Mem.weakValidPointer, Bool.or_eq_true] at hv ⊢
  rcases hv with hv | hv
  · exact .inl (Mem.validPointerExtends h hv)
  · exact .inr (Mem.validPointerExtends h hv)

theorem loadbytes_rangePerm {m : Mem} {b : Block} {ofs n : Int} {bytes : List Memval}
    (h : Mem.loadbytes m b ofs n = some bytes) :
    Mem.rangePerm m b ofs (ofs + n) .Cur .Readable = true := by
  unfold Mem.loadbytes at h
  split at h
  · assumption
  · contradiction

/-! ## The obligations -/

theorem memcpy_injectWf : ExtcallInjectWf MemcpySem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ hs hcall hm hargs hwf hwf'
  cases hcall with
  | intro bd od bs os n m bytes m' hvd hvs hno hl hst =>
  cases hargs with
  | cons hd ht =>
  cases ht with
  | cons hsrc ht =>
  cases ht with
  | cons hn hnil =>
  cases hnil
  cases hn
  cases hd with
  | ptr _ _ tbd tod dd hmd hod =>
  cases hsrc with
  | ptr _ _ tbs tos ds hms hos =>
  obtain ⟨f', v₂, m₂', hb', _, hinj', hu₁, hu₂, hincr, hsep, hw₂, hw₂'⟩ :=
    extcallMemcpySem_inject_wf (Wrd.unsigned n) 1 ge₁ ge₂ _ m₁ _ _ m₂ f m₁' _ hs
      (builtin_of hno hl hst) hm (.cons (.ptr _ _ _ _ _ hmd hod) (.cons (.ptr _ _ _ _ _ hms hos) .nil))
      hwf hwf'
  have hvd' := Mem.weakValidPointer_inject hwf hm hmd hod hvd
  have hvs' := Mem.weakValidPointer_inject hwf hm hms hos hvs
  have hlen := Mem.loadbytes_length hl
  have hlenZ : (bytes.length : Int) = Wrd.unsigned n := by
    rw [hlen]; exact Int.toNat_of_nonneg (unsigned_nonneg64 n)
  have hdstW := Mem.storebytes_rangePerm hst
  rw [hlenZ] at hdstW
  have haddr : ∀ {b tb : Block} {d : Int} (o to : Ptrofs), f b = some (tb, d) →
      to = Ptrofs.add o (Ptrofs.repr d) →
      Mem.weakValidPointer m₁ b (Ptrofs.unsigned o) = true →
      Ptrofs.unsigned to = Ptrofs.unsigned o + d := by
    intro b tb d o to hmap ho hv
    simp only [Mem.weakValidPointer, Mem.validPointer, Bool.or_eq_true] at hv
    rw [ho]
    exact Mem.address_inject hm o hmap (hv.imp (hwf.cur_perm_implies_max ·)
      (hwf.cur_perm_implies_max ·))
  have hno' : NoOverlap tbd (Ptrofs.unsigned tod) tbs (Ptrofs.unsigned tos) (Wrd.unsigned n) := by
    rw [haddr od tod hmd hod hvd, haddr os tos hms hos hvs]
    exact noOverlap_inject hwf hm hmd hms (loadbytes_rangePerm hl) hdstW hno
  exact ⟨f', _, m₂', ofBuiltin hvd' hvs' hno' hb',
    Val.inject_incr hincr (.ptr _ _ _ _ _ hmd hod), hinj', hu₁, hu₂, hincr, hsep, hw₂, hw₂'⟩

theorem memcpy_memExtends : ExtcallMemExtends MemcpySem := by
  intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
  cases hcall with
  | intro bd od bs os n m bytes m' hvd hvs hno hl hst =>
  cases hargs with
  | cons hd ht =>
  cases ht with
  | cons hsrc ht =>
  cases ht with
  | cons hn hnil =>
  cases hnil
  cases hd
  cases hsrc
  cases hn
  obtain ⟨tv, m₂', hb', _, hext'⟩ :=
    extcallMemcpySemMemExtends (Wrd.unsigned n) 1 ge _ m₁ _ _ m₂ m₁' _
      (builtin_of hno hl hst) hext (.cons (.refl _) (.cons (.refl _) .nil))
  exact ⟨_, m₂', ofBuiltin (weakValidPointer_extends hext hvd)
    (weakValidPointer_extends hext hvs) hno hb', .refl _, hext'⟩

theorem memcpySem_props : FunPropsDet MemcpySem memcpySig where
  nextblock := by
    intro ge a m t v m' h
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl, hb⟩ := toBuiltin h
    exact extcallMemcpySem_nextblock _ _ ge _ m _ _ m' hb
  inject := memcpy_injectWf
  preservesWf := by
    intro ge a m t v m' h
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl, hb⟩ := toBuiltin h
    exact extcallMemcpySem_preservesWf _ _ ge _ m _ _ m' hb
  wellTyped := by
    intro _ _ _ _ _ _ h
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl, _⟩ := toBuiltin h
    rfl
  maxPerm := by
    intro ge a m t v m' h
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl, hb⟩ := toBuiltin h
    exact extcallMemcpySem_maxPerm _ _ ge _ m _ _ m' hb
  readonly := by
    intro ge a m t v m' b o sz bs h
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl, hb⟩ := toBuiltin h
    exact extcallMemcpySemReadonly _ _ ge _ m _ _ m' b o sz bs hb
  memExtends := memcpy_memExtends
  singleEvents := by
    intro _ _ _ _ _ _ h
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl, _⟩ := toBuiltin h
    simp [E0]
  determinate := by
    intro ge a m t₁ v₁ m₁ t₂ v₂ m₂ h₁ h₂
    obtain ⟨bd, od, bs, os, n, rfl, rfl, rfl, hb₁⟩ := toBuiltin h₁
    obtain ⟨bd', od', bs', os', n', he, rfl, rfl, hb₂⟩ := toBuiltin h₂
    simp only [List.cons.injEq, Val.Vptr.injEq, Val.Vlong.injEq, and_true] at he
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := he
    exact ⟨rfl, rfl, (memcpy_determ (ge := ge) _ 1 _ m _ _ m₁ _ _ m₂ hb₁ hb₂).2.2⟩

/-! ## Executable version -/

/-- The executable `memcpy`: result value and memory, or `none` when the
relation has no transition. -/
def memcpyExec (vargs : List Val) (m : Mem) : Option (Val × Mem) :=
  match vargs with
  | [.Vptr bd od, .Vptr bs os, .Vlong n] =>
      if Mem.weakValidPointer m bd (Ptrofs.unsigned od) &&
          Mem.weakValidPointer m bs (Ptrofs.unsigned os) &&
          decide (NoOverlap bd (Ptrofs.unsigned od) bs (Ptrofs.unsigned os) (Wrd.unsigned n)) then
        match Mem.loadbytes m bs (Ptrofs.unsigned os) (Wrd.unsigned n) with
        | some bytes =>
            match Mem.storebytes m bd (Ptrofs.unsigned od) bytes with
            | some m' => some (.Vptr bd od, m')
            | none => none
        | none => none
      else none
  | _ => none

/-- Soundness of the executable version. -/
theorem memcpyExec_sound {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : memcpyExec vargs m = some (v, m')) (ge : Senv) :
    MemcpySem ge vargs m E0 v m' := by
  unfold memcpyExec at h
  split at h
  · rename_i bd od bs os n
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hvd, hvs⟩, hno⟩ := hc
      cases hl : Mem.loadbytes m bs (Ptrofs.unsigned os) (Wrd.unsigned n) with
      | none => simp [hl] at h
      | some bytes =>
          cases hs : Mem.storebytes m bd (Ptrofs.unsigned od) bytes with
          | none => simp [hl, hs] at h
          | some m'' =>
              simp only [hl, hs, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .intro bd od bs os n m bytes m'' hvd hvs hno hl hs
    · cases h
  · cases h

/-- Completeness of the executable version. -/
theorem memcpyExec_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : MemcpySem ge vargs m t v m') :
    t = E0 ∧ memcpyExec vargs m = some (v, m') := by
  cases h with
  | intro bd od bs os n m bytes m' hvd hvs hno hl hs =>
      refine ⟨rfl, ?_⟩
      simp only [memcpyExec, hvd, hvs, Bool.true_and, decide_eq_true hno, if_true, hl, hs]

/-! ## Non-vacuity -/

/-- One block (block 1) holding the bytes `0, 1` at offsets `0, 1`. -/
def memB : Mem :=
  let m₁ := (Mem.alloc Mem.empty 0 2).1
  match Mem.storebytes m₁ 1 0 [.Byte 0, .Byte 1] with
  | some m => m
  | none => m₁

theorem memB_wf : Mem.Wf memB := by
  have hw₁ := Mem.wf_alloc Mem.empty Mem.wf_empty 0 2
  have hsome : (Mem.storebytes (Mem.alloc Mem.empty 0 2).1 1 0 [.Byte 0, .Byte 1]).isSome = true := by
    decide +kernel
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
  have : memB = m := by simp only [memB, hm]
  rw [this]
  exact Mem.wf_storebytes hw₁ (by decide) hm

/-- The one-byte value at offset `o` of block `1`, if it is a `Byte`. -/
def byteAt (m : Mem) (o : Int) : Option Byte :=
  match Mem.loadbytes m 1 o 1 with
  | some [.Byte c] => some c
  | _ => none

theorem byteAt_spec {m : Mem} {o : Int} {c : Byte} (h : byteAt m o = some c) :
    Mem.loadbytes m 1 o 1 = some [.Byte c] := by
  unfold byteAt at h
  split at h
  · rename_i c' hl; cases h; exact hl
  · cases h

/-- The memcpy(p, p + 1, 1) call with `p` the start of block `1`. -/
def argsB : List Val := [.Vptr 1 0, .Vptr 1 1, .Vlong 1]

theorem memB_run : (match memcpyExec argsB memB with
    | some (_, m') => byteAt m' 0 == some 1
    | none => false) = true := by
  decide +kernel

theorem memB_before : byteAt memB 0 = some 0 := by decide +kernel

/-- **Non-vacuity**: on a well-formed memory, `memcpy(p, p + 1, 1)` returns
`p` and replaces the byte `0` at `p` with the byte `1`. -/
theorem memcpy_nonvacuous (ge : Senv) :
    Mem.Wf memB ∧ Mem.loadbytes memB 1 0 1 = some [.Byte 0] ∧
      ∃ m', MemcpySem ge argsB memB E0 (.Vptr 1 0) m' ∧
        Mem.loadbytes m' 1 0 1 = some [.Byte 1] := by
  refine ⟨memB_wf, byteAt_spec memB_before, ?_⟩
  have h := memB_run
  split at h
  · rename_i v m' hex
    have hsem := memcpyExec_sound hex ge
    have hv : v = .Vptr 1 0 := by
      obtain ⟨_, _, _, _, _, he, rfl, _, _⟩ := toBuiltin hsem
      simp only [argsB, List.cons.injEq, Val.Vptr.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, _⟩ := he
      rfl
    subst hv
    simp only [beq_iff_eq] at h
    exact ⟨m', hsem, byteAt_spec h⟩
  · cases h

end LibcMemcpy
end SafeCompCert
