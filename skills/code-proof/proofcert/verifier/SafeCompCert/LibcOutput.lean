/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcStrlen

/-!
# Output functions as external-call specifications

Shared machinery for `puts`, `putchar` and `printf`: a C function that
writes bytes to the standard output and leaves memory unchanged.

**The output event.**  A call that writes the bytes `bs` emits exactly one
event

    Event_syscall "stdout" (bs.map byteEv) (EVint (repr bs.length))

where `byteEv c = EVint (unsigned c)`: each written byte is one `EVint` in
`0 … 255`.  The name is `"stdout"` for every output function, so the trace
of a run is its standard output: the concatenation of the byte lists of its
output events, whatever function wrote them (`puts("x")` and
`printf("x\n")` emit the same event).  Only non-pointer eventvals occur in
it, and it is a function of the written bytes.  This is what makes the three
hypotheses easy: `SingleEvents` (one event), `ExtSpecDeterminate` (the bytes
are determined by the arguments and the memory) and `ExtcallInjectWf` (the
same trace is emitted from the injected arguments and memory, since `Byte`
memvals and `Vint` values inject only into themselves).

**The result.**  A function `ret` of the written bytes, as an `int`:
`byteCount bs = bs.length` for `printf` and `puts` (glibc's value for both:
`_IO_puts` returns `len + 1`, the bytes written including the newline; C11
7.21.7.9 only requires a non-negative value), the written character for
`putchar`.  Writing more than `INT_MAX` bytes has no transition (stuck): C11
leaves the result unrepresentable (`printf` fails with `EOVERFLOW` in POSIX),
and the model does not model output errors.  Output errors (a closed or full
stream) are not modelled either: the call always succeeds.

* `OutputSem ret Out`: the semantics built from a relation
  `Out vargs m bs` ("on these arguments and this memory the function writes
  `bs`") and the result function `ret`.
* `outputSem_props`: if `Out` is deterministic and transported by
  injections and extensions, `OutputSem ret Out` satisfies all obligations
  (`FunPropsDet`) at any signature whose result is `Xint`.
* `CStr m b o cs`: the bytes at `o, o+1, …` of block `b` are the non-zero
  bytes `cs` followed by a zero byte, all readable `Byte` memvals (the
  precondition of `strlen`, `LibcStrlen.StrRun`, with the bytes named);
  `cstr_unique`, `cstr_inject`, `cstr_extends`; `readStr` (executable) with
  `readStr_iff`.
* `outputExec` with `outputExec_sound` / `outputExec_complete`.
-/

namespace SafeCompCert
namespace LibcOutput

open CompCert
open ExternalDeterminacy
open LibcExtSpec

/-! ## The event and the semantics -/

/-- A written byte as an eventval: its unsigned value. -/
def byteEv (c : Byte) : Eventval := .EVint (Wrd.repr 32 (Wrd.unsigned c))

/-- The event of an output call that writes `bs` (every output function). -/
def outEvent (bs : List Byte) : Event :=
  .Event_syscall "stdout" (bs.map byteEv) (.EVint (Wrd.repr 32 bs.length))

/-- The result of `printf` and `puts`: the number of bytes written. -/
def byteCount (bs : List Byte) : Int := bs.length

/-- `INT_MAX` on x86-64. -/
def intMax : Nat := 2 ^ 31 - 1

/-- An output function: on arguments `vargs` and memory `m`, writes the bytes
`bs` such that `Out vargs m bs`, emits one event, returns `ret bs`, leaves
memory unchanged. -/
inductive OutputSem (ret : List Byte → Int) (Out : List Val → Mem → List Byte → Prop)
    (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | intro (vargs : List Val) (m : Mem) (bs : List Byte) :
      Out vargs m bs → bs.length ≤ intMax →
      OutputSem ret Out ge vargs m [outEvent bs] (.Vint (Wrd.repr 32 (ret bs))) m

/-- What `OutputSem` needs from the output relation. -/
structure OutProps (Out : List Val → Mem → List Byte → Prop) : Prop where
  det : ∀ vargs m bs bs', Out vargs m bs → Out vargs m bs' → bs = bs'
  inject : ∀ f vargs m m' vargs' bs, Mem.Inject f m m' → Mem.Wf m →
    Val.InjectList f vargs vargs' → Out vargs m bs → Out vargs' m' bs
  memExtends : ∀ vargs m m' vargs' bs, Mem.Extends m m' →
    Val.LessdefList vargs vargs' → Out vargs m bs → Out vargs' m' bs

theorem outputSem_props {ret : List Byte → Int} {Out : List Val → Mem → List Byte → Prop}
    {sg : Signature} (h : OutProps Out) (hres : sg.sigRes = .Xint) :
    FunPropsDet (OutputSem ret Out) sg where
  nextblock := by
    intro _ _ _ _ _ _ hc; cases hc; exact Nat.le_refl _
  inject := by
    intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ _ hcall hm hargs hwf₁ hwf₁'
    cases hcall with
    | intro bs hout hlen =>
    exact ⟨f, _, m₁', .intro _ _ bs (h.inject f _ _ _ _ bs hm hwf₁ hargs hout) hlen, .int _, hm,
      Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _, MemInj.incr_refl f,
      injectSeparated_refl f m₁ m₁', hwf₁, hwf₁'⟩
  preservesWf := by
    intro _ _ _ _ _ _ hc hw; cases hc; exact hw
  wellTyped := by
    intro _ _ _ _ _ _ hc; cases hc; rw [hres]; rfl
  maxPerm := by
    intro _ _ _ _ _ _ hc _ _ _ _ hp; cases hc; exact hp
  readonly := by
    intro _ _ _ _ _ _ _ _ _ _ hc _ _ hl _; cases hc; exact hl
  memExtends := by
    intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
    cases hcall with
    | intro bs hout hlen =>
    exact ⟨_, m₁', .intro _ _ bs (h.memExtends _ _ _ _ bs hext hargs hout) hlen, .refl _, hext⟩
  singleEvents := by
    intro _ _ _ _ _ _ hc; cases hc; simp
  determinate := by
    intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁ with
    | intro bs hout _ =>
    cases h₂ with
    | intro bs' hout' _ =>
    rw [h.det _ _ _ _ hout hout']
    exact ⟨rfl, rfl, rfl⟩

/-! ## C strings with their bytes -/

/-- The bytes at `o, o+1, …, o+n-1` of block `b` are the readable non-zero
`Byte`s `cs` (`n = cs.length`), and the byte at `o + n` is a readable
`Byte 0`. -/
def CStr (m : Mem) (b : Block) (o : Int) (cs : List Byte) : Prop :=
  (∀ (i : Nat) (hi : i < cs.length),
      cs[i] ≠ 0 ∧ Mem.loadbytes m b (o + i) 1 = some [.Byte cs[i]]) ∧
    Mem.loadbytes m b (o + cs.length) 1 = some [.Byte 0]

theorem cstr_strRun {m : Mem} {b : Block} {o : Int} {cs : List Byte} (h : CStr m b o cs) :
    LibcStrlen.StrRun m b o cs.length :=
  ⟨fun i hi => ⟨cs[i], (h.1 i hi).1, (h.1 i hi).2⟩, h.2⟩

theorem cstr_unique {m : Mem} {b : Block} {o : Int} {cs cs' : List Byte}
    (h : CStr m b o cs) (h' : CStr m b o cs') : cs = cs' := by
  have hlen := LibcStrlen.strRun_unique (cstr_strRun h) (cstr_strRun h')
  apply List.ext_getElem hlen
  intro i hi hi'
  have e := (h.1 i hi).2
  rw [(h'.1 i hi').2] at e
  simp only [Option.some.injEq, List.cons.injEq, Memval.Byte.injEq, and_true] at e
  exact e.symm

/-- `CStr` is transported by any map of readable single bytes. -/
theorem cstr_transport {m m' : Mem} {b b' : Block} {o o' : Int} {cs : List Byte}
    (hbyte : ∀ (k : Nat) (c : Byte), Mem.loadbytes m b (o + k) 1 = some [.Byte c] →
      Mem.loadbytes m' b' (o' + k) 1 = some [.Byte c])
    (h : CStr m b o cs) : CStr m' b' o' cs :=
  ⟨fun i hi => ⟨(h.1 i hi).1, hbyte i _ (h.1 i hi).2⟩, hbyte _ 0 h.2⟩

theorem cstr_inject {f : MemInj} {m m' : Mem} {b b' : Block} {ofs ofs' : Ptrofs}
    {cs : List Byte} (hm : Mem.Inject f m m') (hwf : Mem.Wf m)
    (hv : Val.Inject f (.Vptr b ofs) (.Vptr b' ofs'))
    (h : CStr m b (Ptrofs.unsigned ofs) cs) : CStr m' b' (Ptrofs.unsigned ofs') cs := by
  cases hv with
  | ptr _ _ _ _ δ hmap hofs =>
  have hmax : Mem.perm m b (Ptrofs.unsigned ofs) .Max .Nonempty = true :=
    hwf.cur_perm_implies_max
      (Mem.perm_readable_nonempty (LibcStrlen.strRun_first_readable (cstr_strRun h)))
  have haddr := Mem.address_inject hm ofs hmap (Or.inl hmax)
  have hu : Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs + δ := by rw [hofs]; exact haddr
  refine cstr_transport (fun k c hl => ?_) h
  obtain ⟨l₂, hl₂, hinj⟩ := Mem.loadbytes_inject hm hmap hl
  rw [LibcStrlen.memvalInjectList_byte1 hinj] at hl₂
  rw [hu, show Ptrofs.unsigned ofs + δ + (k : Int) = Ptrofs.unsigned ofs + k + δ by omega]
  exact hl₂

theorem cstr_extends {m m' : Mem} {b : Block} {o : Int} {cs : List Byte}
    (hext : Mem.Extends m m') (h : CStr m b o cs) : CStr m' b o cs := by
  refine cstr_transport (fun k c hl => ?_) h
  obtain ⟨l₂, hl₂, hinj⟩ := Mem.loadbytesExtends hext hl
  rw [LibcStrlen.memvalInjectList_byte1 hinj] at hl₂
  exact hl₂

theorem cstr_nil {m : Mem} {b : Block} {o : Int} :
    CStr m b o [] ↔ Mem.loadbytes m b o 1 = some [.Byte 0] := by
  constructor
  · intro h; simpa using h.2
  · intro h; exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), by simpa using h⟩

theorem cstr_cons {m : Mem} {b : Block} {o : Int} {c : Byte} {cs : List Byte} :
    CStr m b o (c :: cs) ↔
      c ≠ 0 ∧ Mem.loadbytes m b o 1 = some [.Byte c] ∧ CStr m b (o + 1) cs := by
  constructor
  · rintro ⟨hk, hz⟩
    have h0 := hk 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [show o + ((0 : Nat) : Int) = o by omega] at h0
    refine ⟨h0.1, h0.2, fun i hi => ?_, ?_⟩
    · have := hk (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [show o + 1 + (i : Int) = o + ((i + 1 : Nat) : Int) by push_cast; omega]
      exact this
    · rw [show o + 1 + (cs.length : Int) = o + ((c :: cs).length : Int) by simp; omega]
      exact hz
  · rintro ⟨hc, hl, hk, hz⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · cases i with
      | zero => exact ⟨hc, by simpa using hl⟩
      | succ j =>
          simp only [List.getElem_cons_succ]
          have := hk j (by simp at hi; omega)
          rw [show o + ((j + 1 : Nat) : Int) = o + 1 + (j : Int) by push_cast; omega]
          exact this
    · rw [show o + ((c :: cs).length : Int) = o + 1 + (cs.length : Int) by simp; omega]
      exact hz

/-- The executable string reader: at most `fuel` bytes, the terminator
included. -/
def readStr (m : Mem) (b : Block) : Nat → Int → Option (List Byte)
  | 0, _ => none
  | fuel + 1, o =>
      match Mem.loadbytes m b o 1 with
      | some [.Byte c] => if c = 0 then some [] else (readStr m b fuel (o + 1)).map (c :: ·)
      | _ => none

theorem cstr_first {m : Mem} {b : Block} {o : Int} {cs : List Byte} (h : CStr m b o cs) :
    ∃ c, Mem.loadbytes m b o 1 = some [.Byte c] := by
  cases cs with
  | nil => exact ⟨0, cstr_nil.mp h⟩
  | cons c cs => exact ⟨c, (cstr_cons.mp h).2.1⟩

theorem readStr_iff (m : Mem) (b : Block) :
    ∀ (fuel : Nat) (o : Int) (cs : List Byte),
      readStr m b fuel o = some cs ↔ CStr m b o cs ∧ cs.length < fuel := by
  intro fuel
  induction fuel with
  | zero => intro o cs; simp [readStr]
  | succ fuel ih =>
      intro o cs
      simp only [readStr]
      split
      · rename_i c hl
        by_cases hc : c = 0
        · subst hc
          simp only [if_true, Option.some.injEq]
          constructor
          · rintro rfl; exact ⟨cstr_nil.mpr hl, by simp⟩
          · rintro ⟨h, _⟩
            cases cs with
            | nil => rfl
            | cons c' cs' =>
                obtain ⟨hc', hl', _⟩ := cstr_cons.mp h
                rw [hl] at hl'; cases hl'; exact absurd rfl hc'
        · simp only [hc, if_false]
          constructor
          · intro h
            cases hr : readStr m b fuel (o + 1) with
            | none => rw [hr] at h; cases h
            | some cs' =>
                rw [hr] at h; cases h
                obtain ⟨h1, h2⟩ := (ih (o + 1) cs').mp hr
                exact ⟨cstr_cons.mpr ⟨hc, hl, h1⟩, by simp; omega⟩
          · rintro ⟨h, hlen⟩
            cases cs with
            | nil => rw [cstr_nil.mp h] at hl; cases hl; exact absurd rfl hc
            | cons c' cs' =>
                obtain ⟨_, hl', h1⟩ := cstr_cons.mp h
                rw [hl] at hl'; cases hl'
                rw [(ih (o + 1) cs').mpr ⟨h1, by simp at hlen; omega⟩]
                rfl
      · rename_i hnot
        simp only [reduceCtorEq, false_iff, not_and]
        intro h _
        obtain ⟨c, hl⟩ := cstr_first h
        exact hnot c hl

/-! ## Executable version -/

/-- The executable output function, given an executable output relation with
fuel. -/
def outputExec (ret : List Byte → Int) (outF : Nat → List Val → Mem → Option (List Byte))
    (fuel : Nat) (vargs : List Val) (m : Mem) : Option (Trace × Val × Mem) :=
  match outF fuel vargs m with
  | some bs =>
      if bs.length ≤ intMax then
        some ([outEvent bs], .Vint (Wrd.repr 32 (ret bs)), m)
      else none
  | none => none

theorem outputExec_sound {ret : List Byte → Int} {Out : List Val → Mem → List Byte → Prop}
    {outF : Nat → List Val → Mem → Option (List Byte)}
    (hs : ∀ fuel vargs m bs, outF fuel vargs m = some bs → Out vargs m bs)
    {fuel : Nat} {vargs : List Val} {m : Mem} {t : Trace} {v : Val} {m' : Mem}
    (h : outputExec ret outF fuel vargs m = some (t, v, m')) (ge : Senv) :
    OutputSem ret Out ge vargs m t v m' := by
  unfold outputExec at h
  split at h
  · rename_i bs hbs
    split at h
    · rename_i hlen
      cases h
      exact .intro _ _ bs (hs _ _ _ _ hbs) hlen
    · cases h
  · cases h

theorem outputExec_complete {ret : List Byte → Int} {Out : List Val → Mem → List Byte → Prop}
    {outF : Nat → List Val → Mem → Option (List Byte)}
    (hc : ∀ vargs m bs, Out vargs m bs → ∃ N : Nat, ∀ fuel, N < fuel → outF fuel vargs m = some bs)
    {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace} {v : Val} {m' : Mem}
    (h : OutputSem ret Out ge vargs m t v m') :
    ∃ N : Nat, ∀ fuel, N < fuel → outputExec ret outF fuel vargs m = some (t, v, m') := by
  cases h with
  | intro bs hout hlen =>
      obtain ⟨N, hN⟩ := hc _ _ _ hout
      refine ⟨N, fun fuel hf => ?_⟩
      simp only [outputExec, hN fuel hf, if_pos hlen]

/-! ## A well-formed memory holding a string -/

/-- One block (block 1) of size `bytes.length` holding `bytes` at offset 0. -/
def memOf (bytes : List Byte) : Mem :=
  let m₁ := (Mem.alloc Mem.empty 0 bytes.length).1
  match Mem.storebytes m₁ 1 0 (bytes.map Memval.Byte) with
  | some m => m
  | none => m₁

theorem memOf_wf (bytes : List Byte)
    (hsome : (Mem.storebytes (Mem.alloc Mem.empty 0 bytes.length).1 1 0
      (bytes.map Memval.Byte)).isSome = true) : Mem.Wf (memOf bytes) := by
  have hw₁ := Mem.wf_alloc Mem.empty Mem.wf_empty 0 bytes.length
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
  have : memOf bytes = m := by simp only [memOf, hm]
  rw [this]
  exact Mem.wf_storebytes hw₁ (by decide) hm

end LibcOutput
end SafeCompCert
