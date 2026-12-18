/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.ClightDeterminacy
import CompCert.Common.SenvProof

/-!
# Determinacy of external calls: a satisfiable hypothesis

The port states the determinacy of external calls as
`CompCert.ExternalCallDeterminate S` (`Cfrontend/ClightDeterminacy.lean`): an
exact-trace determinacy property quantified over *every* symbol environment
and *every* external function, builtins included.  This hypothesis is
**unsatisfiable** (`externalCallDeterminate_false`).  A volatile load from a
volatile block may return any event value, and the trace records it.  So two
loads from the same state yield different traces.  CompCert's
`external_call_determ` only asks for `match_traces` on the traces, which
does hold here; the exact-trace form does not.  Every theorem taking
`ExternalCallDeterminate S` as a hypothesis is therefore vacuous.  (The port's
backward theorems took it until branch `scm/port-determ`; they now assume
CompCert's `ec_receptive`/`ec_determ` up to `match_traces`,
`CompCert.ExtSpec.ReceptiveDeterminate`, `Common/EventsDeterminacy.lean`.)

The verifier uses the port's exact-trace theory (`Smallstep.Determinate`),
for which this module provides hypotheses that can be satisfied:

* `ExtSpecDeterminate S`.  It constrains only the two opaque semantics of `S`
  (`externalFunctionsSem`, `inlineAssemblySem`): each is exact-trace
  determinate at every symbol environment.  It mentions no builtin.
* `ExternalCallDeterminateOn S ge`.  This is the determinacy of every external
  function, builtins included, but only at one symbol environment `ge`.

`externalCallDeterminateOn_of` derives the second from the first for every
well-formed (`Senv.Wf`) symbol environment without volatile blocks
(`NoVolatile`).  The builtins are deterministic under these two conditions:

* volatile load/store: with no volatile block only the non-volatile rules
  apply, and they are functional (`Mem.load`, `Mem.store`);
* annot/annot_val: the event values matched to the arguments are unique,
  because `findSymbol` is injective (`Senv.Wf`);
* malloc, free, memcpy, debug and known builtins are functional.

The global environment of a program accepted by `VerifierWF` has both
properties (`ExternalDeterminacyWF`).

The safe direction of the main theorem (SafeC#minor safe ⇒ Csem safe,
`SafeCompCertMain.csemSafe_of_safeCsharpminorSafe`) needs less:
`ExtSpecTraceDeterminate S`, determinacy of the two opaque semantics *given
the trace* (same arguments, memory and trace ⇒ same result and memory).  It
allows externals whose result is an input recorded in the trace, which
`ExtSpecDeterminate S` excludes.
-/

namespace SafeCompCert
namespace ExternalDeterminacy

open CompCert

/-! ## The port's hypothesis is unsatisfiable -/

/-- **`ExternalCallDeterminate S` is false for every `S`.**  Take a symbol
environment in which block `1` is volatile and named by a symbol.  A volatile
load of a 32-bit integer from it may read `0` or `1`, which gives two
different traces.  Hence `ExternalCallDeterminate S` is replaced by
`ExtSpecDeterminate S` (on `S`) and `ExternalCallDeterminateOn S ge` (at the
program's own environment). -/
theorem externalCallDeterminate_false (S : ExtSpec) : ¬ ExternalCallDeterminate S := by
  intro h
  let ge : Senv := ⟨fun _ => some 1, fun _ => true, fun _ => none, fun _ => true, 2⟩
  have h0 : externalCall S (.EF_vload .Mint32) ge [.Vptr 1 0] Mem.empty
      [.Event_vload .Mint32 1 0 (.EVint 0)] (Val.loadResult .Mint32 (.Vint 0)) Mem.empty :=
    .volatile_load_sem_intro _ _ _ _ _ (.volatile_load_vol _ _ _ _ 1 _ _ rfl rfl (.ev_match_int _))
  have h1 : externalCall S (.EF_vload .Mint32) ge [.Vptr 1 0] Mem.empty
      [.Event_vload .Mint32 1 0 (.EVint 1)] (Val.loadResult .Mint32 (.Vint 1)) Mem.empty :=
    .volatile_load_sem_intro _ _ _ _ _ (.volatile_load_vol _ _ _ _ 1 _ _ rfl rfl (.ev_match_int _))
  have := (h _ _ _ _ _ _ _ _ _ _ h0 h1).1
  simp at this

/-! ## The replacement hypotheses -/

/-- Exact-trace determinacy of one external semantics, at every symbol
environment. -/
def SemDeterminate (sem : ExtcallSem) : Prop :=
  ∀ ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂,
    sem ge vargs m t₁ vres₁ m₁ → sem ge vargs m t₂ vres₂ m₂ →
    t₁ = t₂ ∧ vres₁ = vres₂ ∧ m₁ = m₂

/-- Exact-trace determinacy of one external semantics at one symbol
environment. -/
def SemDeterminateAt (sem : ExtcallSem) (ge : Senv) : Prop :=
  ∀ vargs m t₁ vres₁ m₁ t₂ vres₂ m₂,
    sem ge vargs m t₁ vres₁ m₁ → sem ge vargs m t₂ vres₂ m₂ →
    t₁ = t₂ ∧ vres₁ = vres₂ ∧ m₁ = m₂

/-- **The hypothesis on `S`.**  The two opaque semantics of the external-call
specification are exact-trace determinate.  Builtins are not mentioned: their
determinacy is proved (`externalCallDeterminateOn_of`). -/
structure ExtSpecDeterminate (S : ExtSpec) : Prop where
  externalFunctions : ∀ name sg, SemDeterminate (S.externalFunctionsSem name sg)
  inlineAssembly : ∀ text sg, SemDeterminate (S.inlineAssemblySem text sg)

/-- Determinacy given the trace: two runs from the same arguments and memory
that produce the same trace have the same result and final memory.  Unlike
`SemDeterminate`, the trace itself may differ between runs, so an external
whose result is an input recorded in the trace (a `getchar` returning any
value `c` with the event `Event_syscall "getchar" [] (EVint c)`) satisfies it. -/
def SemTraceDeterminate (sem : ExtcallSem) : Prop :=
  ∀ ge vargs m t vres₁ m₁ vres₂ m₂,
    sem ge vargs m t vres₁ m₁ → sem ge vargs m t vres₂ m₂ → vres₁ = vres₂ ∧ m₁ = m₂

theorem SemDeterminate.traceDeterminate {sem : ExtcallSem} (h : SemDeterminate sem) :
    SemTraceDeterminate sem :=
  fun _ _ _ _ _ _ _ _ h₁ h₂ => let ⟨_, hv, hm⟩ := h _ _ _ _ _ _ _ _ _ h₁ h₂; ⟨hv, hm⟩

/-- **The hypothesis on `S` for the safe direction.**  The two opaque
semantics of `S` are determinate given the trace (`SemTraceDeterminate`).
It is implied by `ExtSpecDeterminate S` (`ExtSpecTraceDeterminate.of_determinate`)
and strictly weaker: input externals satisfy it
(`ExtSpecNonVacuity.inputOnly_traceDeterminate`,
`ExtSpecNonVacuity.inputOnly_not_determinate`). -/
structure ExtSpecTraceDeterminate (S : ExtSpec) : Prop where
  externalFunctions : ∀ name sg, SemTraceDeterminate (S.externalFunctionsSem name sg)
  inlineAssembly : ∀ text sg, SemTraceDeterminate (S.inlineAssemblySem text sg)

theorem ExtSpecTraceDeterminate.of_determinate {S : ExtSpec} (h : ExtSpecDeterminate S) :
    ExtSpecTraceDeterminate S where
  externalFunctions name sg := (h.externalFunctions name sg).traceDeterminate
  inlineAssembly text sg := (h.inlineAssembly text sg).traceDeterminate

/-- Exact-trace determinacy of every external function, builtins included, at
the symbol environment `ge` only.  This is what the determinacy of a
semantics needs: its transitions call external functions at the global
environment of its own program. -/
def ExternalCallDeterminateOn (S : ExtSpec) (ge : Senv) : Prop :=
  ∀ ef vargs m t₁ vres₁ m₁ t₂ vres₂ m₂,
    externalCall S ef ge vargs m t₁ vres₁ m₁ →
    externalCall S ef ge vargs m t₂ vres₂ m₂ →
    t₁ = t₂ ∧ vres₁ = vres₂ ∧ m₁ = m₂

/-- No block of the symbol environment is volatile. -/
def NoVolatile (ge : Senv) : Prop :=
  ∀ b, ge.blockIsVolatile b = false

/-! ## Builtins are deterministic -/

section Builtins

variable {ge : Senv}

/-- The event value matched to a value at a given type is unique when
`findSymbol` is injective. -/
theorem eventvalMatch_determ (hinj : ∀ id₁ id₂ b,
      ge.findSymbol id₁ = some b → ge.findSymbol id₂ = some b → id₁ = id₂)
    {ev₁ ev₂ : Eventval} {ty : Typ} {v : Val}
    (h₁ : EventvalMatch ge ev₁ ty v) (h₂ : EventvalMatch ge ev₂ ty v) : ev₁ = ev₂ := by
  cases h₁ with
  | ev_match_int => cases h₂; rfl
  | ev_match_long => cases h₂; rfl
  | ev_match_float => cases h₂; rfl
  | ev_match_single => cases h₂; rfl
  | ev_match_ptr id b ofs _ hf =>
      cases h₂ with
      | ev_match_ptr id₂ _ _ _ hf₂ => rw [hinj id id₂ b hf hf₂]

theorem eventvalListMatch_determ (hinj : ∀ id₁ id₂ b,
      ge.findSymbol id₁ = some b → ge.findSymbol id₂ = some b → id₁ = id₂)
    {evs₁ evs₂ : List Eventval} {tys : List Typ} {vs : List Val}
    (h₁ : EventvalListMatch ge evs₁ tys vs) (h₂ : EventvalListMatch ge evs₂ tys vs) :
    evs₁ = evs₂ := by
  induction h₁ generalizing evs₂ with
  | evl_match_nil => cases h₂; rfl
  | evl_match_cons _ _ _ _ _ _ he _ ih =>
      cases h₂ with
      | evl_match_cons _ _ _ _ _ _ he₂ hl₂ =>
          rw [eventvalMatch_determ hinj he he₂, ih hl₂]

private theorem vptrofs_inj {a b : Ptrofs} (h : Val.Vptrofs a = Val.Vptrofs b) : a = b := by
  unfold Val.Vptrofs at h
  simp only [Archi.ptr64, if_true, Val.Vlong.injEq, Ptrofs.toInt64, Ptrofs.unsigned,
    Wrd.unsigned, Wrd.repr] at h
  simpa using h

theorem knownBuiltin_determ (bf : StandardBuiltin) : SemDeterminateAt (KnownBuiltinSem bf) ge := by
  intro vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ h₁ h₂
  cases h₁ with
  | known_builtin_sem_intro _ _ hs₁ =>
      cases h₂ with
      | known_builtin_sem_intro _ _ hs₂ =>
          rw [hs₁] at hs₂
          cases hs₂
          exact ⟨rfl, rfl, rfl⟩

theorem volatileLoad_determ (hvol : NoVolatile ge) (chunk : MemoryChunk) :
    SemDeterminateAt (VolatileLoadSem chunk) ge := by
  intro vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ h₁ h₂
  cases h₁ with
  | volatile_load_sem_intro b ofs _ _ _ hl₁ =>
      cases h₂ with
      | volatile_load_sem_intro _ _ _ _ _ hl₂ =>
          cases hl₁ with
          | volatile_load_vol _ _ _ hv => rw [hvol b] at hv; cases hv
          | volatile_load_nonvol _ _ hm₁ =>
              cases hl₂ with
              | volatile_load_vol _ _ _ hv => rw [hvol b] at hv; cases hv
              | volatile_load_nonvol _ _ hm₂ =>
                  rw [hm₁] at hm₂
                  cases hm₂
                  exact ⟨rfl, rfl, rfl⟩

theorem volatileStore_determ (hvol : NoVolatile ge) (chunk : MemoryChunk) :
    SemDeterminateAt (VolatileStoreSem chunk) ge := by
  intro vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ h₁ h₂
  cases h₁ with
  | volatile_store_sem_intro b ofs _ _ _ _ hs₁ =>
      cases h₂ with
      | volatile_store_sem_intro _ _ _ _ _ _ hs₂ =>
          cases hs₁ with
          | volatile_store_vol _ _ _ hv => rw [hvol b] at hv; cases hv
          | volatile_store_nonvol _ _ _ hm₁ =>
              cases hs₂ with
              | volatile_store_vol _ _ _ hv => rw [hvol b] at hv; cases hv
              | volatile_store_nonvol _ _ _ hm₂ =>
                  rw [hm₁] at hm₂
                  cases hm₂
                  exact ⟨rfl, rfl, rfl⟩

theorem malloc_determ : SemDeterminateAt ExtcallMallocSem ge := by
  intro vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ h₁ h₂
  cases h₁ with
  | extcall_malloc_sem_intro sz _ ma b _ ha hs =>
      generalize hva : [Val.Vptrofs sz] = va at h₂
      cases h₂ with
      | extcall_malloc_sem_intro sz₂ _ ma₂ b₂ _ ha₂ hs₂ =>
          have hsz := vptrofs_inj (List.cons.inj hva).1
          subst hsz
          rw [ha] at ha₂
          cases ha₂
          rw [hs] at hs₂
          cases hs₂
          exact ⟨rfl, rfl, rfl⟩

theorem free_determ : SemDeterminateAt ExtcallFreeSem ge := by
  intro vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ h₁ h₂
  cases h₁ with
  | extcall_free_sem_ptr b lo sz _ _ hl hf =>
      cases h₂ with
      | extcall_free_sem_ptr _ _ sz₂ _ _ hl₂ hf₂ =>
          rw [hl] at hl₂
          have hsz := vptrofs_inj (Option.some.inj hl₂)
          subst hsz
          rw [hf] at hf₂
          cases hf₂
          exact ⟨rfl, rfl, rfl⟩
  | extcall_free_sem_null _ =>
      cases h₂ with
      | extcall_free_sem_null _ => exact ⟨rfl, rfl, rfl⟩

theorem memcpy_determ (sz al : Int) : SemDeterminateAt (ExtcallMemcpySem sz al) ge := by
  intro vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ h₁ h₂
  cases h₁ with
  | extcall_memcpy_sem_intro _ _ _ _ _ _ _ _ _ _ _ _ _ hl hs =>
      cases h₂ with
      | extcall_memcpy_sem_intro _ _ _ _ _ _ _ _ _ _ _ _ _ hl₂ hs₂ =>
          rw [hl] at hl₂
          cases hl₂
          rw [hs] at hs₂
          cases hs₂
          exact ⟨rfl, rfl, rfl⟩

theorem annot_determ (hinj : ∀ id₁ id₂ b,
      ge.findSymbol id₁ = some b → ge.findSymbol id₂ = some b → id₁ = id₂)
    (text : String) (tys : List Typ) : SemDeterminateAt (ExtcallAnnotSem text tys) ge := by
  intro vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ h₁ h₂
  cases h₁ with
  | extcall_annot_sem_intro _ he₁ =>
      cases h₂ with
      | extcall_annot_sem_intro _ he₂ =>
          rw [eventvalListMatch_determ hinj he₁ he₂]
          exact ⟨rfl, rfl, rfl⟩

theorem annotVal_determ (hinj : ∀ id₁ id₂ b,
      ge.findSymbol id₁ = some b → ge.findSymbol id₂ = some b → id₁ = id₂)
    (text : String) (ty : Typ) : SemDeterminateAt (ExtcallAnnotValSem text ty) ge := by
  intro vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ h₁ h₂
  cases h₁ with
  | extcall_annot_val_sem_intro _ _ _ he₁ =>
      cases h₂ with
      | extcall_annot_val_sem_intro _ _ _ he₂ =>
          rw [eventvalMatch_determ hinj he₁ he₂]
          exact ⟨rfl, rfl, rfl⟩

theorem debug_determ : SemDeterminateAt ExtcallDebugSem ge := by
  intro vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ h₁ h₂
  cases h₁
  cases h₂
  exact ⟨rfl, rfl, rfl⟩

end Builtins

/-! ## Determinacy at a well-formed, volatile-free environment -/

/-- **Determinacy of every external function at one environment.**  It holds
at every well-formed symbol environment without volatile blocks, given only
the determinacy of the two opaque semantics of `S`. -/
theorem externalCallDeterminateOn_of {S : ExtSpec} {ge : Senv}
    (hS : ExtSpecDeterminate S) (hwf : Senv.Wf ge) (hvol : NoVolatile ge) :
    ExternalCallDeterminateOn S ge := by
  have hinj := hwf.findSymbolInjective
  intro ef
  cases ef with
  | EF_external name sg => exact hS.externalFunctions name sg ge
  | EF_builtin name sg | EF_runtime name sg =>
      show SemDeterminateAt (builtinOrExternalSem S name sg) ge
      unfold builtinOrExternalSem
      split
      · exact knownBuiltin_determ _
      · exact hS.externalFunctions name sg ge
  | EF_vload chunk => exact volatileLoad_determ hvol chunk
  | EF_vstore chunk => exact volatileStore_determ hvol chunk
  | EF_malloc => exact malloc_determ
  | EF_free => exact free_determ
  | EF_memcpy sz al => exact memcpy_determ sz al
  | EF_annot _ text tys => exact annot_determ hinj text tys
  | EF_annot_val _ text ty => exact annotVal_determ hinj text ty
  | EF_inline_asm text sg _ => exact hS.inlineAssembly text sg ge
  | EF_debug => exact debug_determ

/-- The volatile-free environment of a program's global environment. -/
theorem externalCallDeterminateOn_globalenv {S : ExtSpec} {F V : Type}
    (hS : ExtSpecDeterminate S) (p : Program F V)
    (hvol : NoVolatile (Genv.toSenv (Genv.globalenv p))) :
    ExternalCallDeterminateOn S (Genv.toSenv (Genv.globalenv p)) :=
  externalCallDeterminateOn_of hS (Genv.globalenv_toSenv_wf p) hvol

end ExternalDeterminacy
end SafeCompCert
