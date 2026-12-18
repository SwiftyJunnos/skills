/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.MemBiInjectAlloc
import CompCert.Common.EventsBuiltinMemoryProof
import SafeCompCert.ExternalDeterminacy

/-!
# Bi-injections: external calls

External calls under the exact memory relation `BiInject`.

* **Definedness reflection needs no new hypothesis**
  (`BiInject.externalCall_defined_reflect`).  If the target call is defined,
  the source call is defined too.  This is the existing Wf-aware injection
  property `externalCall_inject_wf_of_wf` (derived from `S.Properties` and
  the proved builtin obligations `builtinExternalInjectWf`), applied to the
  backward injection `k`.

* **Both injections survive the call** (`BiInject.externalCall_weak`), given
  determinacy of external calls at the source environment
  (`ExternalCallDeterminateOn S ge`) as well.  We get `Mem.Inject j' m' tm'` and
  `Mem.Inject k' tm' m'` for the *same* result memories.  The only missing
  part is `InvPair j' k'`: the two existential witnesses need not be mutual
  inverses (they may, for instance, permute fresh blocks with identical
  contents).  Determinism fixes the results of a call but not the witnesses;
  restricting them to their mutual part repairs this (see below).

* **Re-establishing `BiInject`.**  The property needed on the two opaque
  semantics (`S.externalFunctionsSem` and `S.inlineAssemblySem`) is
  `BiInjectProperties S`, stated with `ExtcallBiInject`: a "renaming
  invariance" saying that two calls on bijectively related inputs, producing
  the same trace, give bijectively related results.  It is *derived* from
  `S.Properties` and the determinacy given the trace of the two opaque
  semantics, `ExtSpecTraceDeterminate S` (`biInjectProperties_of_traceDet`,
  via `MemBiInjectDelta.keyLemma`; `biInjectProperties_of` is the special
  case of exact-trace determinacy `ExtSpecDeterminate S`).  This relies on `InvPair` tolerating
  displacements that are inverse modulo `2^64`.  It also follows from the
  existential form `ExtcallBiInjectPre` (`biInjectProperties_of_pre`).
  All builtins are proved to satisfy `ExtcallBiInject` outright: known
  builtins, volatile load and store, malloc, free, memcpy, annot, annot_val
  and debug.
  The main theorem is `BiInject.externalCall`, with its reflecting
  counterpart `BiInject.externalCall_reflect`.
-/

namespace SafeCompCert
namespace MemBiInject

open CompCert
open ExternalDeterminacy

/-! ## Definedness, with no new hypothesis -/

/-- A source external call is defined on related arguments in the target. -/
theorem BiInject.externalCall_defined (S : ExtSpec) (hS : S.Properties)
    (ef : ExternalFunction) {ge tge : Senv} {j k : MemInj} {m tm m' : Mem}
    {vargs tvargs : List Val} {t : Trace} {vres : Val}
    (hsym : Senv.SymbolsInject j ge tge) (h : BiInject j k m tm)
    (hargs : ValListBi j k vargs tvargs)
    (hc : CompCert.externalCall S ef ge vargs m t vres m') :
    ∃ tvres tm', CompCert.externalCall S ef tge tvargs tm t tvres tm' := by
  obtain ⟨_, tvres, tm', htc, _⟩ :=
    externalCall_inject_wf_of_wf S hS builtinExternalInjectWf ef ge tge vargs m t vres m'
      j tm tvargs hsym hc h.fwd hargs.1 h.wf h.twf
  exact ⟨tvres, tm', htc⟩

/-- **Reflection of definedness.**  A target external call that is defined on
arguments related to the source ones is also defined in the source, with the
same trace. -/
theorem BiInject.externalCall_defined_reflect (S : ExtSpec) (hS : S.Properties)
    (ef : ExternalFunction) {ge tge : Senv} {j k : MemInj} {m tm tm' : Mem}
    {vargs tvargs : List Val} {t : Trace} {tvres : Val}
    (hsym : Senv.SymbolsInject k tge ge) (h : BiInject j k m tm)
    (hargs : ValListBi j k vargs tvargs)
    (htc : CompCert.externalCall S ef tge tvargs tm t tvres tm') :
    ∃ vres m', CompCert.externalCall S ef ge vargs m t vres m' :=
  h.symm.externalCall_defined S hS ef hsym hargs.symm htc

/-- What `S.Properties` and determinism at the source environment give after
a call: both injections hold on the same result memories.  Only
`InvPair j' k'` is missing. -/
theorem BiInject.externalCall_weak (S : ExtSpec) (hS : S.Properties)
    (ef : ExternalFunction) {ge tge : Senv} (hdet : ExternalCallDeterminateOn S ge)
    {j k : MemInj} {m tm m' : Mem}
    {vargs tvargs : List Val} {t : Trace} {vres : Val}
    (hsj : Senv.SymbolsInject j ge tge) (hsk : Senv.SymbolsInject k tge ge)
    (h : BiInject j k m tm) (hargs : ValListBi j k vargs tvargs)
    (hc : CompCert.externalCall S ef ge vargs m t vres m') :
    ∃ j' k' tvres tm', CompCert.externalCall S ef tge tvargs tm t tvres tm' ∧
      Mem.Inject j' m' tm' ∧ Mem.Inject k' tm' m' ∧ Mem.Wf m' ∧ Mem.Wf tm' ∧
      Val.Inject j' vres tvres ∧ Val.Inject k' tvres vres ∧
      MemInj.Incr j j' ∧ MemInj.Incr k k' ∧
      Mem.InjectSeparated j j' m tm ∧ Mem.InjectSeparated k k' tm m := by
  obtain ⟨j', tvres, tm', htc, hvj, hij, _, _, hincj, hsepj, hwf', htwf'⟩ :=
    externalCall_inject_wf_of_wf S hS builtinExternalInjectWf ef ge tge vargs m t vres m'
      j tm tvargs hsj hc h.fwd hargs.1 h.wf h.twf
  obtain ⟨k', vres₂, m₂', hc₂, hvk, hik, _, _, hinck, hsepk, _, _⟩ :=
    externalCall_inject_wf_of_wf S hS builtinExternalInjectWf ef tge ge tvargs tm t tvres tm'
      k m vargs hsk htc h.bwd hargs.2 h.twf h.wf
  obtain ⟨_, rfl, rfl⟩ := hdet ef vargs m t vres m' t vres₂ m₂' hc hc₂
  exact ⟨j', k', tvres, tm', htc, hij, hik, hwf', htwf', hvj, hvk, hincj, hinck, hsepj, hsepk⟩

/-! ## The hypothesis on the opaque external semantics -/

/-- Renaming invariance of an external semantics (post form).  Two calls on
bijectively related memories and arguments that produce the same trace
produce bijectively related results.  New mappings relate only fresh blocks. -/
def ExtcallBiInject (sem : ExtcallSem) : Prop :=
  ∀ (ge tge : Senv) (vargs : List Val) (m : Mem) (t : Trace) (vres : Val) (m' : Mem)
    (j k : MemInj) (tvargs : List Val) (tm : Mem) (tvres : Val) (tm' : Mem),
    Senv.SymbolsInject j ge tge → Senv.SymbolsInject k tge ge →
    BiInject j k m tm → ValListBi j k vargs tvargs →
    sem ge vargs m t vres m' → sem tge tvargs tm t tvres tm' →
    ∃ j' k', BiInject j' k' m' tm' ∧ ValBi j' k' vres tvres ∧
      MemInj.Incr j j' ∧ MemInj.Incr k k' ∧
      Mem.InjectSeparated j j' m tm ∧ Mem.InjectSeparated k k' tm m

/-- The explicit hypothesis needed on the external-call specification. -/
structure BiInjectProperties (S : ExtSpec) : Prop where
  externalFunctions : ∀ name sg, ExtcallBiInject (S.externalFunctionsSem name sg)
  inlineAssembly : ∀ text sg, ExtcallBiInject (S.inlineAssemblySem text sg)

/-- Existential (CompCert `ec_mem_inject`-like) form of the same property. -/
def ExtcallBiInjectPre (sem : ExtcallSem) : Prop :=
  ∀ (ge tge : Senv) (vargs : List Val) (m : Mem) (t : Trace) (vres : Val) (m' : Mem)
    (j k : MemInj) (tvargs : List Val) (tm : Mem),
    Senv.SymbolsInject j ge tge → Senv.SymbolsInject k tge ge →
    BiInject j k m tm → ValListBi j k vargs tvargs →
    sem ge vargs m t vres m' →
    ∃ j' k' tvres tm', sem tge tvargs tm t tvres tm' ∧
      BiInject j' k' m' tm' ∧ ValBi j' k' vres tvres ∧
      MemInj.Incr j j' ∧ MemInj.Incr k k' ∧
      Mem.InjectSeparated j j' m tm ∧ Mem.InjectSeparated k k' tm m

theorem extcallBiInject_of_pre {sem : ExtcallSem} (hp : ExtcallBiInjectPre sem)
    (hd : SemTraceDeterminate sem) : ExtcallBiInject sem := by
  intro ge tge vargs m t vres m' j k tvargs tm tvres tm' hsj hsk h hargs hc htc
  obtain ⟨j', k', tvres₂, tm₂, htc₂, hb, hv, hij, hik, hsj', hsk'⟩ :=
    hp ge tge vargs m t vres m' j k tvargs tm hsj hsk h hargs hc
  obtain ⟨rfl, rfl⟩ := hd _ _ _ _ _ _ _ _ htc₂ htc
  exact ⟨j', k', hb, hv, hij, hik, hsj', hsk'⟩

/-- The existential form plus `ExtSpecTraceDeterminate S` (determinacy given
the trace of the two opaque semantics only) gives the hypothesis. -/
theorem biInjectProperties_of_pre {S : ExtSpec} (hdet : ExtSpecTraceDeterminate S)
    (hext : ∀ name sg, ExtcallBiInjectPre (S.externalFunctionsSem name sg))
    (hasm : ∀ text sg, ExtcallBiInjectPre (S.inlineAssemblySem text sg)) :
    BiInjectProperties S where
  externalFunctions name sg :=
    extcallBiInject_of_pre (hext name sg) (hdet.externalFunctions name sg)
  inlineAssembly text sg :=
    extcallBiInject_of_pre (hasm text sg) (hdet.inlineAssembly text sg)

/-! ## The hypothesis is derivable

`ExtcallBiInject` follows from `ExtcallInjectWf` and determinacy given the
trace (`MemBiInjectDelta.keyLemma`): the two existential witnesses of
`ExtcallInjectWf`, in both directions, are restricted to their mutual part and
their displacements normalised. -/

/-- An injection-compatible external semantics, determinate given the trace,
satisfies `ExtcallBiInject`. -/
theorem extcallBiInject_of_inject {sem : ExtcallSem} (hinj : ExtcallInjectWf sem)
    (hd : SemTraceDeterminate sem) : ExtcallBiInject sem := by
  intro ge tge vargs m t vres m' j k tvargs tm tvres tm' hsj hsk h hargs hc htc
  obtain ⟨j', k', ⟨hinv, hf, hg, hwf, htwf⟩, ⟨hv, htv⟩, hij, hik, hsj', hsk'⟩ :=
    keyLemma hinj hd ge tge vargs m t vres m' j k tvargs tm tvres tm' hsj hsk
      h.inv h.fwd h.bwd h.wf h.twf hargs.1 hargs.2 hc htc
  exact ⟨j', k', ⟨hinv, hf, hg, hwf, htwf⟩, ⟨hv, htv⟩, hij, hik, hsj', hsk'⟩

/-- `BiInjectProperties S` is a consequence of `S.Properties` and the
determinacy given the trace of the two opaque semantics. -/
theorem biInjectProperties_of_traceDet {S : ExtSpec} (hS : S.Properties)
    (hdet : ExtSpecTraceDeterminate S) : BiInjectProperties S where
  externalFunctions name sg :=
    extcallBiInject_of_inject (hS.externalFunctionsInject name sg)
      (hdet.externalFunctions name sg)
  inlineAssembly text sg :=
    extcallBiInject_of_inject (hS.inlineAssemblyInject text sg)
      (hdet.inlineAssembly text sg)

/-- `BiInjectProperties S` from `S.Properties` and exact-trace determinacy
(a special case of `biInjectProperties_of_traceDet`). -/
theorem biInjectProperties_of {S : ExtSpec} (hS : S.Properties)
    (hdet : ExtSpecDeterminate S) : BiInjectProperties S :=
  biInjectProperties_of_traceDet hS (.of_determinate hdet)

/-! ## Helpers -/

theorem injectSeparated_refl (f : MemInj) (m tm : Mem) : Mem.InjectSeparated f f m tm := by
  intro b tb delta hn hm
  rw [hn] at hm
  contradiction

/-- Identity witnesses, for calls that leave both memories unchanged. -/
private theorem same_witness {j k : MemInj} {m tm m' tm' : Mem} {v tv : Val}
    (h : BiInject j k m' tm') (hv : ValBi j k v tv) :
    ∃ j' k', BiInject j' k' m' tm' ∧ ValBi j' k' v tv ∧
      MemInj.Incr j j' ∧ MemInj.Incr k k' ∧
      Mem.InjectSeparated j j' m tm ∧ Mem.InjectSeparated k k' tm m :=
  ⟨j, k, h, hv, MemInj.incr_refl j, MemInj.incr_refl k,
    injectSeparated_refl j m tm, injectSeparated_refl k tm m⟩

theorem ValListBi.cons_inv {j k : MemInj} {v tv : Val} {vs tvs : List Val}
    (h : ValListBi j k (v :: vs) (tv :: tvs)) : ValBi j k v tv ∧ ValListBi j k vs tvs := by
  obtain ⟨h₁, h₂⟩ := h
  cases h₁ with
  | cons a b =>
      cases h₂ with
      | cons c d => exact ⟨⟨a, c⟩, ⟨b, d⟩⟩

theorem valBi_undef (j k : MemInj) : ValBi j k .Vundef .Vundef := ⟨.undef _, .undef _⟩

theorem ValBi.loadResult {j k : MemInj} {v tv : Val} (chunk : MemoryChunk)
    (h : ValBi j k v tv) : ValBi j k (Val.loadResult chunk v) (Val.loadResult chunk tv) :=
  ⟨Val.loadResult_inject chunk h.1, Val.loadResult_inject chunk h.2⟩

theorem vptrofs_inj {a b : Ptrofs} (h : Val.Vptrofs a = Val.Vptrofs b) : a = b := by
  unfold Val.Vptrofs at h
  simp only [Archi.ptr64, if_true, Val.Vlong.injEq, Ptrofs.toInt64, Ptrofs.unsigned,
    Wrd.unsigned, Wrd.repr] at h
  simpa using h

private theorem inject_long_eq {f : MemInj} {x y : I64}
    (h : Val.Inject f (.Vlong x) (.Vlong y)) : x = y := by
  cases h; rfl

theorem ValBi.vptrofs {j k : MemInj} {a b : Ptrofs}
    (h : ValBi j k (Val.Vptrofs a) (Val.Vptrofs b)) : a = b := by
  apply vptrofs_inj
  have h1 := h.1
  unfold Val.Vptrofs at h1 ⊢
  simp only [Archi.ptr64, if_true] at h1 ⊢
  exact congrArg Val.Vlong (inject_long_eq h1)

theorem valBi_vptrofs (j k : MemInj) (a : Ptrofs) : ValBi j k (Val.Vptrofs a) (Val.Vptrofs a) :=
  valBi_of_nonptr j k (by intro b o; unfold Val.Vptrofs; simp [Archi.ptr64])

/-- Event values matched on both sides denote related values. -/
theorem eventvalMatch_bi {j k : MemInj} (hinv : InvPair j k) {ge tge : Senv}
    (hs : Senv.SymbolsInject j ge tge) {ev : Eventval} {ty : Typ} {v tv : Val}
    (he : EventvalMatch ge ev ty v) (hte : EventvalMatch tge ev ty tv) : ValBi j k v tv := by
  cases he with
  | ev_match_int i => cases hte; exact valBi_of_nonptr j k (fun _ _ h => nomatch h)
  | ev_match_long i => cases hte; exact valBi_of_nonptr j k (fun _ _ h => nomatch h)
  | ev_match_float x => cases hte; exact valBi_of_nonptr j k (fun _ _ h => nomatch h)
  | ev_match_single x => cases hte; exact valBi_of_nonptr j k (fun _ _ h => nomatch h)
  | ev_match_ptr id b ofs hpub hfind =>
      cases hte with
      | ev_match_ptr _ tb _ _ htfind =>
          obtain ⟨b₂, hm, hfind₂⟩ := hs.publicMapped id b hpub hfind
          rw [htfind] at hfind₂
          cases hfind₂
          exact valBi_ptr hinv ofs hm

theorem allocInj_separated {j : MemInj} {m tm : Mem} :
    Mem.InjectSeparated j (Mem.allocInj j m.nextblock tm.nextblock) m tm := by
  intro b tb delta hn hm
  by_cases hb : b = m.nextblock
  · subst hb
    rw [Mem.allocInj_new] at hm
    cases hm
    exact ⟨Mem.fresh_block_alloc m 0 0, Mem.fresh_block_alloc tm 0 0⟩
  · rw [Mem.allocInj_other _ hb, hn] at hm
    cases hm

/-! ## Builtins satisfy `ExtcallBiInject` -/

theorem knownBuiltin_biInject (bf : StandardBuiltin) : ExtcallBiInject (KnownBuiltinSem bf) := by
  intro ge tge vargs m t vres m' j k tvargs tm tvres tm' _ _ h hargs hc htc
  cases hc with
  | known_builtin_sem_intro _ _ hsem =>
      cases htc with
      | known_builtin_sem_intro _ _ htsem =>
          obtain ⟨r₁, hr₁, hv₁⟩ := builtinFunctionSem_inject j bf hargs.1 hsem
          obtain ⟨r₂, hr₂, hv₂⟩ := builtinFunctionSem_inject k bf hargs.2 htsem
          rw [htsem] at hr₁; cases hr₁
          rw [hsem] at hr₂; cases hr₂
          exact same_witness h ⟨hv₁, hv₂⟩

theorem debug_biInject : ExtcallBiInject ExtcallDebugSem := by
  intro ge tge vargs m t vres m' j k tvargs tm tvres tm' _ _ h _ hc htc
  cases hc; cases htc
  exact same_witness h (valBi_undef j k)

theorem annot_biInject (text : String) (tys : List Typ) :
    ExtcallBiInject (ExtcallAnnotSem text tys) := by
  intro ge tge vargs m t vres m' j k tvargs tm tvres tm' _ _ h _ hc htc
  cases hc; cases htc
  exact same_witness h (valBi_undef j k)

theorem annotVal_biInject (text : String) (ty : Typ) :
    ExtcallBiInject (ExtcallAnnotValSem text ty) := by
  intro ge tge vargs m t vres m' j k tvargs tm tvres tm' _ _ h hargs hc htc
  cases hc; cases htc
  exact same_witness h (ValListBi.cons_inv hargs).1

theorem volatileLoad_biInject (chunk : MemoryChunk) :
    ExtcallBiInject (VolatileLoadSem chunk) := by
  intro ge tge vargs m t vres m' j k tvargs tm tvres tm' hsj _ h hargs hc htc
  cases hc with
  | volatile_load_sem_intro b ofs _ _ v hvl =>
      cases htc with
      | volatile_load_sem_intro tb tofs _ _ tv htvl =>
          obtain ⟨bt, δ, hm, heq⟩ := (ValListBi.cons_inv hargs).1.ptr_left
          have hδ : δ = 0 := by
            cases hvl with
            | volatile_load_vol id _ _ _ hid _ => exact (hsj.mappedSymbols id b bt δ hm hid).1
            | volatile_load_nonvol _ _ hl =>
                have hsize : 0 < chunk.size := by cases chunk <;> decide
                exact h.inv.anchored_of_perm h.fwd h.bwd h.wf hm
                  (Mem.rangePerm_first (by omega) (load_max h.wf hl))
                  (ptrofs_unsigned_nonneg _) (ptrofs_unsigned_le_max _)
          subst hδ
          rw [ptrofs_add_repr_zero] at heq
          cases heq
          cases hvl with
          | volatile_load_vol id ev _ _ _ hev =>
              cases htvl with
              | volatile_load_vol _ _ _ _ _ htev =>
                  exact same_witness h ((eventvalMatch_bi h.inv hsj hev htev).loadResult chunk)
          | volatile_load_nonvol _ _ hl =>
              cases htvl with
              | volatile_load_nonvol _ _ htl =>
                  obtain ⟨tv', htl', hv⟩ := h.load hm hl
                  rw [htl] at htl'; cases htl'
                  exact same_witness h hv

theorem volatileStore_biInject (chunk : MemoryChunk) :
    ExtcallBiInject (VolatileStoreSem chunk) := by
  intro ge tge vargs m t vres m' j k tvargs tm tvres tm' hsj _ h hargs hc htc
  cases hc with
  | volatile_store_sem_intro b ofs _ v _ _ hvs =>
      cases htc with
      | volatile_store_sem_intro tb tofs _ tv _ _ htvs =>
          obtain ⟨hp, hrest⟩ := ValListBi.cons_inv hargs
          have hv := (ValListBi.cons_inv hrest).1
          obtain ⟨bt, δ, hm, heq⟩ := hp.ptr_left
          have hδ : δ = 0 := by
            cases hvs with
            | volatile_store_vol id _ _ _ hid => exact (hsj.mappedSymbols id b bt δ hm hid).1
            | volatile_store_nonvol _ _ _ hs =>
                have hva : Mem.validAccess m chunk b (Ptrofs.unsigned ofs) .Writable = true := by
                  unfold Mem.store at hs
                  split at hs
                  · assumption
                  · contradiction
                simp only [Mem.validAccess, Bool.and_eq_true] at hva
                have hsize : 0 < chunk.size := by cases chunk <;> decide
                exact h.inv.anchored_of_perm h.fwd h.bwd h.wf hm
                  (Mem.rangePerm_first (by omega) hva.1)
                  (ptrofs_unsigned_nonneg _) (ptrofs_unsigned_le_max _)
          subst hδ
          rw [ptrofs_add_repr_zero] at heq
          cases heq
          cases hvs with
          | volatile_store_vol =>
              cases htvs with
              | volatile_store_vol => exact same_witness h (valBi_undef j k)
          | volatile_store_nonvol _ _ _ hs =>
              cases htvs with
              | volatile_store_nonvol _ _ _ hts =>
                  obtain ⟨tm'', hts', h'⟩ := h.store hm hv hs
                  rw [hts] at hts'; cases hts'
                  exact same_witness h' (valBi_undef j k)

theorem malloc_biInject : ExtcallBiInject ExtcallMallocSem := by
  intro ge tge vargs m t vres m' j k tvargs tm tvres tm' _ _ h hargs hc htc
  cases hc with
  | extcall_malloc_sem_intro sz _ m₁ b _ halloc hs =>
      cases htc with
      | extcall_malloc_sem_intro tsz _ tm₁ tb _ htalloc hts =>
          have hsz := (ValListBi.cons_inv hargs).1.vptrofs
          subst hsz
          have hm₁ := congrArg Prod.fst halloc.symm
          have hb := congrArg Prod.snd halloc.symm
          have htm₁ := congrArg Prod.fst htalloc.symm
          have htb := congrArg Prod.snd htalloc.symm
          simp only [Mem.alloc_result] at hb htb
          subst hm₁ hb htm₁ htb
          have h₁ := h.alloc (-MemoryChunk.Mptr.size) (Ptrofs.unsigned sz)
          have hnew : Mem.allocInj j m.nextblock tm.nextblock m.nextblock =
              some (tm.nextblock, 0) := Mem.allocInj_new _ _ _
          obtain ⟨tm'', hts', h'⟩ := h₁.store hnew (valBi_vptrofs _ _ sz) hs
          rw [hts] at hts'; cases hts'
          obtain ⟨hij, hik⟩ := h.alloc_incr
          exact ⟨_, _, h', valBi_ptr h₁.inv _ hnew, hij, hik,
            allocInj_separated, allocInj_separated⟩

private theorem not_valBi_nullptr_ptr {j k : MemInj} {b : Block} {o : Ptrofs}
    (h : ValBi j k Val.Vnullptr (.Vptr b o)) : False := by
  have h1 := h.1
  unfold Val.Vnullptr at h1
  simp only [Archi.ptr64, if_true] at h1
  cases h1

theorem free_biInject : ExtcallBiInject ExtcallFreeSem := by
  intro ge tge vargs m t vres m' j k tvargs tm tvres tm' _ _ h hargs hc htc
  cases hc with
  | extcall_free_sem_ptr b lo sz _ _ hl hf =>
      cases htc with
      | extcall_free_sem_ptr tb tlo tsz _ _ htl htf =>
          obtain ⟨bt, δ, hm, heq⟩ := (ValListBi.cons_inv hargs).1.ptr_left
          have hδ : δ = 0 := by
            have hr := load_max h.wf hl
            have hsz : MemoryChunk.Mptr.size = 8 := by decide
            rw [hsz] at hr
            have hp := rangePerm_perm_at hr (i := Ptrofs.unsigned lo - 1) (by omega) (by omega)
            exact h.inv.anchored h.fwd h.bwd hm lo (.inr (perm_max_nonempty h.wf hp))
          subst hδ
          rw [ptrofs_add_repr_zero] at heq
          cases heq
          obtain ⟨tv, htl', hv⟩ := h.load hm hl
          rw [htl] at htl'; cases htl'
          have hsz := hv.vptrofs
          subst hsz
          obtain ⟨tm'', htf', h'⟩ := h.free hm hf
          rw [htf] at htf'; cases htf'
          exact same_witness h' (valBi_undef j k)
      | extcall_free_sem_null _ =>
          exact absurd (ValListBi.cons_inv hargs).1.symm (fun hc => not_valBi_nullptr_ptr hc)
  | extcall_free_sem_null _ =>
      cases htc with
      | extcall_free_sem_ptr tb tlo tsz _ _ _ _ =>
          exact (not_valBi_nullptr_ptr (ValListBi.cons_inv hargs).1).elim
      | extcall_free_sem_null _ => exact same_witness h (valBi_undef j k)

theorem memcpy_biInject (sz al : Int) : ExtcallBiInject (ExtcallMemcpySem sz al) := by
  intro ge tge vargs m t vres m' j k tvargs tm tvres tm' _ _ h hargs hc htc
  cases hc with
  | extcall_memcpy_sem_intro bdst odst bsrc osrc _ bytes _ _ _ _ _ _ _ hl hs =>
      cases htc with
      | extcall_memcpy_sem_intro tbdst todst tbsrc tosrc _ tbytes _ _ _ _ _ _ _ htl hts =>
          obtain ⟨hd, hrest⟩ := ValListBi.cons_inv hargs
          obtain ⟨bts, tos, tbytes', heqs, htl', hb⟩ :=
            h.loadbytes_ptr (ValListBi.cons_inv hrest).1 hl
          cases heqs
          rw [htl] at htl'; cases htl'
          obtain ⟨btd, tod, tm'', heqd, hts', h'⟩ := h.storebytes_ptr hd hb hs
          cases heqd
          rw [hts] at hts'; cases hts'
          exact same_witness h' (valBi_undef j k)

/-- Every external function satisfies `ExtcallBiInject` under the hypothesis
on the two opaque semantics. -/
theorem externalCall_biInject {S : ExtSpec} (hBi : BiInjectProperties S)
    (ef : ExternalFunction) : ExtcallBiInject (CompCert.externalCall S ef) := by
  cases ef with
  | EF_external name sg => exact hBi.externalFunctions name sg
  | EF_builtin name sg | EF_runtime name sg =>
      show ExtcallBiInject (builtinOrExternalSem S name sg)
      unfold builtinOrExternalSem
      split
      · exact knownBuiltin_biInject _
      · exact hBi.externalFunctions name sg
  | EF_vload chunk => exact volatileLoad_biInject chunk
  | EF_vstore chunk => exact volatileStore_biInject chunk
  | EF_malloc => exact malloc_biInject
  | EF_free => exact free_biInject
  | EF_memcpy sz al => exact memcpy_biInject sz al
  | EF_annot _ text tys => exact annot_biInject text tys
  | EF_annot_val _ text ty => exact annotVal_biInject text ty
  | EF_inline_asm text sg _ => exact hBi.inlineAssembly text sg
  | EF_debug => exact debug_biInject

/-! ## Main theorems -/

/-- **External calls preserve the bi-injection.**  A source external call on
arguments related to the target ones is defined in the target with the same
trace; the results are related by an extended bi-injection.  The call leaves
unmapped source locations (lifted locals) unchanged, and also target
locations out of reach of the source. -/
theorem BiInject.externalCall (S : ExtSpec) (hS : S.Properties) (hBi : BiInjectProperties S)
    (ef : ExternalFunction) {ge tge : Senv} {j k : MemInj} {m tm m' : Mem}
    {vargs tvargs : List Val} {t : Trace} {vres : Val}
    (hsj : Senv.SymbolsInject j ge tge) (hsk : Senv.SymbolsInject k tge ge)
    (h : BiInject j k m tm) (hargs : ValListBi j k vargs tvargs)
    (hc : CompCert.externalCall S ef ge vargs m t vres m') :
    ∃ j' k' tvres tm', CompCert.externalCall S ef tge tvargs tm t tvres tm' ∧
      BiInject j' k' m' tm' ∧ ValBi j' k' vres tvres ∧
      MemInj.Incr j j' ∧ MemInj.Incr k k' ∧
      Mem.InjectSeparated j j' m tm ∧ Mem.InjectSeparated k k' tm m ∧
      Mem.UnchangedOn (Mem.LocUnmapped j) m m' ∧
      Mem.UnchangedOn (Mem.LocOutOfReach j m) tm tm' := by
  obtain ⟨_, tvres, tm', htc, _, _, hun, hout, _, _, _, _⟩ :=
    externalCall_inject_wf_of_wf S hS builtinExternalInjectWf ef ge tge vargs m t vres m'
      j tm tvargs hsj hc h.fwd hargs.1 h.wf h.twf
  obtain ⟨j', k', hb, hv, hij, hik, hsepj, hsepk⟩ :=
    externalCall_biInject hBi ef ge tge vargs m t vres m' j k tvargs tm tvres tm'
      hsj hsk h hargs hc htc
  exact ⟨j', k', tvres, tm', htc, hb, hv, hij, hik, hsepj, hsepk, hun, hout⟩

/-- **Reflection for external calls.**  A target external call on related
arguments is defined in the source with the same trace, and the results are
related by an extended bi-injection. -/
theorem BiInject.externalCall_reflect (S : ExtSpec) (hS : S.Properties)
    (hBi : BiInjectProperties S)
    (ef : ExternalFunction) {ge tge : Senv} {j k : MemInj} {m tm tm' : Mem}
    {vargs tvargs : List Val} {t : Trace} {tvres : Val}
    (hsj : Senv.SymbolsInject j ge tge) (hsk : Senv.SymbolsInject k tge ge)
    (h : BiInject j k m tm) (hargs : ValListBi j k vargs tvargs)
    (htc : CompCert.externalCall S ef tge tvargs tm t tvres tm') :
    ∃ j' k' vres m', CompCert.externalCall S ef ge vargs m t vres m' ∧
      BiInject j' k' m' tm' ∧ ValBi j' k' vres tvres ∧
      MemInj.Incr j j' ∧ MemInj.Incr k k' ∧
      Mem.InjectSeparated j j' m tm ∧ Mem.InjectSeparated k k' tm m ∧
      Mem.UnchangedOn (Mem.LocUnmapped k) tm tm' ∧
      Mem.UnchangedOn (Mem.LocOutOfReach k tm) m m' := by
  obtain ⟨k', j', vres, m', hc, hb, hv, hik, hij, hsepk, hsepj, hun, hout⟩ :=
    h.symm.externalCall S hS hBi ef hsk hsj hargs.symm htc
  exact ⟨j', k', vres, m', hc, hb.symm, hv.symm, hij, hik, hsepj, hsepk, hun, hout⟩

end MemBiInject
end SafeCompCert
