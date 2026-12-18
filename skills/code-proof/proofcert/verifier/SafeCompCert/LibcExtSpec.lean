/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.ExtSpecNonVacuity

/-!
# Building an external-call specification from per-function specifications

The safe direction `SafeCompCertMain.csemSafe_of_safeCsharpminorSafe` is
parametric in an external-call specification `S : ExtSpec` and assumes
`S.Properties` and `ExternalDeterminacy.ExtSpecTraceDeterminate S`
(determinacy given the trace); the iff theorem
`SafeCompCertMain.csemSafe_iff_safeCsharpminorSafe` assumes in addition
`S.SingleEvents` and exact-trace determinacy `ExtSpecDeterminate S`.
This module gives a combinator that builds one `S` from a table of
per-function specifications, each one attached to an external name and a
signature, and reduces the hypotheses on `S` to one bundle of obligations
per table entry.

* `FunSpec`: an external name, a signature and an `ExtcallSem`.
* `FunProps sem sg`: the seven `ExtSpec.Properties` obligations of one
  external function (with the well-typedness obligation at `sg` only), trace
  length `≤ 1`, and determinacy given the trace (`SemTraceDeterminate`): an
  input function such as `getchar`, whose result is recorded in its event,
  satisfies it.
* `FunPropsDet sem sg`: the same with exact-trace determinacy
  (`SemDeterminate`), which every libc function but `getchar` satisfies
  (`FunPropsDet.toFunProps`).
* `ofTable tbl fallback`: the external function `name` at signature `sg` is
  the first entry of `tbl` whose name **and** signature are `name` and `sg`;
  if there is none, `fallback` decides.  A call to a table function with a
  different signature (for example an unprototyped declaration) is therefore
  not given the table semantics.  With `fallback := noExternals` it has no
  transition: the program is stuck, which counts as unsafe.
* `ofTable_hypotheses`: if every entry satisfies `FunProps` and `fallback`
  satisfies `Hypotheses` (`Properties`, `SingleEvents`,
  `ExtSpecTraceDeterminate`), so does `ofTable tbl fallback`;
  `ofTable_hypothesesDet`: the same with `FunPropsDet` and `HypothesesDet`
  (exact-trace determinacy).
-/

namespace SafeCompCert
namespace LibcExtSpec

open CompCert
open ExternalDeterminacy

/-- One external function: its C name, its CompCert signature, its
semantics. -/
structure FunSpec where
  name : String
  sig : Signature
  sem : ExtcallSem

/-- The obligations on one external function of signature `sg`; the
determinacy obligation is determinacy given the trace. -/
structure FunProps (sem : ExtcallSem) (sg : Signature) : Prop where
  nextblock : ExtcallNextblock sem
  inject : ExtcallInjectWf sem
  preservesWf : ExtcallPreservesWf sem
  wellTyped : ExtcallWellTyped sem sg
  maxPerm : ExtcallMaxPerm sem
  readonly : ExtcallReadonly sem
  memExtends : ExtcallMemExtends sem
  singleEvents : ∀ ge vargs m t vres m', sem ge vargs m t vres m' → t.length ≤ 1
  determinate : SemTraceDeterminate sem

/-- The obligations of `FunProps` with exact-trace determinacy (every libc
function but the input function `getchar`). -/
structure FunPropsDet (sem : ExtcallSem) (sg : Signature) : Prop where
  nextblock : ExtcallNextblock sem
  inject : ExtcallInjectWf sem
  preservesWf : ExtcallPreservesWf sem
  wellTyped : ExtcallWellTyped sem sg
  maxPerm : ExtcallMaxPerm sem
  readonly : ExtcallReadonly sem
  memExtends : ExtcallMemExtends sem
  singleEvents : ∀ ge vargs m t vres m', sem ge vargs m t vres m' → t.length ≤ 1
  determinate : SemDeterminate sem

theorem FunPropsDet.toFunProps {sem : ExtcallSem} {sg : Signature} (h : FunPropsDet sem sg) :
    FunProps sem sg :=
  ⟨h.nextblock, h.inject, h.preservesWf, h.wellTyped, h.maxPerm, h.readonly, h.memExtends,
    h.singleEvents, h.determinate.traceDeterminate⟩

/-- First table entry with this name and signature. -/
def lookup (tbl : List FunSpec) (name : String) (sg : Signature) : Option FunSpec :=
  tbl.find? (fun e => decide (e.name = name ∧ e.sig = sg))

theorem lookup_spec {tbl : List FunSpec} {name : String} {sg : Signature} {e : FunSpec}
    (h : lookup tbl name sg = some e) : e ∈ tbl ∧ e.name = name ∧ e.sig = sg := by
  unfold lookup at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [decide_eq_true_eq] at hp
  exact ⟨hm, hp⟩

/-- Table dispatch, with a fallback specification for the other names and
for inline assembly. -/
def ofTable (tbl : List FunSpec) (fallback : ExtSpec) : ExtSpec where
  externalFunctionsSem name sg :=
    match lookup tbl name sg with
    | some e => e.sem
    | none => fallback.externalFunctionsSem name sg
  inlineAssemblySem := fallback.inlineAssemblySem

/-- The hypotheses on an external-call specification: those of the safe
direction (`S.Properties`, `ExtSpecTraceDeterminate S`) and `SingleEvents`. -/
def Hypotheses (S : ExtSpec) : Prop :=
  S.Properties ∧ S.SingleEvents ∧ ExtSpecTraceDeterminate S

/-- The three hypotheses of the iff theorem
`SafeCompCertMain.csemSafe_iff_safeCsharpminorSafe` (exact-trace
determinacy). -/
def HypothesesDet (S : ExtSpec) : Prop :=
  S.Properties ∧ S.SingleEvents ∧ ExtSpecDeterminate S

theorem HypothesesDet.toHypotheses {S : ExtSpec} (h : HypothesesDet S) : Hypotheses S :=
  ⟨h.1, h.2.1, .of_determinate h.2.2⟩

section
variable {tbl : List FunSpec} {fallback : ExtSpec}

/-- Case analysis on the dispatch: the semantics of `name` at `sg` is either
the semantics of a table entry with that name and signature, or the
fallback's. -/
theorem ofTable_cases (name : String) (sg : Signature) :
    (∃ e, e ∈ tbl ∧ e.sig = sg ∧
        (ofTable tbl fallback).externalFunctionsSem name sg = e.sem) ∨
      (ofTable tbl fallback).externalFunctionsSem name sg =
        fallback.externalFunctionsSem name sg := by
  cases h : lookup tbl name sg with
  | some e =>
      obtain ⟨hm, _, hsg⟩ := lookup_spec h
      exact Or.inl ⟨e, hm, hsg, by simp [ofTable, h]⟩
  | none => exact Or.inr (by simp [ofTable, h])

/-- Every property of a semantics at its signature that holds for the table
entries and for the fallback holds for the dispatch. -/
theorem ofTable_forall (Q : Signature → ExtcallSem → Prop)
    (he : ∀ e ∈ tbl, Q e.sig e.sem) (hf : ∀ name sg, Q sg (fallback.externalFunctionsSem name sg)) :
    ∀ name sg, Q sg ((ofTable tbl fallback).externalFunctionsSem name sg) := by
  intro name sg
  rcases ofTable_cases (tbl := tbl) (fallback := fallback) name sg with
    ⟨e, hm, hsg, heq⟩ | heq
  · rw [heq, ← hsg]; exact he e hm
  · rw [heq]; exact hf name sg

/-- **Combinator theorem.**  Per-entry obligations and the fallback's
hypotheses give the hypotheses on the dispatch. -/
theorem ofTable_hypotheses (htbl : ∀ e ∈ tbl, FunProps e.sem e.sig)
    (hfb : Hypotheses fallback) : Hypotheses (ofTable tbl fallback) := by
  obtain ⟨hP, hSE, hD⟩ := hfb
  have key := ofTable_forall (tbl := tbl) (fallback := fallback)
  refine ⟨?_, ⟨?_, hSE.2⟩, ⟨?_, hD.inlineAssembly⟩⟩
  · exact {
      externalFunctionsNextblock := key (fun _ s => ExtcallNextblock s)
        (fun e h => (htbl e h).nextblock) hP.externalFunctionsNextblock
      inlineAssemblyNextblock := hP.inlineAssemblyNextblock
      externalFunctionsInject := key (fun _ s => ExtcallInjectWf s)
        (fun e h => (htbl e h).inject) hP.externalFunctionsInject
      inlineAssemblyInject := hP.inlineAssemblyInject
      externalFunctionsPreservesWf := key (fun _ s => ExtcallPreservesWf s)
        (fun e h => (htbl e h).preservesWf) hP.externalFunctionsPreservesWf
      inlineAssemblyPreservesWf := hP.inlineAssemblyPreservesWf
      externalFunctionsWellTyped := key (fun g s => ExtcallWellTyped s g)
        (fun e h => (htbl e h).wellTyped) hP.externalFunctionsWellTyped
      inlineAssemblyWellTyped := hP.inlineAssemblyWellTyped
      externalFunctionsMaxPerm := key (fun _ s => ExtcallMaxPerm s)
        (fun e h => (htbl e h).maxPerm) hP.externalFunctionsMaxPerm
      inlineAssemblyMaxPerm := hP.inlineAssemblyMaxPerm
      externalFunctionsReadonly := key (fun _ s => ExtcallReadonly s)
        (fun e h => (htbl e h).readonly) hP.externalFunctionsReadonly
      inlineAssemblyReadonly := hP.inlineAssemblyReadonly
      externalFunctionsMemExtends := key (fun _ s => ExtcallMemExtends s)
        (fun e h => (htbl e h).memExtends) hP.externalFunctionsMemExtends
      inlineAssemblyMemExtends := hP.inlineAssemblyMemExtends }
  · exact key (fun _ s => ∀ ge vargs m t vres m', s ge vargs m t vres m' → t.length ≤ 1)
      (fun e h => (htbl e h).singleEvents) hSE.1
  · exact key (fun _ s => SemTraceDeterminate s) (fun e h => (htbl e h).determinate)
      hD.externalFunctions

/-- **Combinator theorem, exact-trace determinacy.** -/
theorem ofTable_hypothesesDet (htbl : ∀ e ∈ tbl, FunPropsDet e.sem e.sig)
    (hfb : HypothesesDet fallback) : HypothesesDet (ofTable tbl fallback) := by
  obtain ⟨hP, hSE, _⟩ := ofTable_hypotheses (fun e h => (htbl e h).toFunProps) hfb.toHypotheses
  exact ⟨hP, hSE, ⟨ofTable_forall (fun _ s => SemDeterminate s) (fun e h => (htbl e h).determinate)
    hfb.2.2.externalFunctions, hfb.2.2.inlineAssembly⟩⟩

end

/-- The fallback with no behaviour satisfies the hypotheses. -/
theorem noExternals_hypothesesDet : HypothesesDet ExtSpecNonVacuity.noExternals :=
  ⟨ExtSpecNonVacuity.noExternals_properties, ExtSpecNonVacuity.noExternals_singleEvents,
    ExtSpecNonVacuity.noExternals_determinate⟩

theorem noExternals_hypotheses : Hypotheses ExtSpecNonVacuity.noExternals :=
  noExternals_hypothesesDet.toHypotheses

/-- Table dispatch where every other external function is stuck. -/
abbrev ofTableStrict (tbl : List FunSpec) : ExtSpec :=
  ofTable tbl ExtSpecNonVacuity.noExternals

theorem ofTableStrict_hypotheses {tbl : List FunSpec}
    (htbl : ∀ e ∈ tbl, FunProps e.sem e.sig) : Hypotheses (ofTableStrict tbl) :=
  ofTable_hypotheses htbl noExternals_hypotheses

theorem ofTableStrict_hypothesesDet {tbl : List FunSpec}
    (htbl : ∀ e ∈ tbl, FunPropsDet e.sem e.sig) : HypothesesDet (ofTableStrict tbl) :=
  ofTable_hypothesesDet htbl noExternals_hypothesesDet

/-! ## Helpers shared by the per-function specifications -/

theorem injectSeparated_refl (f : MemInj) (m₁ m₂ : Mem) :
    Mem.InjectSeparated f f m₁ m₂ := by
  intro b₁ b₂ delta hnone hsome
  rw [hnone] at hsome
  contradiction


/-! ## Entries for a family of signatures

A variadic C function such as `printf` has no single CompCert signature: the
frontend gives each call the signature of its actual (promoted) argument
types, with `cc_vararg = Some k`.  A `FamSpec` covers a decidable set of
signatures under one name.  Dispatch is still a function of `(name, sg)`, so
determinacy is unaffected; the semantics may depend on `sg`.

* `FamSpec`: a name, a Boolean test on signatures, a semantics per
  signature.
* `ofFamilies fams fallback`: the first family whose name is `name` and
  whose test accepts `sg`; otherwise `fallback`.
* `ofFamilies_hypotheses`: `FunProps (e.sem sg) sg` for every family `e` and
  every accepted `sg`, plus the fallback's hypotheses, give the hypotheses
  (`ofFamilies_hypothesesDet`: the same with `FunPropsDet`).

Exact entries keep precedence when a family is used as the fallback of
`ofTable`: `ofTable tbl (ofFamilies fams fallback)` looks up `tbl` first.
-/

/-- A family of signatures under one external name. -/
structure FamSpec where
  name : String
  accepts : Signature → Bool
  sem : Signature → ExtcallSem

/-- First family with this name accepting this signature. -/
def lookupFam (fams : List FamSpec) (name : String) (sg : Signature) : Option FamSpec :=
  fams.find? (fun e => decide (e.name = name) && e.accepts sg)

theorem lookupFam_spec {fams : List FamSpec} {name : String} {sg : Signature} {e : FamSpec}
    (h : lookupFam fams name sg = some e) : e ∈ fams ∧ e.name = name ∧ e.accepts sg = true := by
  unfold lookupFam at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨hm, hp⟩

/-- Family dispatch, with a fallback. -/
def ofFamilies (fams : List FamSpec) (fallback : ExtSpec) : ExtSpec where
  externalFunctionsSem name sg :=
    match lookupFam fams name sg with
    | some e => e.sem sg
    | none => fallback.externalFunctionsSem name sg
  inlineAssemblySem := fallback.inlineAssemblySem

/-- The obligations of a family: every accepted signature. -/
def FamProps (e : FamSpec) : Prop :=
  ∀ sg, e.accepts sg = true → FunProps (e.sem sg) sg

/-- The obligations of a family with exact-trace determinacy. -/
def FamPropsDet (e : FamSpec) : Prop :=
  ∀ sg, e.accepts sg = true → FunPropsDet (e.sem sg) sg

section
variable {fams : List FamSpec} {fallback : ExtSpec}

theorem ofFamilies_cases (name : String) (sg : Signature) :
    (∃ e, e ∈ fams ∧ e.accepts sg = true ∧
        (ofFamilies fams fallback).externalFunctionsSem name sg = e.sem sg) ∨
      (ofFamilies fams fallback).externalFunctionsSem name sg =
        fallback.externalFunctionsSem name sg := by
  cases h : lookupFam fams name sg with
  | some e =>
      obtain ⟨hm, _, hacc⟩ := lookupFam_spec h
      exact Or.inl ⟨e, hm, hacc, by simp [ofFamilies, h]⟩
  | none => exact Or.inr (by simp [ofFamilies, h])

theorem ofFamilies_forall (Q : Signature → ExtcallSem → Prop) (P : Signature → ExtcallSem → Prop)
    (hfams : ∀ e ∈ fams, ∀ sg, e.accepts sg = true → P sg (e.sem sg))
    (he : ∀ sem sg, P sg sem → Q sg sem)
    (hf : ∀ name sg, Q sg (fallback.externalFunctionsSem name sg)) :
    ∀ name sg, Q sg ((ofFamilies fams fallback).externalFunctionsSem name sg) := by
  intro name sg
  rcases ofFamilies_cases (fams := fams) (fallback := fallback) name sg with
    ⟨e, hm, hacc, heq⟩ | heq
  · rw [heq]; exact he _ _ (hfams e hm sg hacc)
  · rw [heq]; exact hf name sg

/-- **Family combinator theorem.** -/
theorem ofFamilies_hypotheses (hfams : ∀ e ∈ fams, FamProps e)
    (hfb : Hypotheses fallback) : Hypotheses (ofFamilies fams fallback) := by
  obtain ⟨hP, hSE, hD⟩ := hfb
  have key := fun Q => ofFamilies_forall (fams := fams) (fallback := fallback) Q
    (fun sg sem => FunProps sem sg) hfams
  refine ⟨?_, ⟨?_, hSE.2⟩, ⟨?_, hD.inlineAssembly⟩⟩
  · exact {
      externalFunctionsNextblock := key (fun _ s => ExtcallNextblock s)
        (fun _ _ h => h.nextblock) hP.externalFunctionsNextblock
      inlineAssemblyNextblock := hP.inlineAssemblyNextblock
      externalFunctionsInject := key (fun _ s => ExtcallInjectWf s)
        (fun _ _ h => h.inject) hP.externalFunctionsInject
      inlineAssemblyInject := hP.inlineAssemblyInject
      externalFunctionsPreservesWf := key (fun _ s => ExtcallPreservesWf s)
        (fun _ _ h => h.preservesWf) hP.externalFunctionsPreservesWf
      inlineAssemblyPreservesWf := hP.inlineAssemblyPreservesWf
      externalFunctionsWellTyped := key (fun g s => ExtcallWellTyped s g)
        (fun _ _ h => h.wellTyped) hP.externalFunctionsWellTyped
      inlineAssemblyWellTyped := hP.inlineAssemblyWellTyped
      externalFunctionsMaxPerm := key (fun _ s => ExtcallMaxPerm s)
        (fun _ _ h => h.maxPerm) hP.externalFunctionsMaxPerm
      inlineAssemblyMaxPerm := hP.inlineAssemblyMaxPerm
      externalFunctionsReadonly := key (fun _ s => ExtcallReadonly s)
        (fun _ _ h => h.readonly) hP.externalFunctionsReadonly
      inlineAssemblyReadonly := hP.inlineAssemblyReadonly
      externalFunctionsMemExtends := key (fun _ s => ExtcallMemExtends s)
        (fun _ _ h => h.memExtends) hP.externalFunctionsMemExtends
      inlineAssemblyMemExtends := hP.inlineAssemblyMemExtends }
  · exact key (fun _ s => ∀ ge vargs m t vres m', s ge vargs m t vres m' → t.length ≤ 1)
      (fun _ _ h => h.singleEvents) hSE.1
  · exact key (fun _ s => SemTraceDeterminate s) (fun _ _ h => h.determinate) hD.externalFunctions

/-- **Family combinator theorem, exact-trace determinacy.** -/
theorem ofFamilies_hypothesesDet (hfams : ∀ e ∈ fams, FamPropsDet e)
    (hfb : HypothesesDet fallback) : HypothesesDet (ofFamilies fams fallback) := by
  obtain ⟨hP, hSE, _⟩ := ofFamilies_hypotheses
    (fun e h sg hacc => (hfams e h sg hacc).toFunProps) hfb.toHypotheses
  exact ⟨hP, hSE, ⟨ofFamilies_forall (fun _ s => SemDeterminate s)
    (fun sg sem => FunPropsDet sem sg) hfams (fun _ _ h => h.determinate)
    hfb.2.2.externalFunctions, hfb.2.2.inlineAssembly⟩⟩

end

/-- Exact entries first, then families, then no transition. -/
abbrev ofTableFamStrict (tbl : List FunSpec) (fams : List FamSpec) : ExtSpec :=
  ofTable tbl (ofFamilies fams ExtSpecNonVacuity.noExternals)

theorem ofTableFamStrict_hypotheses {tbl : List FunSpec} {fams : List FamSpec}
    (htbl : ∀ e ∈ tbl, FunProps e.sem e.sig) (hfams : ∀ e ∈ fams, FamProps e) :
    Hypotheses (ofTableFamStrict tbl fams) :=
  ofTable_hypotheses htbl (ofFamilies_hypotheses hfams noExternals_hypotheses)

theorem ofTableFamStrict_hypothesesDet {tbl : List FunSpec} {fams : List FamSpec}
    (htbl : ∀ e ∈ tbl, FunPropsDet e.sem e.sig) (hfams : ∀ e ∈ fams, FamPropsDet e) :
    HypothesesDet (ofTableFamStrict tbl fams) :=
  ofTable_hypothesesDet htbl (ofFamilies_hypothesesDet hfams noExternals_hypothesesDet)

/-- Adding families does not change the semantics of a name that no family
carries. -/
theorem ofTableFamStrict_eq_of_name {tbl : List FunSpec} {fams : List FamSpec}
    {name : String} (hname : ∀ e ∈ fams, e.name ≠ name) (sg : Signature) :
    (ofTableFamStrict tbl fams).externalFunctionsSem name sg =
      (ofTableStrict tbl).externalFunctionsSem name sg := by
  have hnone : lookupFam fams name sg = none := by
    cases h : lookupFam fams name sg with
    | none => rfl
    | some e => exact absurd (lookupFam_spec h).2.1 (hname e (lookupFam_spec h).1)
  simp only [ofTableFamStrict, ofTableStrict, ofTable, ofFamilies, hnone]

end LibcExtSpec
end SafeCompCert
