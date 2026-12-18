/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.ExternalDeterminacy
import SafeCompCert.MemBiInjectExternal

/-!
# Non-vacuity of the external-call hypotheses

The final theorems assume hypotheses on the external-call specification `S`:

* the iff theorem and its consequences (`SafeCompCertMain.csemSafe_iff_safeCsharpminorSafe`,
  `SafeCompCertMain.csemSafe_erase`, `SafeCsharpminorFinalAssembly`,
  `SafeSimplLocalsReflect.Final`): `S.Properties`, `S.SingleEvents` and
  `ExternalDeterminacy.ExtSpecDeterminate S` (exact-trace determinacy);
* the safe direction (`SafeCompCertMain.csemSafe_of_safeCsharpminorSafe`,
  `CsemTCBProof.cSem_safe_of_scmSafe`): `S.Properties` and
  `ExternalDeterminacy.ExtSpecTraceDeterminate S` (determinacy given the
  trace).

The renaming invariance `MemBiInject.BiInjectProperties S` used internally by
the SafeSimplLocals proof follows from `S.Properties` and
`ExtSpecTraceDeterminate S` (`MemBiInject.biInjectProperties_of_traceDet`),
hence also from `ExtSpecDeterminate S` (`MemBiInject.biInjectProperties_of`).

Two witnesses:

* `noExternals`, whose external functions and inline assembly have no
  behaviour at all, satisfies all the hypotheses (`noExternals_hypotheses`,
  and `noExternals_traceDeterminate` for the weaker `ExtSpecTraceDeterminate`).
  Builtins keep their real semantics, whatever `S` is.  This contrasts with
  the port's `ExternalCallDeterminate S`, which holds for no `S`
  (`ExternalDeterminacy.externalCallDeterminate_false`).
* `inputOnly` has one external function, `getchar`, which returns any `int`
  `c` and records it in the trace (`Event_syscall "getchar" [] (EVint c)`),
  memory unchanged.  It satisfies `Properties`, `SingleEvents` and
  `ExtSpecTraceDeterminate` (`inputOnly_hypotheses`), so the safe direction
  applies to it, but not `ExtSpecDeterminate` (`inputOnly_not_determinate`:
  two runs from the same state have different traces), so the iff theorem
  does not.  `ExtSpecTraceDeterminate` is therefore strictly weaker than
  `ExtSpecDeterminate`.
-/

namespace SafeCompCert
namespace ExtSpecNonVacuity

open CompCert
open ExternalDeterminacy
open MemBiInject

/-- The external-call specification in which no external function and no
inline assembly fragment can be called (all their semantics are empty). -/
def noExternals : ExtSpec where
  externalFunctionsSem _ _ _ _ _ _ _ _ := False
  inlineAssemblySem _ _ _ _ _ _ _ _ := False

theorem noExternals_properties : noExternals.Properties where
  externalFunctionsNextblock _ _ _ _ _ _ _ _ h := h.elim
  inlineAssemblyNextblock _ _ _ _ _ _ _ _ h := h.elim
  externalFunctionsInject _ _ _ _ _ _ _ _ _ _ _ _ _ h := h.elim
  inlineAssemblyInject _ _ _ _ _ _ _ _ _ _ _ _ _ h := h.elim
  externalFunctionsPreservesWf _ _ _ _ _ _ _ _ h := h.elim
  inlineAssemblyPreservesWf _ _ _ _ _ _ _ _ h := h.elim
  externalFunctionsWellTyped _ _ _ _ _ _ _ _ h := h.elim
  inlineAssemblyWellTyped _ _ _ _ _ _ _ _ h := h.elim
  externalFunctionsMaxPerm _ _ _ _ _ _ _ _ h := h.elim
  inlineAssemblyMaxPerm _ _ _ _ _ _ _ _ h := h.elim
  externalFunctionsReadonly _ _ _ _ _ _ _ _ _ _ _ _ h := h.elim
  inlineAssemblyReadonly _ _ _ _ _ _ _ _ _ _ _ _ h := h.elim
  externalFunctionsMemExtends _ _ _ _ _ _ _ _ _ _ h := h.elim
  inlineAssemblyMemExtends _ _ _ _ _ _ _ _ _ _ h := h.elim

theorem noExternals_singleEvents : noExternals.SingleEvents :=
  ⟨fun _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ h => h.elim⟩

theorem noExternals_determinate : ExtSpecDeterminate noExternals where
  externalFunctions _ _ _ _ _ _ _ _ _ _ _ h := h.elim
  inlineAssembly _ _ _ _ _ _ _ _ _ _ _ h := h.elim

theorem noExternals_traceDeterminate : ExtSpecTraceDeterminate noExternals :=
  .of_determinate noExternals_determinate

theorem noExternals_biInject : BiInjectProperties noExternals where
  externalFunctions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h.elim
  inlineAssembly _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h.elim

/-- **Non-vacuity.**  The hypotheses of the final theorems on the
external-call specification (with the derived `BiInjectProperties`) hold
together, for `noExternals`. -/
theorem noExternals_hypotheses :
    noExternals.Properties ∧ noExternals.SingleEvents ∧
      ExtSpecDeterminate noExternals ∧ BiInjectProperties noExternals :=
  ⟨noExternals_properties, noExternals_singleEvents, noExternals_determinate,
    noExternals_biInject⟩

/-- The hypotheses are satisfiable, stated without naming a witness. -/
theorem externalHypotheses_satisfiable :
    ∃ S : ExtSpec, S.Properties ∧ S.SingleEvents ∧
      ExtSpecDeterminate S ∧ BiInjectProperties S :=
  ⟨noExternals, noExternals_hypotheses⟩

/-- The derived program-level determinacy is not vacuous either: for every
program, all external calls of `noExternals`, builtins included, are
determinate at its global environment once it has no volatile block. -/
theorem noExternals_determinateOn {F V : Type} (p : Program F V)
    (hvol : NoVolatile (Genv.toSenv (Genv.globalenv p))) :
    ExternalCallDeterminateOn noExternals (Genv.toSenv (Genv.globalenv p)) :=
  externalCallDeterminateOn_globalenv noExternals_determinate p hvol

/-! ## An input external: `getchar` -/

/-- `getchar` takes no argument, returns any `int` `c`, records it in the
trace and leaves the memory unchanged: the state of the input stream (libc's
`FILE`) is outside the program's memory, a modelling choice. -/
inductive GetcharSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | intro (m : Mem) (c : I32) :
      GetcharSem ge [] m [.Event_syscall "getchar" [] (.EVint c)] (.Vint c) m

/-- The external-call specification whose only external function is
`getchar` (with an `int` result); no inline assembly. -/
def inputOnly : ExtSpec where
  externalFunctionsSem name sg ge vargs m t vres m' :=
    name = "getchar" ∧ sg.sigRes = .Xint ∧ GetcharSem ge vargs m t vres m'
  inlineAssemblySem _ _ _ _ _ _ _ _ := False

theorem inputOnly_properties : inputOnly.Properties where
  externalFunctionsNextblock _ _ _ _ _ _ _ _ h := by
    obtain ⟨_, _, h⟩ := h; cases h; exact Nat.le_refl _
  inlineAssemblyNextblock _ _ _ _ _ _ _ _ h := h.elim
  externalFunctionsInject name sg := by
    intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ _ hcall hm hargs hwf₁ hwf₁'
    obtain ⟨hn, hs, hcall⟩ := hcall
    cases hcall with
    | intro _ c =>
    cases hargs
    exact ⟨f, _, m₁', ⟨hn, hs, .intro m₁' c⟩, .int _, hm,
      Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _, MemInj.incr_refl f,
      MemBiInject.injectSeparated_refl f m₁ m₁', hwf₁, hwf₁'⟩
  inlineAssemblyInject _ _ _ _ _ _ _ _ _ _ _ _ _ h := h.elim
  externalFunctionsPreservesWf _ _ _ _ _ _ _ _ h hw := by
    obtain ⟨_, _, h⟩ := h; cases h; exact hw
  inlineAssemblyPreservesWf _ _ _ _ _ _ _ _ h := h.elim
  externalFunctionsWellTyped _ _ _ _ _ _ _ _ h := by
    obtain ⟨_, hs, h⟩ := h; cases h; rw [hs]; rfl
  inlineAssemblyWellTyped _ _ _ _ _ _ _ _ h := h.elim
  externalFunctionsMaxPerm _ _ _ _ _ _ _ _ h _ _ _ _ hp := by
    obtain ⟨_, _, h⟩ := h; cases h; exact hp
  inlineAssemblyMaxPerm _ _ _ _ _ _ _ _ h := h.elim
  externalFunctionsReadonly _ _ _ _ _ _ _ _ _ _ _ _ h _ _ hl _ := by
    obtain ⟨_, _, h⟩ := h; cases h; exact hl
  inlineAssemblyReadonly _ _ _ _ _ _ _ _ _ _ _ _ h := h.elim
  externalFunctionsMemExtends name sg := by
    intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
    obtain ⟨hn, hs, hcall⟩ := hcall
    cases hcall with
    | intro _ c =>
    cases hargs
    exact ⟨_, m₁', ⟨hn, hs, .intro m₁' c⟩, .refl _, hext⟩
  inlineAssemblyMemExtends _ _ _ _ _ _ _ _ _ _ h := h.elim

theorem inputOnly_singleEvents : inputOnly.SingleEvents :=
  ⟨fun _ _ _ _ _ _ _ _ h => by obtain ⟨_, _, h⟩ := h; cases h; simp,
   fun _ _ _ _ _ _ _ _ h => h.elim⟩

/-- Given the trace, the result of `getchar` is fixed: it is the event value. -/
theorem inputOnly_traceDeterminate : ExtSpecTraceDeterminate inputOnly where
  externalFunctions _ _ _ _ _ _ _ _ _ _ h₁ h₂ := by
    obtain ⟨_, _, h₁⟩ := h₁
    obtain ⟨_, _, h₂⟩ := h₂
    cases h₁ with
    | intro _ c₁ =>
    cases h₂ with
    | intro _ c₂ => exact ⟨rfl, rfl⟩
  inlineAssembly _ _ _ _ _ _ _ _ _ _ h := h.elim

/-- The signature `int (void)`. -/
def intSig : Signature := Signature.mk' [] .Xint

/-- The empty symbol environment. -/
def ge₀ : Senv := ⟨fun _ => none, fun _ => false, fun _ => none, fun _ => false, 1⟩

/-- `inputOnly` is not exact-trace determinate: two `getchar` runs from the
same state return `0` and `1`, with different traces. -/
theorem inputOnly_not_determinate : ¬ ExtSpecDeterminate inputOnly := by
  intro h
  have h0 : inputOnly.externalFunctionsSem "getchar" intSig ge₀ [] Mem.empty
      [.Event_syscall "getchar" [] (.EVint (Wrd.repr 32 0))] (.Vint (Wrd.repr 32 0)) Mem.empty :=
    ⟨rfl, rfl, .intro _ _⟩
  have h1 : inputOnly.externalFunctionsSem "getchar" intSig ge₀ [] Mem.empty
      [.Event_syscall "getchar" [] (.EVint (Wrd.repr 32 1))] (.Vint (Wrd.repr 32 1)) Mem.empty :=
    ⟨rfl, rfl, .intro _ _⟩
  have := (h.externalFunctions _ _ _ _ _ _ _ _ _ _ _ h0 h1).1
  simp at this
  exact absurd this (by decide)

/-- **Non-vacuity with inputs.**  `inputOnly` satisfies the hypotheses of
the safe direction (and `SingleEvents`, with the derived
`BiInjectProperties`), but not exact-trace determinacy. -/
theorem inputOnly_hypotheses :
    inputOnly.Properties ∧ inputOnly.SingleEvents ∧
      ExtSpecTraceDeterminate inputOnly ∧ BiInjectProperties inputOnly ∧
      ¬ ExtSpecDeterminate inputOnly :=
  ⟨inputOnly_properties, inputOnly_singleEvents, inputOnly_traceDeterminate,
    biInjectProperties_of_traceDet inputOnly_properties inputOnly_traceDeterminate,
    inputOnly_not_determinate⟩

/-- `ExtSpecTraceDeterminate` is strictly weaker than `ExtSpecDeterminate`,
even together with the other hypotheses on `S`. -/
theorem traceDeterminate_strictly_weaker :
    ∃ S : ExtSpec, S.Properties ∧ S.SingleEvents ∧
      ExtSpecTraceDeterminate S ∧ ¬ ExtSpecDeterminate S :=
  ⟨inputOnly, inputOnly_properties, inputOnly_singleEvents, inputOnly_traceDeterminate,
    inputOnly_not_determinate⟩

end ExtSpecNonVacuity
end SafeCompCert
