/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Transport.Judgements

/-!
# Call judgements of external functions

The transport (`Transport/Theorems.lean`) has no hypothesis on the external-call specification
`S`.  What a program needs from `S` is local to its calls of external functions, and is exactly
the judgement of the external function definition: a call `Callstate (External ef …) args Kstop m`
takes one step, `step_external_function`, to `Returnstate v Kstop m'`, for each result
`externalCall S ef ge args m t v m'` of the specification, and nothing else.  Hence
(`callOK_external_iff`):

* `CallSafeS` of an external function is the **domain** condition: under `Pre`, the
  specification has at least one result (`ExtDomain`);
* `CallSpecS` is the **result** condition: under `Pre`, every result satisfies `Post`
  (`ExtResults`).

For a library specification such as `LibcSpec.libc`, these are the per-function properties of
its table entries (e.g. `strlen` on a readable NUL-terminated string has a result, and every
result is the length).
-/

namespace SafeCompCert
namespace CsemDirect
namespace Transport

open CompCert
open CompCert.Smallstep
open Bigstep (RetAtStop retAtStop_no_stepT)

universe u

variable {S : ExtSpec} {p : CsyntaxProgram} {X : Type u}
  {Pre : Mem → List Val → X → Prop} {Post : X → List Val → Mem → Trace → Val → Mem → Prop}

/-- The only Cstrategy step of an external call state. -/
theorem strategy_step_external_inv {ge : CGenv} {ef : ExternalFunction} {targs : List CType}
    {tres : CType} {cc : CallingConvention} {args : List Val} {k : Cont} {m : Mem} {t : Trace}
    {s : CState} (h : Cstrategy.Step S ge (.Callstate (.External ef targs tres cc) args k m) t s) :
    ∃ v m', s = .Returnstate v k m' ∧ externalCall S ef ge args m t v m' := by
  rcases h with h | h
  · cases h
  · cases h with
    | step_external_function _ _ _ _ _ _ _ v _ m' hext => exact ⟨v, m', rfl, hext⟩

/-- A run from a terminal state stays there. -/
theorem star_kret_eq {ge : CGenv} {s s' : CState} {t : Trace} (hk : RetAtStop s)
    (h : Star (Cstrategy.Step S ge) s t s') : s' = s ∧ t = [] := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step hs _ => exact absurd hs (retAtStop_no_stepT hk)

/-- The domain condition of an external function under `Pre`. -/
def ExtDomain (S : ExtSpec) (p : CsyntaxProgram) (ef : ExternalFunction)
    (Pre : Mem → List Val → X → Prop) : Prop :=
  ∀ m args x, Pre m args x → ∃ t v m', externalCall S ef (globalenvC p) args m t v m'

/-- The result condition of an external function under `Pre`. -/
def ExtResults (S : ExtSpec) (p : CsyntaxProgram) (ef : ExternalFunction)
    (Pre : Mem → List Val → X → Prop)
    (Post : X → List Val → Mem → Trace → Val → Mem → Prop) : Prop :=
  ∀ m args x t v m', Pre m args x → externalCall S ef (globalenvC p) args m t v m' →
    Post x args m t v m'

theorem callSafeS_external_iff {ef : ExternalFunction} {targs : List CType} {tres : CType}
    {cc : CallingConvention} :
    CallSafeS S p (.External ef targs tres cc) Pre ↔ ExtDomain S p ef Pre := by
  constructor
  · intro h m args x hpre
    rcases h m args x hpre [] _ (.refl _) with ⟨_, _, hk⟩ | ⟨t, s, hs⟩
    · cases hk
    · obtain ⟨v, m', -, hext⟩ := strategy_step_external_inv hs
      exact ⟨t, v, m', hext⟩
  · intro h m args x hpre t s hrun
    cases hrun with
    | refl =>
        obtain ⟨t, v, m', hext⟩ := h m args x hpre
        exact Or.inr ⟨t, _, Or.inr (.step_external_function _ _ _ _ _ _ _ v t m' hext)⟩
    | step hs hrest =>
        obtain ⟨v, m', rfl, -⟩ := strategy_step_external_inv hs
        obtain ⟨rfl, -⟩ := star_kret_eq ⟨v, m', rfl⟩ hrest
        exact Or.inl ⟨v, m', rfl⟩

theorem callSpecS_external_iff {ef : ExternalFunction} {targs : List CType} {tres : CType}
    {cc : CallingConvention} :
    CallSpecS S p (.External ef targs tres cc) Pre Post ↔ ExtResults S p ef Pre Post := by
  constructor
  · intro h m args x t v m' hpre hext
    have := h m args x hpre (t ++ []) v m'
      (.step (Or.inr (.step_external_function _ _ _ _ _ _ _ v t m' hext)) (.refl _))
    simpa using this
  · intro h m args x hpre t v m' hrun
    cases hrun with
    | step hs hrest =>
        obtain ⟨v₁, m₁, rfl, hext⟩ := strategy_step_external_inv hs
        obtain ⟨he, rfl⟩ := star_kret_eq ⟨v₁, m₁, rfl⟩ hrest
        cases he
        simpa using h m args x _ v m' hpre hext

/-- **Judgement of an external function**: its domain and result conditions. -/
theorem callOK_external_iff {ef : ExternalFunction} {targs : List CType} {tres : CType}
    {cc : CallingConvention} :
    CallOK S p (.External ef targs tres cc) Pre Post ↔
      ExtDomain S p ef Pre ∧ ExtResults S p ef Pre Post := by
  rw [CallOK, callSafeS_external_iff, callSpecS_external_iff]

end Transport
end CsemDirect
end SafeCompCert
