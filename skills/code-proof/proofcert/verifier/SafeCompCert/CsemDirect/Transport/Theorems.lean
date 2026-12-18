/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Transport.TCBCopy
import SafeCompCert.CsemDirect.Transport.StageA
import SafeCompCert.CsemDirect.Transport.Call
import SafeCompCert.CsemDirect.Bigstep.Returns

/-!
# The generic transport: Cstrategy call judgements ⇒ the trusted Csem statements

From the per-function judgements of `Transport/Judgements.lean` (Cstrategy runs of a call from
`Kstop`), for a program accepted by the checker (`VerifierWF.Wf firstUnused p`), this module
proves the trusted C-level statements (local copies `TCB.*` of `CsemTCB`, see
`Transport/TCBCopy.lean`), which quantify over every Csem run — every evaluation order — of
every call state reachable from an initial state of `p`:

* `spec_holds_of_callSpecS_inv`, `spec_holds_of_callSpecS`: `TCB.CSem_spec_holds S p fd Pre Post`
  from `CallSpecS` (stage A for terminating calls:
  `CsemCallTransferR2.call_runUntil_reflect_wf`, a Csem first-return run at `Kstop` is a
  Cstrategy run);
* `call_safe_of_callSafeS_inv`, `call_safe_of_callSafeS`: `TCB.CSem_call_safe S p fd Pre` from
  `CallSafeS` (stage A at call level, `Transport/StageA.lean`, after moving the run from the
  caller's continuation to `Kstop`, `Transport/Call.lean`);
* the by-name forms `fun_spec_holds_of_callSpecS[_inv]`, `fun_safe_of_callSafeS[_inv]`
  (`TCB.CSem_fun_spec_holds`, `TCB.CSem_fun_safe`);
* `safe_of_main`: `TCB.CSem_safe S p` from the judgements of `main` (with a postcondition
  saying that `main` returns an `int`) and its precondition at the initial memory (program-level
  stage A, `CsemStrategyReflectR2.cstrategySafe_implies_csemSafe_R2`).

**Reachability** is handled once here, with no per-program work: the call states of the trusted
statements carry call continuations (`Bigstep.reachable_callstate_isCallCont`), which
`Bigstep.plugState` replaces by `Kstop`, and the R2 runtime invariant needed by stage A holds at
every `Callstate fd args Kstop m` of a function of the program, for all arguments and memories
(`stateInvariant2_callstate_kstop`).  The `_inv` forms add an **entry invariant** `R`, a property
of the entry memory and arguments that holds at every reachable call of `fd`
(`ReachCallInv S p fd R`, e.g. `const` globals keep their initial contents); the judgement may
then assume `Pre ∧ R`.  The plain forms are the `_inv` forms with `R = True`.

**External functions.**  No hypothesis on the external-call specification `S`: the theorems
hold for every `S`, in particular `LibcSpec.libc` and `LibcSpecMay.libcMay`.  The properties of
`S` that a program needs appear only in the judgements of its calls of external functions
(`Transport/External.lean`).
-/

namespace SafeCompCert
namespace CsemDirect
namespace Transport

open CompCert
open CompCert.Smallstep
open Bigstep (RetAtStop RetAt Plugged)

universe u

/-- **Entry invariant**: `R` holds at every call state of `fd` reachable from an initial state
of `p`.

It helps only at the top level (the transport theorems below).  Inside a table, a callee whose
judgement assumes `Pre ∧ R` needs `R` established by its caller at the call site (the `hpre` of
`call_split_N`), from the caller's own state.  Library state that a client can break belongs in
`Pre`; `ReachCallInv` is for facts no client can break (`const` globals keep their initial
contents, the local-store facts, …). -/
def ReachCallInv (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC)
    (R : Mem → List Val → Prop) : Prop :=
  ∀ (s₀ : CState) (t₀ : Trace) (k : Cont) (m : Mem) (args : List Val),
    CompCert.InitialState p s₀ →
    Star (CompCert.Step S (globalenvC p)) s₀ t₀ (.Callstate fd args k m) →
    R m args

theorem reachCallInv_true {S : ExtSpec} {p : CsyntaxProgram} {fd : CFundefC} :
    ReachCallInv S p fd (fun _ _ => True) :=
  fun _ _ _ _ _ _ _ => trivial

/-- `ReachCallInv` from a Csem state invariant holding at the initial states and preserved by
every Csem step (review `csd-transport-review2`, R4). -/
theorem reachCallInv_of_invariant {S : ExtSpec} {p : CsyntaxProgram} {fd : CFundefC}
    {R : Mem → List Val → Prop} (I : CState → Prop)
    (hinit : ∀ s, CompCert.InitialState p s → I s)
    (hstep : ∀ s t s', I s → CompCert.Step S (globalenvC p) s t s' → I s')
    (hcall : ∀ args k m, I (.Callstate fd args k m) → R m args) : ReachCallInv S p fd R := by
  intro s₀ t₀ k m args h₀ hreach
  refine hcall args k m ?_
  have : ∀ s s' t, Star (CompCert.Step S (globalenvC p)) s t s' → I s → I s' := by
    intro s s' t h
    induction h with
    | refl => exact id
    | step h₁ _ ih => exact fun hs => ih (hstep _ _ _ hs h₁)
  exact this _ _ _ hreach (hinit _ h₀)

/-- Entry invariants combine. -/
theorem reachCallInv_and {S : ExtSpec} {p : CsyntaxProgram} {fd : CFundefC}
    {R₁ R₂ : Mem → List Val → Prop} (h₁ : ReachCallInv S p fd R₁) (h₂ : ReachCallInv S p fd R₂) :
    ReachCallInv S p fd (fun m a => R₁ m a ∧ R₂ m a) :=
  fun s₀ t₀ k m args h₀ hr => ⟨h₁ s₀ t₀ k m args h₀ hr, h₂ s₀ t₀ k m args h₀ hr⟩

variable {S : ExtSpec} {p : CsyntaxProgram} {firstUnused : Ident} {fd : CFundefC} {X : Type u}
  {Pre : Mem → List Val → X → Prop} {Post : X → List Val → Mem → Trace → Val → Mem → Prop}

/-! ## Partial correctness -/

/-- **Partial correctness, transport** (with an entry invariant). -/
theorem spec_holds_of_callSpecS_inv (hwf : VerifierWF.Wf firstUnused p) {b : Block}
    (hfind : Genv.findFunctPtr (globalenvC p).genvGenv b = some fd)
    {R : Mem → List Val → Prop} (hR : ReachCallInv S p fd R)
    (h : CallSpecS S p fd (fun m args x => Pre m args x ∧ R m args) Post) :
    TCB.CSem_spec_holds S p fd Pre Post := by
  intro s₀ t₀ k m args x h₀ hreach hpre t v m' hrun
  have hT := CsemCallTransferR2.call_runUntil_reflect_wf hwf hfind hrun
  exact h m args x ⟨hpre, hR _ _ _ _ _ h₀ hreach⟩ t v m' hT.star

/-- **Partial correctness, transport.** -/
theorem spec_holds_of_callSpecS (hwf : VerifierWF.Wf firstUnused p) {b : Block}
    (hfind : Genv.findFunctPtr (globalenvC p).genvGenv b = some fd)
    (h : CallSpecS S p fd Pre Post) : TCB.CSem_spec_holds S p fd Pre Post :=
  spec_holds_of_callSpecS_inv hwf hfind reachCallInv_true (h.pre fun _ _ _ hp => hp.1)

/-- **Partial correctness of the function named `f`, transport** (with an entry invariant). -/
theorem fun_spec_holds_of_callSpecS_inv (hwf : VerifierWF.Wf firstUnused p) {f : String}
    {R : Mem → List Val → Prop}
    (h : ∀ b fd, Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b →
      Genv.findFunctPtr (globalenvC p).genvGenv b = some fd →
      ReachCallInv S p fd R ∧ CallSpecS S p fd (fun m args x => Pre m args x ∧ R m args) Post) :
    TCB.CSem_fun_spec_holds S p f Pre Post := by
  intro b fd hb hfd
  obtain ⟨hR, hs⟩ := h b fd hb hfd
  exact spec_holds_of_callSpecS_inv hwf hfd hR hs

/-- **Partial correctness of the function named `f`, transport.** -/
theorem fun_spec_holds_of_callSpecS (hwf : VerifierWF.Wf firstUnused p) {f : String}
    (h : ∀ b fd, Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b →
      Genv.findFunctPtr (globalenvC p).genvGenv b = some fd → CallSpecS S p fd Pre Post) :
    TCB.CSem_fun_spec_holds S p f Pre Post := by
  intro b fd hb hfd
  exact spec_holds_of_callSpecS hwf hfd (h b fd hb hfd)

/-! ## Safety of the calls -/

/-- **Safety of the calls, transport** (with an entry invariant). -/
theorem call_safe_of_callSafeS_inv (hwf : VerifierWF.Wf firstUnused p) {b : Block}
    (hfind : Genv.findFunctPtr (globalenvC p).genvGenv b = some fd)
    {R : Mem → List Val → Prop} (hR : ReachCallInv S p fd R)
    (h : CallSafeS S p fd (fun m args x => Pre m args x ∧ R m args)) :
    TCB.CSem_call_safe S p fd Pre := by
  intro s₀ t₀ k m args x h₀ hreach hpre t s hrun
  have hk := Bigstep.reachable_callstate_isCallCont h₀ hreach
  obtain ⟨s', he, hstar⟩ := runUntil_reflect_prefix (step := CompCert.Step S (globalenvC p))
    (fun _ _ _ _ he hns hs => Bigstep.step_unplug hk he hns hs)
    (fun _ hs => Or.inl hs) hrun Bigstep.plugged_kstop_callstate
  rcases hrun.stop_end with hret | hnostep
  · exact hret
  · have hT := h m args x ⟨hpre, hR _ _ _ _ _ h₀ hreach⟩
    rcases csem_progress_of_strategy_call hwf hfind hT t s' hstar with
      ⟨v, m', rfl⟩ | ⟨t', s'', hs''⟩
    · exact ⟨v, m', plugged_kstop_ret he⟩
    · obtain ⟨s₃, hs₃, -⟩ := Bigstep.step_plug hk he hs''
      exact (hnostep _ _ hs₃).elim

/-- **Safety of the calls, transport.** -/
theorem call_safe_of_callSafeS (hwf : VerifierWF.Wf firstUnused p) {b : Block}
    (hfind : Genv.findFunctPtr (globalenvC p).genvGenv b = some fd)
    (h : CallSafeS S p fd Pre) : TCB.CSem_call_safe S p fd Pre :=
  call_safe_of_callSafeS_inv hwf hfind reachCallInv_true
    (h.pre fun _ _ x hp => ⟨x, hp.1⟩)

/-- **Safety of the calls of the function named `f`, transport** (with an entry invariant). -/
theorem fun_safe_of_callSafeS_inv (hwf : VerifierWF.Wf firstUnused p) {f : String}
    {R : Mem → List Val → Prop}
    (h : ∀ b fd, Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b →
      Genv.findFunctPtr (globalenvC p).genvGenv b = some fd →
      ReachCallInv S p fd R ∧ CallSafeS S p fd (fun m args x => Pre m args x ∧ R m args)) :
    TCB.CSem_fun_safe S p f Pre := by
  intro b fd hb hfd
  obtain ⟨hR, hs⟩ := h b fd hb hfd
  exact call_safe_of_callSafeS_inv hwf hfd hR hs

/-- **Safety of the calls of the function named `f`, transport.** -/
theorem fun_safe_of_callSafeS (hwf : VerifierWF.Wf firstUnused p) {f : String}
    (h : ∀ b fd, Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b →
      Genv.findFunctPtr (globalenvC p).genvGenv b = some fd → CallSafeS S p fd Pre) :
    TCB.CSem_fun_safe S p f Pre := by
  intro b fd hb hfd
  exact call_safe_of_callSafeS hwf hfd (h b fd hb hfd)

/-! ## Whole-program safety -/

/-- **Whole-program safety from `main`.**  If the function `fd` bound to `p.progMain` satisfies
the safety and partial-correctness judgements for a precondition `Pre` that holds at the
initial memory, with a postcondition saying that the result is an `int`, then no Csem run of
`p` (any evaluation order) reaches a stuck state. -/
theorem safe_of_main (hwf : VerifierWF.Wf firstUnused p)
    (hmain : ∀ b fd m0, Genv.initMem p.toProgram = some m0 →
      Genv.findSymbol (globalenvC p).genvGenv p.progMain = some b →
      Genv.findFunctPtr (globalenvC p).genvGenv b = some fd →
      (∃ x, Pre m0 [] x) ∧ CallSafeS S p fd Pre ∧ CallSpecS S p fd Pre Post)
    (hint : ∀ x args m t v m', Post x args m t v m' → ∃ r : I32, v = .Vint r) :
    TCB.CSem_safe S p := by
  have hT : WfCsemStrategy.CstrategySafe S p := by
    rw [WfCsemStrategy.CstrategySafe, Safety.programSafe_iff_reachable_progress]
    rintro s ⟨s₀, t, h₀, hstar⟩
    cases h₀ with
    | initial_state_intro b fd m0 hm hb hf _ =>
        obtain ⟨⟨x, hx⟩, hsafe, hspec⟩ := hmain b fd m0 hm hb hf
        rcases hsafe m0 [] x hx t s hstar with ⟨v, m', rfl⟩ | hs
        · obtain ⟨r, rfl⟩ := hint _ _ _ _ _ _ (hspec m0 [] x hx t v m' hstar)
          exact Or.inl ⟨r, .final_state_intro r m'⟩
        · exact Or.inr hs
  have hC := CsemStrategyReflectR2.cstrategySafe_implies_csemSafe_R2 hwf hT
  intro s₀ t s h₀ hstar
  rcases (Safety.programSafe_iff_reachable_progress _).mp hC s ⟨s₀, t, h₀, hstar⟩ with hf | hs
  · exact Or.inr hf
  · exact Or.inl hs

end Transport
end CsemDirect
end SafeCompCert
