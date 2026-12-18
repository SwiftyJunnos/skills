/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Bigstep.Program
import SafeCompCert.CsemDirect.Bigstep.ContIndep
import SafeCompCert.NameIdent

/-!
# Big-step to small-step: call-level may-termination (`_returns` statements)

A big-step call `EvalFuncall S (globalenvC p) m fd args t m' v` gives the trusted call-level
run notion `CSem_call_returns S p fd args k m t v m'` (a first-return Csem run of the call, for
every call continuation `k`), and a per-call big-step existence gives the trusted
may-termination statement `CSem_fun_returns S p f Pre` (`SafeCompCert/CsemTCBReturns.lean`).

Route: `eval_funcall_to_steps` at `Kstop` (a strategy run), `star_csem_of_star_strategy`
(a Csem run), `CallRun.RunUntil.of_star_terminal` (it is first-return: a `Returnstate _ Kstop _`
has no step), then `Bigstep.runUntil_plug_call` (from `Kstop` to any call
continuation).  Adapted from the scratch proof of review `csd-bigstep-review2`.

**Local copies of trusted definitions.**  The conclusions are stated with `CallReturns` and
`FunReturns`, word-for-word copies of `CsemTCB.CSem_call_returns`
and `CsemTCBReturns.CSem_fun_returns` (same binders, same body); their definitional equality
with the trusted ones was checked by `rfl` in a scratch file (journal
`JOURNAL-bigstep.md`, fix round).
-/

namespace SafeCompCert
namespace CsemDirect
namespace Bigstep

open CompCert
open CompCert.Smallstep
open SafeCompCert.CallRun

universe u

/-- Word-for-word copy of the trusted `CsemTCB.CSem_call_returns` (see the module docstring):
a Csem run of the call `Callstate fd args k m` up to the first state that returns to `k`,
with trace `t`, ending in `Returnstate v k m'`. -/
abbrev CallReturns (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC) (args : List Val)
    (k : Cont) (m : Mem) (t : Trace) (v : Val) (m' : Mem) : Prop :=
  RunUntil (CompCert.Step S (globalenvC p)) (fun s => ∃ v m', s = .Returnstate v k m')
    (.Callstate fd args k m) t (.Returnstate v k m')

/-- Word-for-word copy of the trusted `CsemTCB.CSem_fun_returns` (see the module docstring):
every reachable call of the function named `f` satisfying `Pre` has a returning run. -/
def FunReturns (S : ExtSpec) (p : CsyntaxProgram) (f : String) {X : Type u}
    (Pre : Mem → List Val → X → Prop) : Prop :=
  ∀ (b : Block) (fd : CFundefC),
    Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd →
    ∀ (s₀ : CState) (t₀ : Trace) (k : Cont) (m : Mem) (args : List Val) (x : X),
      CompCert.InitialState p s₀ →
      Star (CompCert.Step S (globalenvC p)) s₀ t₀ (.Callstate fd args k m) →
      Pre m args x →
      ∃ (t : Trace) (v : Val) (m' : Mem), CallReturns S p fd args k m t v m'

/-- A return state to `Kstop` has no Csem step. -/
theorem no_csem_step_returnstate_kstop {S : ExtSpec} {ge : CGenv} {v : Val} {m : Mem}
    {t : Trace} {s : CState} : ¬ CompCert.Step S ge (.Returnstate v .Kstop m) t s := by
  rintro (h | h) <;> cases h

/-- A big-step call is a first-return Csem run of the call at `Kstop`, with the same trace,
    result and final memory. -/
theorem runUntil_kstop_of_evalFuncall {S : ExtSpec} {ge : CGenv} {m m' : Mem}
    {fd : CFundefC} {args : List Val} {t : Trace} {v : Val}
    (h : EvalFuncall S ge m fd args t m' v) :
    RunUntil (CompCert.Step S ge) (fun s => ∃ v m', s = .Returnstate v .Kstop m')
      (.Callstate fd args .Kstop m) t (.Returnstate v .Kstop m') := by
  have hs := star_csem_of_star_strategy (eval_funcall_to_steps h .Kstop rfl) (by simp)
  refine RunUntil.of_star_terminal ?_ hs ⟨v, m', rfl⟩
  rintro _ ⟨_, _, rfl⟩ _ _
  exact no_csem_step_returnstate_kstop

/-- **Call level**: a big-step call gives the (copy of the) trusted `CSem_call_returns`, in
    every call continuation `k`, with the same trace, result and final memory. -/
theorem csem_call_returns_of_evalFuncall {S : ExtSpec} {p : CsyntaxProgram} {m m' : Mem}
    {fd : CFundefC} {args : List Val} {t : Trace} {v : Val} {k : Cont}
    (hk : isCallCont k = true) (h : EvalFuncall S (globalenvC p) m fd args t m' v) :
    CallReturns S p fd args k m t v m' :=
  Bigstep.runUntil_plug_call hk (runUntil_kstop_of_evalFuncall h)

/-- Call states reachable from an initial state carry call continuations. -/
theorem reachable_callstate_isCallCont {S : ExtSpec} {p : CsyntaxProgram} {s₀ : CState}
    (h₀ : InitialState p s₀) {t : Trace} {fd : CFundefC} {args : List Val} {k : Cont}
    {m : Mem} (h : Star (CompCert.Step S (globalenvC p)) s₀ t (.Callstate fd args k m)) :
    isCallCont k = true := by
  suffices ∀ s s' t, Star (CompCert.Step S (globalenvC p)) s t s' →
      (∀ fd args k m, s = .Callstate fd args k m → isCallCont k = true) →
      ∀ fd args k m, s' = .Callstate fd args k m → isCallCont k = true from
    this _ _ _ h (by cases h₀; intro _ _ _ _ he; cases he; rfl) _ _ _ _ rfl
  intro s s' t hs
  induction hs with
  | refl => exact id
  | step hstep _ ih =>
      exact fun _ => ih (fun _ _ _ _ he => by
        subst he; rcases hstep with h | h <;> cases h <;> rfl)

/-- **Function level**: if every reachable call of the function named `f` whose arguments and
    memory satisfy `Pre` has a big-step evaluation, then (the copy of) the trusted
    may-termination statement `CSem_fun_returns S p f Pre` holds. -/
theorem fun_returns_of_bigstep {S : ExtSpec} {p : CsyntaxProgram} {f : String}
    {X : Type u} {Pre : Mem → List Val → X → Prop}
    (H : ∀ b fd, Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b →
      Genv.findFunctPtr (globalenvC p).genvGenv b = some fd →
      ∀ m args x, Pre m args x → ∃ t m' v, EvalFuncall S (globalenvC p) m fd args t m' v) :
    FunReturns S p f Pre := by
  intro b fd hb hfd s₀ t₀ k m args x h₀ hreach hpre
  obtain ⟨t, m', v, hev⟩ := H b fd hb hfd m args x hpre
  exact ⟨t, v, m', csem_call_returns_of_evalFuncall (reachable_callstate_isCallCont h₀ hreach) hev⟩

end Bigstep
end CsemDirect
end SafeCompCert
