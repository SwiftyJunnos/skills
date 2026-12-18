/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Transport.Judgements

/-!
# Using a call judgement in any calling context

The judgements of `Transport/Judgements.lean` speak about calls made from `Kstop`.  A caller
meets its callees at call states `Callstate fd args (Kcall f e C ty k) m`, and the trusted
statements quantify over reachable call states `Callstate fd args k m`.  This module transports
the judgements to every call continuation `k`, through the continuation substitution
`Bigstep.Plugged k` (the bottom `Kstop` replaced by `k`, `Bigstep.plugState`), whose single-step
reflection and extension lemmas are in `Bigstep/ContIndep.lean`.

* `starN_reflect_split` (generic in the step relation): a run of `n` steps from a state whose
  continuation ends in `k` either never passes a return to `k` — and is then the image of a run
  of `n` steps from the state with `Kstop` in place of `k`, ending in a state that is not a
  return to `Kstop` — or passes one, after `n₁` steps whose preimage is a run to a return to
  `Kstop`, followed by `n₂` steps from the return to `k`, `n = n₁ + n₂`.
* `call_split_N` / `call_split` (**the call rule**, Cstrategy): from `CallOKN S p n fd Pre Post`
  (resp. `CallOK`) and `Pre m args x`, every Cstrategy run of `j < n` steps from
  `Callstate fd args k m`, `k` a call continuation, ends in a state that has a step (the call is
  still running, and it is not stuck), or has passed the return `Returnstate v k m'` of the call
  with trace `t₁`, `Post x args m t₁ v m'` holding, and continued from there.  This is what a
  program logic needs at a call site: progress while the callee runs, then the postcondition at
  the return, and the step budget left (`j₂ ≤ j`).  `call_split_N_run` / `call_split_run` also
  return the callee's run from `Kstop` to its return (for frame lemmas stated on runs).
* `runUntil_reflect_prefix` (generic): a first-stop run from a state whose continuation ends in
  `k`, with stop states including the returns to `k`, is the image of a run from the `Kstop`
  state (used for `CSem_call_safe`, whose runs stop at the return or at a stuck state).
-/

namespace SafeCompCert
namespace CsemDirect
namespace Transport

open CompCert
open CompCert.Smallstep
open Bigstep (RetAtStop RetAt Plugged)

universe u

/-- The return of a call from `Kstop`, with `k` substituted for `Kstop`, is the return to `k`. -/
theorem plugged_kstop_ret {k : Cont} {v : Val} {m : Mem} {a : CState}
    (h : Plugged k (.Returnstate v .Kstop m) a) : a = .Returnstate v k m :=
  h.symm

/-- **Split of a run at the first return to `k`** (any step relation reflected by
`Plugged k` away from the returns to `Kstop`). -/
theorem starN_reflect_split {step : CState → Trace → CState → Prop} {k : Cont}
    (hrefl : ∀ s₁ s₁' s₂' t, Plugged k s₁ s₁' → (¬ ∃ v m, s₁ = .Returnstate v .Kstop m) →
      step s₁' t s₂' → ∃ s₂, step s₁ t s₂ ∧ Plugged k s₂ s₂')
    {j : Nat} {a b : CState} {t : Trace} (h : StarN step j a t b) {s₁ : CState}
    (hext : Plugged k s₁ a) :
    (∃ s₀, Plugged k s₀ b ∧ StarN step j s₁ t s₀ ∧ ¬ RetAtStop s₀) ∨
    (∃ (j₁ j₂ : Nat) (t₁ t₂ : Trace) (v : Val) (m' : Mem), j = j₁ + j₂ ∧ t = t₁ ++ t₂ ∧
      StarN step j₁ s₁ t₁ (.Returnstate v .Kstop m') ∧
      StarN step j₂ (.Returnstate v k m') t₂ b) := by
  induction h generalizing s₁ with
  | zero s =>
      by_cases hk : RetAtStop s₁
      · obtain ⟨v, m', rfl⟩ := hk
        have := plugged_kstop_ret hext
        subst this
        exact Or.inr ⟨0, 0, [], [], v, m', rfl, rfl, .zero _, .zero _⟩
      · exact Or.inl ⟨s₁, hext, .zero _, hk⟩
  | @succ n a a' b t₁ t₂ hs htail ih =>
      by_cases hk : RetAtStop s₁
      · obtain ⟨v, m', rfl⟩ := hk
        have := plugged_kstop_ret hext
        subst this
        exact Or.inr ⟨0, n + 1, [], t₁ ++ t₂, v, m', by omega, by simp, .zero _, .succ hs htail⟩
      · obtain ⟨s₂, hs₂, hext₂⟩ := hrefl _ _ _ _ hext hk hs
        rcases ih hext₂ with ⟨s₀, he, hrun, hk₀⟩ | ⟨j₁, j₂, u₁, u₂, v, m', hj, ht, h₁, h₂⟩
        · exact Or.inl ⟨s₀, he, .succ hs₂ hrun, hk₀⟩
        · exact Or.inr ⟨j₁ + 1, j₂, t₁ ++ u₁, u₂, v, m', by omega, by simp [ht], .succ hs₂ h₁, h₂⟩

/-- **Reflection of a first-stop run** whose stop states include the returns to `k` (any step
relation reflected by `Plugged k` away from the returns to `Kstop`). -/
theorem runUntil_reflect_prefix {step : CState → Trace → CState → Prop} {k : Cont}
    (hrefl : ∀ s₁ s₁' s₂' t, Plugged k s₁ s₁' → (¬ ∃ v m, s₁ = .Returnstate v .Kstop m) →
      step s₁' t s₂' → ∃ s₂, step s₁ t s₂ ∧ Plugged k s₂ s₂')
    {stop : CState → Prop} (hstop : ∀ s, RetAt k s → stop s)
    {a b : CState} {t : Trace} (h : CallRun.RunUntil step stop a t b) {s₁ : CState}
    (hext : Plugged k s₁ a) : ∃ s₀, Plugged k s₀ b ∧ Star step s₁ t s₀ := by
  induction h generalizing s₁ with
  | done => exact ⟨s₁, hext, .refl _⟩
  | step hns hs _ ih =>
      have hk : ¬ ∃ v m, s₁ = .Returnstate v .Kstop m := by
        rintro ⟨v, m', rfl⟩
        exact hns (hstop _ ⟨v, m', plugged_kstop_ret hext⟩)
      obtain ⟨s₂, hs₂, hext₂⟩ := hrefl _ _ _ _ hext hk hs
      obtain ⟨s₀, he, hrun⟩ := ih hext₂
      exact ⟨s₀, he, .step hs₂ hrun⟩

variable {S : ExtSpec} {p : CsyntaxProgram} {fd : CFundefC} {X : Type u}
  {Pre : Mem → List Val → X → Prop} {Post : X → List Val → Mem → Trace → Val → Mem → Prop}

/-- **The call rule, step-indexed, with the callee's run.**  `call_split_N`, also giving the
callee's run from `Kstop` up to its return (`j₁` steps, trace `t₁`), for frame arguments that
speak about runs rather than about `Post` (e.g. `LocalStore.call_frame`).  From review
`csd-transport-review2` (S1). -/
theorem call_split_N_run {n j : Nat} {k : Cont} (hk : isCallCont k = true)
    (hok : CallOKN S p n fd Pre Post) {m : Mem} {args : List Val} {x : X}
    (hpre : Pre m args x) {t : Trace} {s : CState}
    (h : StarN (Cstrategy.Step S (globalenvC p)) j (.Callstate fd args k m) t s) (hj : j < n) :
    (∃ t' s', Cstrategy.Step S (globalenvC p) s t' s') ∨
    (∃ (j₁ j₂ : Nat) (t₁ t₂ : Trace) (v : Val) (m' : Mem), j = j₁ + j₂ ∧ t = t₁ ++ t₂ ∧
      Post x args m t₁ v m' ∧
      StarN (Cstrategy.Step S (globalenvC p)) j₁ (.Callstate fd args .Kstop m) t₁
        (.Returnstate v .Kstop m') ∧
      StarN (Cstrategy.Step S (globalenvC p)) j₂ (.Returnstate v k m') t₂ s) := by
  rcases starN_reflect_split (step := Cstrategy.Step S (globalenvC p))
      (fun _ _ _ _ he hns hs => Bigstep.stepT_unplug hk he hns hs)
      h Bigstep.plugged_kstop_callstate with
    ⟨s₀, he, hrun, hk₀⟩ | ⟨j₁, j₂, t₁, t₂, v, m', hj', ht, h₁, h₂⟩
  · rcases hok.1 m args x hpre j t s₀ hj hrun with hr | ⟨t', s₀', hs₀⟩
    · exact absurd hr hk₀
    · obtain ⟨s', hs', -⟩ := Bigstep.stepT_plug hk he hs₀
      exact Or.inl ⟨t', s', hs'⟩
  · exact Or.inr ⟨j₁, j₂, t₁, t₂, v, m', hj', ht,
      hok.2 m args x hpre j₁ t₁ v m' (by omega) h₁, h₁, h₂⟩

/-- **The call rule, step-indexed.**  See the module docstring. -/
theorem call_split_N {n j : Nat} {k : Cont} (hk : isCallCont k = true)
    (hok : CallOKN S p n fd Pre Post) {m : Mem} {args : List Val} {x : X}
    (hpre : Pre m args x) {t : Trace} {s : CState}
    (h : StarN (Cstrategy.Step S (globalenvC p)) j (.Callstate fd args k m) t s) (hj : j < n) :
    (∃ t' s', Cstrategy.Step S (globalenvC p) s t' s') ∨
    (∃ (j₁ j₂ : Nat) (t₁ t₂ : Trace) (v : Val) (m' : Mem), j = j₁ + j₂ ∧ t = t₁ ++ t₂ ∧
      Post x args m t₁ v m' ∧
      StarN (Cstrategy.Step S (globalenvC p)) j₂ (.Returnstate v k m') t₂ s) :=
  (call_split_N_run hk hok hpre h hj).imp id
    fun ⟨j₁, j₂, t₁, t₂, v, m', hj', ht, hpost, _, h₂⟩ => ⟨j₁, j₂, t₁, t₂, v, m', hj', ht, hpost, h₂⟩

/-- **The call rule.**  `call_split_N` for `CallOK` and runs of any length. -/
theorem call_split {k : Cont} (hk : isCallCont k = true) (hok : CallOK S p fd Pre Post)
    {m : Mem} {args : List Val} {x : X} (hpre : Pre m args x) {j : Nat} {t : Trace}
    {s : CState} (h : StarN (Cstrategy.Step S (globalenvC p)) j (.Callstate fd args k m) t s) :
    (∃ t' s', Cstrategy.Step S (globalenvC p) s t' s') ∨
    (∃ (j₁ j₂ : Nat) (t₁ t₂ : Trace) (v : Val) (m' : Mem), j = j₁ + j₂ ∧ t = t₁ ++ t₂ ∧
      Post x args m t₁ v m' ∧
      StarN (Cstrategy.Step S (globalenvC p)) j₂ (.Returnstate v k m') t₂ s) :=
  call_split_N hk (hok.toN (j + 1)) hpre h (Nat.lt_succ_self j)

/-- **The call rule, with the callee's run.**  `call_split_N_run` for `CallOK` and runs of any
length. -/
theorem call_split_run {k : Cont} (hk : isCallCont k = true) (hok : CallOK S p fd Pre Post)
    {m : Mem} {args : List Val} {x : X} (hpre : Pre m args x) {j : Nat} {t : Trace}
    {s : CState} (h : StarN (Cstrategy.Step S (globalenvC p)) j (.Callstate fd args k m) t s) :
    (∃ t' s', Cstrategy.Step S (globalenvC p) s t' s') ∨
    (∃ (j₁ j₂ : Nat) (t₁ t₂ : Trace) (v : Val) (m' : Mem), j = j₁ + j₂ ∧ t = t₁ ++ t₂ ∧
      Post x args m t₁ v m' ∧
      StarN (Cstrategy.Step S (globalenvC p)) j₁ (.Callstate fd args .Kstop m) t₁
        (.Returnstate v .Kstop m') ∧
      StarN (Cstrategy.Step S (globalenvC p)) j₂ (.Returnstate v k m') t₂ s) :=
  call_split_N_run hk (hok.toN (j + 1)) hpre h (Nat.lt_succ_self j)

end Transport
end CsemDirect
end SafeCompCert
