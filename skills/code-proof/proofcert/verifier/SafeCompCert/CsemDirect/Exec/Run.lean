/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Exec.Step
import SafeCompCert.CsemDirect.Exec.InitMem
import SafeCompCert.CsemDirect.Bigstep.ContIndep
import SafeCompCert.NameIdent

/-!
# Executable Cstrategy, part 3: fuel-bounded runs and reached calls

Track `csd-exec` (plan `docs/PLAN_CSEM_DIRECT.md`, §2.4, M6).

* `initialState p`: the initial state of `p`, computed (`initialState_sound`:
  `InitialState p s₀`).
* `runUntil ge ext stop n s acc`: at most `n` executable steps from `s`, until a state
  satisfying the boolean test `stop`; tail-recursive on the fuel `n` (structural recursion), the
  trace accumulated in `acc`.  `runUntil_sound`: the result is reached by `Star R` for every
  relation `R` that contains the executable step as `Star R` — instantiated with Cstrategy
  (`runUntil_strategy`) and with Csem (`runUntil_csem`).
* `runToCall ge ext id chk n s acc`: run until the step that calls the function at the block of
  the global `id`, with arguments and memory accepted by the boolean test `chk`
  (`runToCall_sound`).
* `checkPreReachedId ext p id chk fuel₁ fuel₂`: a boolean check, meant to be evaluated by the
  kernel (`decide`): from the initial state of `p`, a run reaches a call of the function `id`
  whose arguments and memory pass `chk`, and the run of that call (restarted from `Kstop`)
  returns.  `preReachedId_of_check`: the check establishes `FunPreReachedId S p id Pre` when
  `chk` implies `∃ x, Pre m args x` and `ext` is sound against `S`.

`FunPreReached S p f Pre` is, word for word, the body of the trusted
`CsemTCB.CSem_fun_pre_reached S p f Pre` (`CsemTCBNonVacuity.lean`), restated here; the two are the
same proposition (`Iff.rfl`, checked by
unfolding).  `FunPreReachedId` is the same statement with the function designated by an
identifier instead of a C name (`FunPreReached S p f Pre = FunPreReachedId S p (ofString f) Pre`
by definition): programs extracted without name-based identifiers (`Testing/E2EVecSrc`) can
only be addressed this way.

The return part of the statement is a first-return run (`CallRun.RunUntil`) at the caller's
continuation: the call is rerun from `Kstop`, where return states have no successor (so `Star`
is a first-return run, `RunUntil.of_star_terminal`), and moved to the actual continuation with
`Bigstep.runUntil_plug_call`.
-/

namespace SafeCompCert.CsemDirect.Exec

open CompCert CompCert.Smallstep SafeCompCert.CallRun

universe u

/-! ## The statements -/

/-- `CSem_fun_pre_reached` with the function designated by its identifier `id`. -/
def FunPreReachedId (S : ExtSpec) (p : CsyntaxProgram) (id : Ident) {X : Type u}
    (Pre : Mem → List Val → X → Prop) : Prop :=
  ∃ (b : Block) (fd : CFundefC) (s₀ : CState) (t₀ : Trace) (k : Cont) (m : Mem)
    (args : List Val) (x : X) (t : Trace) (v : Val) (m' : Mem),
    Genv.findSymbol (globalenvC p).genvGenv id = some b ∧
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd ∧
    CompCert.InitialState p s₀ ∧
    Star (CompCert.Step S (globalenvC p)) s₀ t₀ (.Callstate fd args k m) ∧
    Pre m args x ∧
    RunUntil (CompCert.Step S (globalenvC p)) (fun s => ∃ v m', s = .Returnstate v k m')
      (.Callstate fd args k m) t (.Returnstate v k m')

/-- Word for word the body of the trusted `CsemTCB.CSem_fun_pre_reached` (with
`CSem_call_returns` unfolded): a reachable call of the function named `f` satisfying `Pre`,
which returns. -/
def FunPreReached (S : ExtSpec) (p : CsyntaxProgram) (f : String) {X : Type u}
    (Pre : Mem → List Val → X → Prop) : Prop :=
  ∃ (b : Block) (fd : CFundefC) (s₀ : CState) (t₀ : Trace) (k : Cont) (m : Mem)
    (args : List Val) (x : X) (t : Trace) (v : Val) (m' : Mem),
    Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b ∧
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd ∧
    CompCert.InitialState p s₀ ∧
    Star (CompCert.Step S (globalenvC p)) s₀ t₀ (.Callstate fd args k m) ∧
    Pre m args x ∧
    RunUntil (CompCert.Step S (globalenvC p)) (fun s => ∃ v m', s = .Returnstate v k m')
      (.Callstate fd args k m) t (.Returnstate v k m')

theorem funPreReached_iff {S : ExtSpec} {p : CsyntaxProgram} {f : String} {X : Type u}
    {Pre : Mem → List Val → X → Prop} :
    FunPreReached S p f Pre ↔ FunPreReachedId S p (NameIdent.ofString f) Pre := Iff.rfl

/-! ## The initial state -/

/-- The initial state of `p`, computed (the initial memory by `initMemFast`, equal to
`Genv.initMem`). -/
def initialState (p : CsyntaxProgram) : Option CState :=
  match initMemFast p.toProgram with
  | some m0 =>
      match Genv.findSymbol (globalenvC p).genvGenv p.progMain with
      | some b =>
          match Genv.findFunctPtr (globalenvC p).genvGenv b with
          | some f =>
              if typeOfFundef f == .Tfunction [] typeInt32s ccDefault then
                some (.Callstate f [] .Kstop m0)
              else none
          | none => none
      | none => none
  | none => none

theorem initialState_sound {p : CsyntaxProgram} {s₀ : CState} (h : initialState p = some s₀) :
    CompCert.InitialState p s₀ := by
  unfold initialState at h
  split at h
  · rename_i m0 hm
    rw [initMemFast_eq] at hm
    split at h
    · rename_i b hb
      split at h
      · rename_i f hf
        split at h
        · rename_i hty
          cases h
          exact .initial_state_intro b f m0 hm hb hf (eq_of_beq hty)
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Runs -/

section
variable (ge : CGenv) (ext : ExtExec)

/-- At most `n` executable steps from `s`, until a state satisfying `stop` (tested before each
step); `acc` is the trace so far. -/
def runUntil (stop : CState → Bool) : Nat → CState → Trace → Option (Trace × CState)
  | 0, _, _ => none
  | n + 1, s, acc =>
      if stop s then some (acc, s)
      else
        match step ge ext s with
        | some (t, s') => runUntil stop n s' (acc ++ t)
        | none => none

/-- The step from `s` is the call of the function at block `b`, entered with arguments and
memory accepted by `chk`. -/
def callHit (b : Block) (chk : Mem → List Val → Bool) (s s' : CState) : Bool :=
  match nextCall ge s, s' with
  | some (b', _), .Callstate _ args _ m => b' == b && chk m args
  | _, _ => false

/-- At most `n` executable steps from `s`, up to (and including) the first step that calls the
function at block `b` with arguments and memory accepted by `chk`. -/
def runToCall (b : Block) (chk : Mem → List Val → Bool) :
    Nat → CState → Trace → Option (Trace × CState)
  | 0, _, _ => none
  | n + 1, s, acc =>
      match step ge ext s with
      | some (t, s') =>
          if callHit ge b chk s s' then some (acc ++ t, s')
          else runToCall b chk n s' (acc ++ t)
      | none => none

end

section
variable {ge : CGenv} {ext : ExtExec}

theorem runUntil_sound {R : CState → Trace → CState → Prop}
    (hR : ∀ s t s', step ge ext s = some (t, s') → Star R s t s') (stop : CState → Bool) :
    ∀ (n : Nat) (s : CState) (acc t : Trace) (s' : CState),
      runUntil ge ext stop n s acc = some (t, s') →
      ∃ t₁, t = acc ++ t₁ ∧ Star R s t₁ s' ∧ stop s' = true
  | 0, _, _, _, _, h => by simp [runUntil] at h
  | n + 1, s, acc, t, s', h => by
      simp only [runUntil] at h
      split at h
      · rename_i hs
        cases h
        exact ⟨[], by simp, .refl _, hs⟩
      · split at h
        · rename_i t₁ s₁ h₁
          obtain ⟨t₂, rfl, h₂, hst⟩ := runUntil_sound hR stop n s₁ (acc ++ t₁) t s' h
          exact ⟨t₁ ++ t₂, by simp, (hR _ _ _ h₁).trans h₂, hst⟩
        · cases h

theorem callHit_sound {b : Block} {chk : Mem → List Val → Bool} {s s' : CState} {t : Trace}
    (hh : callHit ge b chk s s' = true) (hs : step ge ext s = some (t, s')) :
    t = E0 ∧ ∃ fd args k m, s' = .Callstate fd args k m ∧
      Genv.findFunctPtr ge.genvGenv b = some fd ∧ isCallCont k = true ∧ chk m args = true := by
  unfold callHit at hh
  split at hh
  · rename_i b' ofs fd args k m hn
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨rfl, hc⟩ := hh
    obtain ⟨ht, fd', args', k', m', heq, hfd, hk⟩ := nextCall_step hn hs
    cases heq
    exact ⟨ht, _, _, _, _, rfl, hfd, hk, hc⟩
  · cases hh

theorem runToCall_sound {R : CState → Trace → CState → Prop}
    (hR : ∀ s t s', step ge ext s = some (t, s') → Star R s t s') (b : Block)
    (chk : Mem → List Val → Bool) :
    ∀ (n : Nat) (s : CState) (acc t : Trace) (s' : CState),
      runToCall ge ext b chk n s acc = some (t, s') →
      ∃ t₁, t = acc ++ t₁ ∧ Star R s t₁ s' ∧
        ∃ fd args k m, s' = .Callstate fd args k m ∧
          Genv.findFunctPtr ge.genvGenv b = some fd ∧ isCallCont k = true ∧ chk m args = true
  | 0, _, _, _, _, h => by simp [runToCall] at h
  | n + 1, s, acc, t, s', h => by
      simp only [runToCall] at h
      split at h
      · rename_i t₁ s₁ h₁
        split at h
        · rename_i hh
          cases h
          exact ⟨t₁, rfl, hR _ _ _ h₁, (callHit_sound hh h₁).2⟩
        · obtain ⟨t₂, rfl, h₂, hc⟩ := runToCall_sound hR b chk n s₁ (acc ++ t₁) t s' h
          exact ⟨t₁ ++ t₂, by simp, (hR _ _ _ h₁).trans h₂, hc⟩
      · cases h

/-- Runs are Cstrategy runs. -/
theorem runUntil_strategy {S : ExtSpec} (hext : ExtSound S ext) (stop : CState → Bool)
    {n : Nat} {s : CState} {t : Trace} {s' : CState}
    (h : runUntil ge ext stop n s [] = some (t, s')) :
    Star (Cstrategy.Step S ge) s t s' ∧ stop s' = true := by
  obtain ⟨t₁, rfl, h₁, hs⟩ :=
    runUntil_sound (fun _ _ _ h => Star.one (step_sound hext h)) stop n s [] t s' h
  exact ⟨by simpa using h₁, hs⟩

/-- Runs are Csem runs. -/
theorem runUntil_csem {S : ExtSpec} (hext : ExtSound S ext) (stop : CState → Bool)
    {n : Nat} {s : CState} {t : Trace} {s' : CState}
    (h : runUntil ge ext stop n s [] = some (t, s')) :
    Star (CompCert.Step S ge) s t s' ∧ stop s' = true := by
  obtain ⟨t₁, rfl, h₁, hs⟩ :=
    runUntil_sound (fun _ _ _ h => (step_plus_csem hext h).toStar) stop n s [] t s' h
  exact ⟨by simpa using h₁, hs⟩

end

/-! ## Reached calls that return -/

/-- A return state to `Kstop`. -/
def isKRet : CState → Bool
  | .Returnstate _ .Kstop _ => true
  | _ => false

theorem isKRet_eq {s : CState} (h : isKRet s = true) : ∃ v m', s = .Returnstate v .Kstop m' := by
  unfold isKRet at h
  split at h
  · exact ⟨_, _, rfl⟩
  · cases h

/-- **The check of a reached, returning call** (to be evaluated by the kernel).  From the
initial state of `p`, at most `fuel₁` steps reach a call of the function at the block of the
global `id` whose arguments and memory pass `chk`; the run of that call, restarted from
`Kstop`, returns within `fuel₂` steps. -/
def checkPreReachedId (ext : ExtExec) (p : CsyntaxProgram) (id : Ident)
    (chk : Mem → List Val → Bool) (fuel₁ fuel₂ : Nat) : Bool :=
  match Genv.findSymbol (globalenvC p).genvGenv id, initialState p with
  | some b, some s₀ =>
      match runToCall (globalenvC p) ext b chk fuel₁ s₀ [] with
      | some (_, .Callstate fd args _ m) =>
          match runUntil (globalenvC p) ext isKRet fuel₂ (.Callstate fd args .Kstop m) [] with
          | some _ => true
          | none => false
      | _ => false
  | _, _ => false

/-- **A successful check establishes the non-vacuity statement.** -/
theorem preReachedId_of_check {S : ExtSpec} {ext : ExtExec} (hext : ExtSound S ext)
    {p : CsyntaxProgram} {id : Ident} {X : Type u} {Pre : Mem → List Val → X → Prop}
    {chk : Mem → List Val → Bool} (hchk : ∀ m args, chk m args = true → ∃ x, Pre m args x)
    {fuel₁ fuel₂ : Nat} (h : checkPreReachedId ext p id chk fuel₁ fuel₂ = true) :
    FunPreReachedId S p id Pre := by
  unfold checkPreReachedId at h
  split at h
  · rename_i b s₀ hb hs₀
    split at h
    · rename_i t₀ fd args k m hrun
      split at h
      · rename_i r hret
        obtain ⟨t, s'⟩ := r
        obtain ⟨t₁, ht₁, hstar, fd', args', k', m', heq, hfd, hk, hc⟩ :=
          runToCall_sound (fun _ _ _ h => (step_plus_csem hext h).toStar) b chk fuel₁ s₀ [] t₀
            _ hrun
        cases heq
        obtain ⟨x, hx⟩ := hchk _ _ hc
        obtain ⟨hstar₂, hk₂⟩ := runUntil_csem hext isKRet hret
        obtain ⟨v, m'', rfl⟩ := isKRet_eq hk₂
        have hrun₀ := RunUntil.of_star_terminal
          (stop := fun s => ∃ v m', s = .Returnstate v .Kstop m')
          (fun _ hst _ _ => Bigstep.retAtStop_no_step hst) hstar₂ ⟨v, m'', rfl⟩
        exact ⟨b, _, s₀, t₁, _, _, _, x, t, v, m'', hb, hfd, initialState_sound hs₀,
          by simpa using hstar, hx, Bigstep.runUntil_plug_call hk hrun₀⟩
      · cases h
    · cases h
  · cases h

/-- The named form, for programs exported with name-based identifiers. -/
theorem preReached_of_check {S : ExtSpec} {ext : ExtExec} (hext : ExtSound S ext)
    {p : CsyntaxProgram} {f : String} {X : Type u} {Pre : Mem → List Val → X → Prop}
    {chk : Mem → List Val → Bool} (hchk : ∀ m args, chk m args = true → ∃ x, Pre m args x)
    {fuel₁ fuel₂ : Nat}
    (h : checkPreReachedId ext p (NameIdent.ofString f) chk fuel₁ fuel₂ = true) :
    FunPreReached S p f Pre :=
  preReachedId_of_check hext hchk h

/-! ## Whole runs of `main` -/

/-- From the initial state of `p`, `main` returns (to `Kstop`) within `fuel` steps. -/
def checkMainReturns (ext : ExtExec) (p : CsyntaxProgram) (fuel : Nat) (res : Val → Bool) :
    Bool :=
  match initialState p with
  | some s₀ =>
      match runUntil (globalenvC p) ext isKRet fuel s₀ [] with
      | some (_, .Returnstate v _ _) => res v
      | _ => false
  | none => false

/-- A successful `checkMainReturns`: a complete Csem execution of `p`, from an initial state to a
return of `main` whose value passes `res`. -/
theorem mainReturns_of_check {S : ExtSpec} {ext : ExtExec} (hext : ExtSound S ext)
    {p : CsyntaxProgram} {fuel : Nat} {res : Val → Bool}
    (h : checkMainReturns ext p fuel res = true) :
    ∃ s₀ t v m', CompCert.InitialState p s₀ ∧
      RunUntil (CompCert.Step S (globalenvC p)) (fun s => ∃ v m', s = .Returnstate v .Kstop m')
        s₀ t (.Returnstate v .Kstop m') ∧ res v = true := by
  unfold checkMainReturns at h
  split at h
  · rename_i s₀ hs₀
    split at h
    · rename_i t v k m' hrun
      obtain ⟨hstar, hk⟩ := runUntil_csem hext isKRet hrun
      obtain ⟨v', m'', heq⟩ := isKRet_eq hk
      cases heq
      exact ⟨s₀, t, _, _, initialState_sound hs₀,
        RunUntil.of_star_terminal (fun _ hst _ _ => Bigstep.retAtStop_no_step hst) hstar
          ⟨_, _, rfl⟩, h⟩
    · cases h
  · cases h

end SafeCompCert.CsemDirect.Exec
