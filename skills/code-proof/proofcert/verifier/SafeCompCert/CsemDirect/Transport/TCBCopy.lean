/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.CsemRel
import SafeCompCert.CallRun
import SafeCompCert.NameIdent

/-!
# Local copies of the trusted C-level definitions used by the transport

The transport theorems of `CsemDirect/Transport` conclude the trusted statements of
`SafeCompCert/CsemTCB.lean` (`CSem_spec_holds`, `CSem_fun_spec_holds`, `CSem_call_safe`,
`CSem_fun_safe`, `CSem_safe`) and use the non-vacuity notion of
`SafeCompCert/CsemTCBNonVacuity.lean` (`CSem_fun_pre_reached`).  This module holds **word-for-word
copies** of the
definitions needed (same binders, same bodies, same `abbrev`/`def` kinds and universe), in the
namespace `SafeCompCert.CsemDirect.Transport.TCB`.

Their definitional equality with the trusted constants is checked by `rfl` in a scratch file
(`@TCB.CSem_fun_safe.{u} = @CsemTCB.CSem_fun_safe.{u}`, …; journal
`verifier/docs/csemdirect/JOURNAL-transport.md`).

The documentation of each definition is in the trusted module; only short summaries here.
-/

namespace SafeCompCert
namespace CsemDirect
namespace Transport
namespace TCB

open CompCert
open CompCert.Smallstep
open CallRun

universe u

/-- Copy of `CsemTCB.CSem_call_returns`: a Csem run of the call up to its own return. -/
abbrev CSem_call_returns (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC) (args : List Val)
    (k : Cont) (m : Mem) (t : Trace) (v : Val) (m' : Mem) : Prop :=
  RunUntil (CompCert.Step S (globalenvC p)) (fun s => ∃ v m', s = .Returnstate v k m')
    (.Callstate fd args k m) t (.Returnstate v k m')

/-- Copy of `CsemTCB.CSem_eval_call`: the first-return run at `Kstop`. -/
abbrev CSem_eval_call (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC) (args : List Val)
    (m : Mem) (t : Trace) (v : Val) (m' : Mem) : Prop :=
  CSem_call_returns S p fd args .Kstop m t v m'

/-- Copy of `CsemTCB.CSem_call_stops`: a run of the call up to its return or a stuck state. -/
abbrev CSem_call_stops (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC) (args : List Val)
    (k : Cont) (m : Mem) (t : Trace) (s : CState) : Prop :=
  RunUntil (CompCert.Step S (globalenvC p))
    (fun s => (∃ v m', s = .Returnstate v k m') ∨
      ∀ (t' : Trace) (s' : CState), ¬ CompCert.Step S (globalenvC p) s t' s')
    (.Callstate fd args k m) t s

/-- Copy of `CsemTCB.CSem_spec_holds`: partial correctness of the function definition `fd`. -/
def CSem_spec_holds (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC) {X : Type u}
    (Pre : Mem → List Val → X → Prop)
    (Post : X → List Val → Mem → Trace → Val → Mem → Prop) : Prop :=
  ∀ (s₀ : CState) (t₀ : Trace) (k : Cont) (m : Mem) (args : List Val) (x : X),
    CompCert.InitialState p s₀ →
    Star (CompCert.Step S (globalenvC p)) s₀ t₀ (.Callstate fd args k m) →
    Pre m args x →
    ∀ (t : Trace) (v : Val) (m' : Mem),
      CSem_eval_call S p fd args m t v m' →
      Post x args m t v m'

/-- Copy of `CsemTCB.CSem_fun_spec_holds`: partial correctness of the function named `f`. -/
def CSem_fun_spec_holds (S : ExtSpec) (p : CsyntaxProgram) (f : String) {X : Type u}
    (Pre : Mem → List Val → X → Prop)
    (Post : X → List Val → Mem → Trace → Val → Mem → Prop) : Prop :=
  ∀ (b : Block) (fd : CFundefC),
    Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd →
    CSem_spec_holds S p fd Pre Post

/-- Copy of `CsemTCB.CSem_call_safe`: no undefined behaviour in the calls of `fd`. -/
def CSem_call_safe (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC) {X : Type u}
    (Pre : Mem → List Val → X → Prop) : Prop :=
  ∀ (s₀ : CState) (t₀ : Trace) (k : Cont) (m : Mem) (args : List Val) (x : X),
    CompCert.InitialState p s₀ →
    Star (CompCert.Step S (globalenvC p)) s₀ t₀ (.Callstate fd args k m) →
    Pre m args x →
    ∀ (t : Trace) (s : CState),
      CSem_call_stops S p fd args k m t s →
      ∃ (v : Val) (m' : Mem), s = .Returnstate v k m'

/-- Copy of `CsemTCB.CSem_fun_safe`: no undefined behaviour in the calls of the function
named `f`. -/
def CSem_fun_safe (S : ExtSpec) (p : CsyntaxProgram) (f : String) {X : Type u}
    (Pre : Mem → List Val → X → Prop) : Prop :=
  ∀ (b : Block) (fd : CFundefC),
    Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd →
    CSem_call_safe S p fd Pre

/-- Copy of `CsemTCB.CSem_safe`: absence of undefined behaviour in the program `p`. -/
def CSem_safe (S : ExtSpec) (p : CsyntaxProgram) : Prop :=
  ∀ (s₀ : CState) (t : Trace) (s : CState),
    CompCert.InitialState p s₀ →
    Star (CompCert.Step S (globalenvC p)) s₀ t s →
    (∃ (t' : Trace) (s' : CState), CompCert.Step S (globalenvC p) s t' s') ∨
      (∃ r : I32, CompCert.FinalState s r)

/-- Copy of `CsemTCB.CSem_fun_pre_reached` (`CsemTCBNonVacuity`): a reachable, returning call
satisfying `Pre`. -/
def CSem_fun_pre_reached (S : ExtSpec) (p : CsyntaxProgram) (f : String) {X : Type u}
    (Pre : Mem → List Val → X → Prop) : Prop :=
  ∃ (b : Block) (fd : CFundefC) (s₀ : CState) (t₀ : Trace) (k : Cont) (m : Mem)
    (args : List Val) (x : X) (t : Trace) (v : Val) (m' : Mem),
    Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b ∧
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd ∧
    CompCert.InitialState p s₀ ∧
    Star (CompCert.Step S (globalenvC p)) s₀ t₀ (.Callstate fd args k m) ∧
    Pre m args x ∧
    CSem_call_returns S p fd args k m t v m'

end TCB
end Transport
end CsemDirect
end SafeCompCert
