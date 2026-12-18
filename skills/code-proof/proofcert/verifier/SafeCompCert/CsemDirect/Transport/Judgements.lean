/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.Cstrategy
import SafeCompCert.CsemDirect.Bigstep.ContIndep

/-!
# Per-function judgements on Cstrategy states (the contract of the program logic)

These are the judgements a Csem-direct program logic (plan `PLAN_CSEM_DIRECT.md`, milestone M4)
must establish for each function, and from which `CsemDirect/Transport/Theorems.lean` derives
the trusted statements (`CSem_fun_safe`, `CSem_fun_spec_holds`, `CSem_safe`) for every
evaluation order.  They speak about **Cstrategy** (the deterministic left-to-right strategy of
`Cstrategy.v`) runs of **one call made from the empty continuation**, small-step, partial
correctness:

* `CallSafeS S p fd Pre`: for every memory `m`, arguments `args` and logical variable `x` with
  `Pre m args x`, every state that a Cstrategy run from `Callstate fd args Kstop m` reaches is a
  return to `Kstop` or has a Cstrategy step.  (A return to `Kstop` has no step, so the runs end
  there: nothing is said after the call; termination is not required.)
* `CallSpecS S p fd Pre Post`: for every such call, every Cstrategy run that reaches a return
  `Returnstate v Kstop m'` (with trace `t`) satisfies `Post x args m t v m'` — the shape of the
  trusted postconditions (`CsemTCB.CSem_spec_holds`): logical variable, arguments, entry memory,
  trace, result, exit memory.  Memory frames (`Modifies`, …) and trace properties are written in
  `Post`.
* `CallOK = CallSafeS ∧ CallSpecS`.

**Why calls from `Kstop`.**  The callee's run does not depend on the caller's continuation
(`Bigstep/ContIndep.lean`): a first-return run from any call continuation `k` is the image of a run from
`Kstop` with `k` substituted for the bottom `Kstop` (`Plugged k`), in both directions.  So a
judgement at `Kstop` is the judgement at every calling context (`Transport/Call.lean`,
`call_split`), and the program logic never carries the caller's continuation.

**Why `Star` rather than `CallRun.RunUntil`.**  At `Kstop` the stop states (returns to `Kstop`)
are terminal, so a `Star` run to a return is a first-return run
(`CallRun.RunUntil.iff_star_of_terminal`), and safety "up to the return" is plain progress of
every reached state.  Symbolic execution then only has to follow steps.

**Recursion: step-indexed judgements.**  `CallSafeN S p n fd Pre` and `CallSpecN S p n fd Pre
Post` restrict the runs to fewer than `n` steps; `CallOKN` is their conjunction.  They hold for
`n = 0` vacuously, are antitone in `n`, and their conjunction over all `n` is `CallOK`
(`callOK_iff_forall`).  A table of (mutually) recursive functions is proved by showing that the
specifications at index `n` imply them at `n + 1` (`table_sound`): a callee entered after at
least one step of the caller's run of fewer than `n + 1` steps runs for fewer than `n` steps, so
the induction hypothesis applies to it (`Transport/Call.lean`, `call_split_N`).
-/

namespace SafeCompCert
namespace CsemDirect
namespace Transport

open CompCert
open CompCert.Smallstep
open Bigstep (RetAtStop retAtStop_no_stepT)

universe u v

/-! ## The judgements -/

/-- **Safety of the calls of `fd` from `Kstop`, Cstrategy.**  Every state reached by a
Cstrategy run of a call of `fd` satisfying `Pre` is a return to `Kstop` or has a step. -/
def CallSafeS (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC) {X : Type u}
    (Pre : Mem → List Val → X → Prop) : Prop :=
  ∀ (m : Mem) (args : List Val) (x : X), Pre m args x →
    ∀ (t : Trace) (s : CState),
      Star (Cstrategy.Step S (globalenvC p)) (.Callstate fd args .Kstop m) t s →
      RetAtStop s ∨ ∃ (t' : Trace) (s' : CState), Cstrategy.Step S (globalenvC p) s t' s'

/-- **Partial correctness of the calls of `fd` from `Kstop`, Cstrategy.**  Every Cstrategy
run of a call of `fd` satisfying `Pre` that returns satisfies `Post`. -/
def CallSpecS (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC) {X : Type u}
    (Pre : Mem → List Val → X → Prop)
    (Post : X → List Val → Mem → Trace → Val → Mem → Prop) : Prop :=
  ∀ (m : Mem) (args : List Val) (x : X), Pre m args x →
    ∀ (t : Trace) (v : Val) (m' : Mem),
      Star (Cstrategy.Step S (globalenvC p)) (.Callstate fd args .Kstop m) t
        (.Returnstate v .Kstop m') →
      Post x args m t v m'

/-- Safety and partial correctness of the calls of `fd` from `Kstop`. -/
def CallOK (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC) {X : Type u}
    (Pre : Mem → List Val → X → Prop)
    (Post : X → List Val → Mem → Trace → Val → Mem → Prop) : Prop :=
  CallSafeS S p fd Pre ∧ CallSpecS S p fd Pre Post

/-! ## Step-indexed judgements (recursion) -/

/-- `CallSafeS` for the runs of fewer than `n` steps. -/
def CallSafeN (S : ExtSpec) (p : CsyntaxProgram) (n : Nat) (fd : CFundefC) {X : Type u}
    (Pre : Mem → List Val → X → Prop) : Prop :=
  ∀ (m : Mem) (args : List Val) (x : X), Pre m args x →
    ∀ (j : Nat) (t : Trace) (s : CState), j < n →
      StarN (Cstrategy.Step S (globalenvC p)) j (.Callstate fd args .Kstop m) t s →
      RetAtStop s ∨ ∃ (t' : Trace) (s' : CState), Cstrategy.Step S (globalenvC p) s t' s'

/-- `CallSpecS` for the runs of fewer than `n` steps. -/
def CallSpecN (S : ExtSpec) (p : CsyntaxProgram) (n : Nat) (fd : CFundefC) {X : Type u}
    (Pre : Mem → List Val → X → Prop)
    (Post : X → List Val → Mem → Trace → Val → Mem → Prop) : Prop :=
  ∀ (m : Mem) (args : List Val) (x : X), Pre m args x →
    ∀ (j : Nat) (t : Trace) (v : Val) (m' : Mem), j < n →
      StarN (Cstrategy.Step S (globalenvC p)) j (.Callstate fd args .Kstop m) t
        (.Returnstate v .Kstop m') →
      Post x args m t v m'

/-- `CallOK` for the runs of fewer than `n` steps. -/
def CallOKN (S : ExtSpec) (p : CsyntaxProgram) (n : Nat) (fd : CFundefC) {X : Type u}
    (Pre : Mem → List Val → X → Prop)
    (Post : X → List Val → Mem → Trace → Val → Mem → Prop) : Prop :=
  CallSafeN S p n fd Pre ∧ CallSpecN S p n fd Pre Post

variable {S : ExtSpec} {p : CsyntaxProgram} {fd : CFundefC} {X : Type u}
  {Pre : Mem → List Val → X → Prop} {Post : X → List Val → Mem → Trace → Val → Mem → Prop}

theorem callSafeS_iff_forall : CallSafeS S p fd Pre ↔ ∀ n, CallSafeN S p n fd Pre := by
  constructor
  · intro h n m args x hpre j t s _ hrun
    exact h m args x hpre t s hrun.toStar
  · intro h m args x hpre t s hrun
    obtain ⟨j, hj⟩ := StarN.exists_of_star hrun
    exact h (j + 1) m args x hpre j t s (Nat.lt_succ_self j) hj

theorem callSpecS_iff_forall : CallSpecS S p fd Pre Post ↔ ∀ n, CallSpecN S p n fd Pre Post := by
  constructor
  · intro h n m args x hpre j t v m' _ hrun
    exact h m args x hpre t v m' hrun.toStar
  · intro h m args x hpre t v m' hrun
    obtain ⟨j, hj⟩ := StarN.exists_of_star hrun
    exact h (j + 1) m args x hpre j t v m' (Nat.lt_succ_self j) hj

theorem callOK_iff_forall : CallOK S p fd Pre Post ↔ ∀ n, CallOKN S p n fd Pre Post := by
  rw [CallOK, callSafeS_iff_forall, callSpecS_iff_forall]
  exact ⟨fun ⟨h1, h2⟩ n => ⟨h1 n, h2 n⟩, fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩⟩

theorem CallOK.toN (h : CallOK S p fd Pre Post) (n : Nat) : CallOKN S p n fd Pre Post :=
  callOK_iff_forall.mp h n

theorem callOKN_zero : CallOKN S p 0 fd Pre Post :=
  ⟨fun _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _),
   fun _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩

theorem CallOKN.mono {n n' : Nat} (h : CallOKN S p n fd Pre Post) (hn : n' ≤ n) :
    CallOKN S p n' fd Pre Post :=
  ⟨fun m args x hpre j t s hj hrun => h.1 m args x hpre j t s (Nat.lt_of_lt_of_le hj hn) hrun,
   fun m args x hpre j t v m' hj hrun =>
     h.2 m args x hpre j t v m' (Nat.lt_of_lt_of_le hj hn) hrun⟩

/-- **One obligation for both judgements** (review `csd-transport-review2`, S2): every state
reached by a run of fewer than `n` steps is a return to `Kstop` satisfying `Post`, or has a
step.  (A return to `Kstop` has no step, so a run reaching one ends there.)  The natural target
of a program logic. -/
theorem callOKN_of_reach {n : Nat}
    (h : ∀ m args x, Pre m args x → ∀ j t s, j < n →
      StarN (Cstrategy.Step S (globalenvC p)) j (.Callstate fd args .Kstop m) t s →
      (∃ v m', s = .Returnstate v .Kstop m' ∧ Post x args m t v m') ∨
      ∃ t' s', Cstrategy.Step S (globalenvC p) s t' s') :
    CallOKN S p n fd Pre Post :=
  ⟨fun m args x hp j t s hj hrun => (h m args x hp j t s hj hrun).imp
      (fun ⟨v, m', he, _⟩ => ⟨v, m', he⟩) id,
   fun m args x hp j t v m' hj hrun => by
      rcases h m args x hp j t _ hj hrun with ⟨v', m'', he, hpost⟩ | ⟨_, _, hs⟩
      · cases he; exact hpost
      · exact (retAtStop_no_stepT ⟨_, _, rfl⟩ hs).elim⟩

/-- `callOKN_of_reach` for `CallOK` and runs of any length. -/
theorem callOK_of_reach
    (h : ∀ m args x, Pre m args x → ∀ t s,
      Star (Cstrategy.Step S (globalenvC p)) (.Callstate fd args .Kstop m) t s →
      (∃ v m', s = .Returnstate v .Kstop m' ∧ Post x args m t v m') ∨
      ∃ t' s', Cstrategy.Step S (globalenvC p) s t' s') :
    CallOK S p fd Pre Post :=
  callOK_iff_forall.mpr fun _ =>
    callOKN_of_reach fun m args x hp _ t s _ hrun => h m args x hp t s hrun.toStar

/-- At `Kstop`, a `Star` run to a return is a first-return run (`CallRun.RunUntil`). -/
theorem star_kret_iff_runUntil {s : CState} {t : Trace} {v : Val} {m' : Mem} :
    Star (Cstrategy.Step S (globalenvC p)) s t (.Returnstate v .Kstop m') ↔
      CallRun.RunUntil (Cstrategy.Step S (globalenvC p)) RetAtStop s t (.Returnstate v .Kstop m') :=
  (CallRun.RunUntil.iff_star_of_terminal (step := Cstrategy.Step S (globalenvC p)) (stop := RetAtStop)
    (fun _ h _ _ hs => retAtStop_no_stepT h hs) (s' := .Returnstate v .Kstop m') ⟨v, m', rfl⟩).symm

/-! ## Consequence rules -/

theorem CallSafeS.pre {X' : Type v} {Pre' : Mem → List Val → X' → Prop}
    (h : CallSafeS S p fd Pre) (hpre : ∀ m args x', Pre' m args x' → ∃ x, Pre m args x) :
    CallSafeS S p fd Pre' := by
  intro m args x' hp t s hrun
  obtain ⟨x, hx⟩ := hpre m args x' hp
  exact h m args x hx t s hrun

theorem CallSpecS.post {Post' : X → List Val → Mem → Trace → Val → Mem → Prop}
    (h : CallSpecS S p fd Pre Post)
    (hpost : ∀ x args m t v m', Pre m args x → Post x args m t v m' → Post' x args m t v m') :
    CallSpecS S p fd Pre Post' :=
  fun m args x hp t v m' hrun => hpost x args m t v m' hp (h m args x hp t v m' hrun)

theorem CallSpecS.pre {Pre' : Mem → List Val → X → Prop} (h : CallSpecS S p fd Pre Post)
    (hpre : ∀ m args x, Pre' m args x → Pre m args x) : CallSpecS S p fd Pre' Post :=
  fun m args x hp t v m' hrun => h m args x (hpre m args x hp) t v m' hrun

/-! ## Specification tables (mutual recursion) -/

/-- A function specification: logical variable type, pre- and postcondition (the shape of the
trusted statements).

Universe: one table fixes one universe `u` for the logical variables of all its entries.  All
the existing trusted per-program and any-client statements are at universe `0` (review
`csd-transport-review2` §4: 960 statements measured), so one table at `Type` suffices; an entry at
another universe can be stated at `ULift X` and recovered by `callOK_of_ulift`, which leaves the
final statements unchanged.

Name: `LibcExtSpec.FunSpec` is a different notion (a libc entry); when both namespaces are
opened, qualify as `Transport.FunSpec`. -/
structure FunSpec where
  /-- the type of the logical variable -/
  X : Type u
  /-- the precondition, on the entry memory and the arguments -/
  Pre : Mem → List Val → X → Prop
  /-- the postcondition: logical variable, arguments, entry memory, trace, result, exit memory -/
  Post : X → List Val → Mem → Trace → Val → Mem → Prop

/-- `CallOK` for a specification record. -/
abbrev SpecOK (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC) (sp : FunSpec.{u}) : Prop :=
  CallOK S p fd sp.Pre sp.Post

/-- `CallOKN` for a specification record. -/
abbrev SpecOKN (S : ExtSpec) (p : CsyntaxProgram) (n : Nat) (fd : CFundefC)
    (sp : FunSpec.{u}) : Prop :=
  CallOKN S p n fd sp.Pre sp.Post

/-- A judgement stated at `ULift X` gives the judgement at `X` (same final statements).  From
review `csd-transport-review2`. -/
theorem callOK_of_ulift {X : Type u} {Pre : Mem → List Val → X → Prop}
    {Post : X → List Val → Mem → Trace → Val → Mem → Prop}
    (h : CallOK S p fd (fun m args (x : ULift.{v} X) => Pre m args x.down)
      (fun x => Post x.down)) :
    CallOK S p fd Pre Post :=
  ⟨fun m args x hp t s hrun => h.1 m args ⟨x⟩ hp t s hrun,
   fun m args x hp t v m' hrun => h.2 m args ⟨x⟩ hp t v m' hrun⟩

/-- **Soundness of a specification table.**  A table assigns a function definition `fd i` and a
specification `sp i` to every index `i` (several entries may share a function).  If, for every
`n`, all the entries holding for the runs of fewer than `n` steps imply all of them for the runs
of fewer than `n + 1` steps, then every entry holds.  The step case is where a program logic
proves each body, using the entries at index `n` for the calls it meets
(`Transport/Call.lean`, `call_split_N`). -/
theorem table_sound {ι : Sort v} (fds : ι → CFundefC) (sp : ι → FunSpec.{u})
    (h : ∀ n, (∀ i, SpecOKN S p n (fds i) (sp i)) → ∀ i, SpecOKN S p (n + 1) (fds i) (sp i)) :
    ∀ i, SpecOK S p (fds i) (sp i) := by
  have hn : ∀ n i, SpecOKN S p n (fds i) (sp i) := by
    intro n
    induction n with
    | zero => exact fun _ => callOKN_zero
    | succ n ih => exact h n ih
  exact fun i => callOK_iff_forall.mpr (fun n => hn n i)

end Transport
end CsemDirect
end SafeCompCert
