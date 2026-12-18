/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.EntryInv.Step
import SafeCompCert.CsemDirect.LocalStore.Initial
import SafeCompCert.CsemDirect.Transport.Theorems

/-!
# Entry invariant: the call-entry facts at every Csem-reachable call state

* `finv_initial`: `FInv` holds at the initial state of a program passing
  `LocalStore.checkProgram`;
* `reachable_finv`: hence at every state reachable under Csem (`CompCert.Step`, every evaluation
  order), for every external specification with `ExtHides`;
* `reachCallInv_flat`: **the hypothesis `Transport.ReachCallInv S p fd R` of the transport
  theorems, for the flat local-store entry facts `R = FlatFacts (globalenvC p)`, discharged for
  every function `fd`**;
* `reachCallInv_kstop`: the same with `FunOK fd`, as the local-store invariant at a `Kstop` call
  state (`LocalStore.Inv ge (.Callstate fd args .Kstop m)`), the precondition shape of the WP;
* `reachCallInv_arity`: a second, independent Csem invariant (no hypothesis on `p` or `S`): the
  arguments of a reachable call are as many as the parameters of the callee's type; used by the
  witness to show how entry invariants combine (`Transport.reachCallInv_and`).
-/

namespace SafeCompCert
namespace CsemDirect
namespace EntryInv

open CompCert
open LocalStore
open Transport (ReachCallInv reachCallInv_of_invariant reachCallInv_and)

/-! ## The flat invariant at reachable states -/

/-- **Initial state.** -/
theorem finv_initial {p : CsyntaxProgram} (hp : checkProgram p = true) {s : CState}
    (hs : InitialState p s) : FInv (globalenvC p) s := by
  cases hs with
  | initial_state_intro b fd m₀ hm hb hf _ =>
      obtain ⟨_, hok, hsym⟩ := initMem_facts hm
      refine ⟨⟨Mem.wf_initMem _ hm, hok, hsym⟩, ?_, ?_, rfl, trivial⟩
      · intro v hv; cases hv
      exact genvOk_of_check hp (.Vptr b Ptrofs.zero) fd (by
        simp only [Genv.findFunct]; simpa using hf)

/-- **Every Csem-reachable state** of an accepted program satisfies `FInv`. -/
theorem reachable_finv {S : ExtSpec} (hS : ExtHides S) {p : CsyntaxProgram}
    (hp : checkProgram p = true) {s₀ s : CState} {t : Trace} (h₀ : InitialState p s₀)
    (hst : Smallstep.Star (CompCert.Step S (globalenvC p)) s₀ t s) : FInv (globalenvC p) s :=
  star_finv hS (genvOk_of_check hp) hst (finv_initial hp h₀)

/-- **The entry hypothesis of the transport, discharged**: at every call state reachable under
Csem from the initial state of a program passing `checkProgram`, for every external
specification with `ExtHides`, the memory is well formed, no cell holds a pointer at or beyond
`nextblock`, the arguments point below `nextblock`, and the global symbols lie below
`nextblock`.  For every function `fd`. -/
theorem reachCallInv_flat {S : ExtSpec} {p : CsyntaxProgram} (hp : checkProgram p = true)
    (hS : ExtHides S) (fd : CFundefC) : ReachCallInv S p fd (FlatFacts (globalenvC p)) :=
  reachCallInv_of_invariant (FInv (globalenvC p)) (fun _ hs => finv_initial hp hs)
    (fun _ _ _ hs hst => step_finv hS (genvOk_of_check hp) hst hs)
    (fun _ _ _ h => ⟨h.1.wf, h.1.mem, h.2.1, h.1.symb⟩)

/-- The same facts with `FunOK fd`, as the local-store invariant at a `Kstop` call state. -/
theorem reachCallInv_kstop {S : ExtSpec} {p : CsyntaxProgram} (hp : checkProgram p = true)
    (hS : ExtHides S) (fd : CFundefC) :
    ReachCallInv S p fd (fun m args => LocalStore.Inv (globalenvC p) (.Callstate fd args .Kstop m)) :=
  reachCallInv_of_invariant (FInv (globalenvC p)) (fun _ hs => finv_initial hp hs)
    (fun _ _ _ hs hst => step_finv hS (genvOk_of_check hp) hst hs)
    (fun _ _ _ h => flatFacts_iff_inv.1 ⟨⟨h.1.wf, h.1.mem, h.2.1, h.1.symb⟩, h.2.2.1⟩)

/-- The flat facts combine with any other entry invariant. -/
theorem reachCallInv_flat_and {S : ExtSpec} {p : CsyntaxProgram} (hp : checkProgram p = true)
    (hS : ExtHides S) {fd : CFundefC} {R : Mem → List Val → Prop}
    (hR : ReachCallInv S p fd R) :
    ReachCallInv S p fd (fun m args => FlatFacts (globalenvC p) m args ∧ R m args) :=
  reachCallInv_and (reachCallInv_flat hp hS fd) hR

/-! ## A second entry invariant: arity -/

/-- The arguments are as many as the parameters of the type of the callee. -/
def Arity (fd : CFundefC) (args : List Val) : Prop :=
  ∃ tyargs tres cc, typeOfFundef fd = .Tfunction tyargs tres cc ∧ args.length = tyargs.length

/-- The arity invariant: on call states only. -/
def AInv : CState → Prop
  | .Callstate fd args _ _ => Arity fd args
  | _ => True

theorem castArguments_length {m : Mem} {el : Exprlist} {tys : List CType} {vs : List Val}
    (h : CastArguments m el tys vs) : vs.length = tys.length := by
  induction h with
  | cast_args_nil => rfl
  | cast_args_cons _ _ _ _ _ _ _ _ _ ih => simp [ih]

theorem step_ainv {S : ExtSpec} {ge : CGenv} {s s' : CState} {t : Trace}
    (hst : CompCert.Step S ge s t s') (_ : AInv s) : AInv s' := by
  rcases hst with h | h
  · cases h with
    | step_call C f a k e m fd vargs ty hc _ =>
        cases hc with
        | red_call vf tyf _ tyargs tyres cconv el _ _ _ _ hcast hty _ =>
            exact ⟨tyargs, tyres, cconv, hty, castArguments_length hcast⟩
    | _ => trivial
  · cases h <;> trivial

/-- **Arity at every Csem-reachable call state**, for every program and every external
specification. -/
theorem reachCallInv_arity {S : ExtSpec} {p : CsyntaxProgram} (fd : CFundefC) :
    ReachCallInv S p fd (fun _ args => Arity fd args) :=
  reachCallInv_of_invariant AInv
    (fun _ hs => by
      cases hs with
      | initial_state_intro _ _ _ _ _ _ ht => exact ⟨[], _, _, ht, rfl⟩)
    (fun _ _ _ hs hst => step_ainv hst hs)
    (fun _ _ _ h => h)

end EntryInv
end CsemDirect
end SafeCompCert
