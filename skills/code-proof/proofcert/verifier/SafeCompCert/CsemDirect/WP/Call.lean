/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.WP.Rules
import SafeCompCert.CsemDirect.LocalStore.Initial
import SafeCompCert.CsemDirect.Transport.Call
import SafeCompCert.CsemDirect.Transport.External

/-!
# `CsemWP`, part 5: calls, function entry, and the per-function judgements

* `Flat ge fd m args`: the five flat facts of the local-store invariant at a call state
  `Callstate fd args Kstop m` (`LocalStore.inv_callstate_kstop_iff`).  Every precondition of
  the program logic carries them (`Spec.full`); a caller provides them automatically from its
  own invariant (`flat_of_inv`), `main` from the initial memory (`flat_initial`).
* `wp_callstate` (**the call rule**): at a call state `Callstate fd args K m` of a caller (`K` a
  call continuation, in practice `Kcall f e C ty k`), the callee is given by its step-indexed
  judgement at the current index, from the callee hypotheses of the context
  (`Transport.CallOKN`): internal functions (from a table or from a proved `CallOK`) and
  external functions (`Transport.callOK_external_iff`) alike.  The run of the callee is split at
  its first return (`Transport.starN_reflect_split` with the continuation substitution of
  `Bigstep/ContIndep.lean`), the postcondition holds there, and the promoted locals of the caller and of
  every frame below are unchanged (`LocalStore.call_frame`).
* `wp_entry`: entry of an internal function (allocation of the locals, binding of the
  parameters), deterministic.
* `callOK_of_wp` (non-recursive callees, the callee hypotheses holding at every index) and
  `table_ok` (a table of mutually recursive functions, `Transport.table_sound`): the body proofs
  give the transport's `CallOK`.
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert
open CompCert.Smallstep
open LocalStore (Inv protK MemOk ValsOk FunOK)
open Bigstep (RetAtStop Plugged)

universe u v

/-! ## The flat entry facts -/

/-- The five flat facts of the local-store invariant at `Callstate fd args Kstop m`. -/
def Flat (ge : CGenv) (fd : CFundefC) (m : Mem) (args : List Val) : Prop :=
  Mem.Wf m ∧ MemOk (fun _ => False) m ∧ ValsOk (fun _ => False) m.nextblock args ∧ FunOK fd ∧
    ∀ id b, Genv.findSymbol ge.genvGenv id = some b → b < m.nextblock

theorem inv_of_flat {ge : CGenv} {fd : CFundefC} {m : Mem} {args : List Val}
    (h : Flat ge fd m args) : Inv ge (.Callstate fd args .Kstop m) :=
  LocalStore.inv_callstate_kstop_iff.2 h

/-- A caller's call state gives the flat facts of the callee. -/
theorem flat_of_inv {ge : CGenv} {fd : CFundefC} {m : Mem} {args : List Val} {K : Cont}
    (h : Inv ge (.Callstate fd args K m)) : Flat ge fd m args :=
  LocalStore.inv_callstate_kstop_iff.1 (LocalStore.inv_callstate_kstop h)

/-- The flat facts at the initial call state of an accepted program. -/
theorem flat_initial {p : CsyntaxProgram} (hp : LocalStore.checkProgram p = true) {fd : CFundefC}
    {m₀ : Mem} {args : List Val} (h : CompCert.InitialState p (.Callstate fd args .Kstop m₀)) :
    Flat (globalenvC p) fd m₀ args :=
  LocalStore.inv_callstate_kstop_iff.1 (LocalStore.inv_initial hp h)

/-! ## Specifications -/

/-- A function specification of the program logic: the precondition without the flat facts
(added by `Spec.full`), the postcondition in the shape of the trusted statements. -/
structure Spec where
  /-- the logical variable -/
  X : Type u
  /-- the precondition (memory, arguments, logical variable) -/
  Pre : Mem → List Val → X → Prop
  /-- the postcondition (logical variable, arguments, entry memory, trace, result, exit
  memory) -/
  Post : X → List Val → Mem → Trace → Val → Mem → Prop

/-- The precondition with the flat entry facts. -/
def Spec.FullPre (ge : CGenv) (fd : CFundefC) (sp : Spec.{u}) : Mem → List Val → sp.X → Prop :=
  fun m args x => sp.Pre m args x ∧ Flat ge fd m args

/-- The transport's specification record of `sp` at `fd`. -/
def Spec.full (ge : CGenv) (fd : CFundefC) (sp : Spec.{u}) : Transport.FunSpec.{u} :=
  ⟨sp.X, sp.FullPre ge fd, sp.Post⟩

/-! ## The call rule -/

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace}

/-- **The call rule.**  See the module docstring.  The callee judgement is required at every
index where the callee hypotheses of the context hold. -/
theorem wp_callstate {fd : CFundefC} {args : List Val} {K : Cont} {m : Mem}
    (hK : isCallCont K = true) {X : Type u} {Pre : Mem → List Val → X → Prop}
    {Post : X → List Val → Mem → Trace → Val → Mem → Prop}
    (hspec : ∀ n, c.E n → Transport.CallOKN c.S c.p n fd Pre Post)
    (h : Inv c.ge (.Callstate fd args K m) → ∃ x, Pre m args x ∧
      ∀ t₁ v m', Post x args m t₁ v m' → Mem.UnchangedOn (fun b _ => protK K b) m m' →
        Wp c Q n (t ++ t₁) (.Returnstate v K m')) :
    Wp c Q n t (.Callstate fd args K m) := by
  intro hE hI j t₀ s₀ hj hrun
  obtain ⟨x, hpre, hk⟩ := h hI
  have hok := hspec n hE
  rcases Transport.starN_reflect_split (step := c.Step)
      (fun _ _ _ _ he hns hs => Bigstep.stepT_unplug hK he hns hs)
      hrun Bigstep.plugged_kstop_callstate with
    ⟨s₁, he, hrun₁, hk₁⟩ | ⟨j₁, j₂, t₁, t₂, v, m', hj', ht, h₁, h₂⟩
  · rcases hok.1 m args x hpre j t₀ s₁ hj hrun₁ with hr | ⟨t', s₁', hs₁⟩
    · exact absurd hr hk₁
    · obtain ⟨s', hs', -⟩ := Bigstep.stepT_plug hK he hs₁
      exact .inr ⟨t', s', hs'⟩
  · have hpost := hok.2 m args x hpre j₁ t₁ v m' (by omega) h₁
    obtain ⟨hun, hI'⟩ := LocalStore.call_frame c.hS c.hge hK hI h₁.toStar
    subst ht
    exact fin_shift (hk t₁ v m' hpost hun hE hI' j₂ t₂ s₀ (by omega) h₂)

/-- The call rule for a callee specified with `Spec` (flat facts supplied by the rule). -/
theorem wp_call_spec {fd : CFundefC} {args : List Val} {K : Cont} {m : Mem}
    (hK : isCallCont K = true) {sp : Spec.{u}}
    (hspec : ∀ n, c.E n → Transport.SpecOKN c.S c.p n fd (sp.full c.ge fd))
    (h : ∃ x, sp.Pre m args x ∧
      ∀ t₁ v m', sp.Post x args m t₁ v m' → Mem.UnchangedOn (fun b _ => protK K b) m m' →
        Wp c Q n (t ++ t₁) (.Returnstate v K m')) :
    Wp c Q n t (.Callstate fd args K m) := by
  refine wp_callstate hK hspec fun hI => ?_
  obtain ⟨x, hpre, hk⟩ := h
  exact ⟨x, ⟨hpre, flat_of_inv hI⟩, hk⟩

/-! ## Function entry -/

theorem wp_entry {f : Function} {vargs : List Val} {k : Cont} {e : CEnv} {m m1 m2 : Mem}
    (hnorep : ListNorepet (varNames f.fnParams ++ varNames f.fnVars))
    (ha : AllocVariables c.ge emptyEnv m (f.fnParams ++ f.fnVars) e m1)
    (hb : BindParameters c.ge e m1 f.fnParams vargs m2)
    (hvol : ∀ p ∈ f.fnParams, typeIsVolatile p.2 = false)
    (hw : Wp c Q n t (.State f f.fnBody k e m2)) :
    Wp c Q n t (.Callstate (.Internal f) vargs k m) :=
  wp_det (det_internal hnorep ha hb hvol) hw

/-! ## From body proofs to the transport's judgements -/

/-- **Non-recursive form**: if the callee hypotheses hold at every index, judgements at the
call states of a precondition give `CallOK`. -/
theorem callOK_of_wp {fd : CFundefC} {X : Type u} {Pre : Mem → List Val → X → Prop}
    {Post : X → List Val → Mem → Trace → Val → Mem → Prop} (hE : ∀ n, c.E n)
    (hinv : ∀ m args x, Pre m args x → Flat c.ge fd m args)
    (h : ∀ m args x, Pre m args x → ∀ n,
      Wp c (Post x args m) n E0 (.Callstate fd args .Kstop m)) :
    Transport.CallOK c.S c.p fd Pre Post :=
  Transport.callOK_iff_forall.2 fun n =>
    callOKN_of_wp (hE n) (fun m args x hp => inv_of_flat (hinv m args x hp))
      (fun m args x hp => h m args x hp n)

/-- `callOK_of_wp` for a `Spec`. -/
theorem specOK_of_wp {fd : CFundefC} {sp : Spec.{u}} (hE : ∀ n, c.E n)
    (h : ∀ m args x, sp.Pre m args x → Flat c.ge fd m args → ∀ n,
      Wp c (sp.Post x args m) n E0 (.Callstate fd args .Kstop m)) :
    Transport.SpecOK c.S c.p fd (sp.full c.ge fd) :=
  callOK_of_wp hE (fun _ _ _ hp => hp.2) (fun m args x hp n => h m args x hp.1 hp.2 n)

/-- The callee hypotheses of a table of specifications at index `n`. -/
def TableE (S : ExtSpec) (p : CsyntaxProgram) {ι : Sort v} (fds : ι → CFundefC)
    (sp : ι → Spec.{u}) (n : Nat) : Prop :=
  ∀ i, Transport.SpecOKN S p n (fds i) ((sp i).full (globalenvC p) (fds i))

theorem tableE_mono {S : ExtSpec} {p : CsyntaxProgram} {ι : Sort v} {fds : ι → CFundefC}
    {sp : ι → Spec.{u}} {n n' : Nat} (hn : n' ≤ n) (h : TableE S p fds sp n) :
    TableE S p fds sp n' :=
  fun i => (h i).mono hn

/-- The context of a table: its callee hypotheses are the table's entries. -/
def Ctx.ofTable (S : ExtSpec) (p : CsyntaxProgram) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) {ι : Sort v} (fds : ι → CFundefC)
    (sp : ι → Spec.{u}) : Ctx :=
  { S := S, p := p, hS := hS, hge := hge, E := TableE S p fds sp, E_mono := tableE_mono }

/-- **Table form** (mutual recursion): for each entry, the judgement at the states entered from
its call states at index `n`, under the table's hypotheses at index `n`, gives every entry of the
table.  Entry `i` must take a step from its call state (`wp_later`-style), which is what lets
the hypotheses at `n` suffice. -/
theorem table_ok {S : ExtSpec} {p : CsyntaxProgram} {hS : LocalStore.ExtHides S}
    {hge : LocalStore.GenvOk (globalenvC p)} {ι : Sort v} {fds : ι → CFundefC}
    {sp : ι → Spec.{u}}
    (h : ∀ i m args x, (sp i).Pre m args x → Flat (globalenvC p) (fds i) m args →
      (∃ t' s', Cstrategy.Step S (globalenvC p) (.Callstate (fds i) args .Kstop m) t' s') ∧
      ∀ t' s', Cstrategy.Step S (globalenvC p) (.Callstate (fds i) args .Kstop m) t' s' →
        ∀ n, Wp (Ctx.ofTable S p hS hge fds sp) ((sp i).Post x args m) n t' s') :
    ∀ i, Transport.SpecOK S p (fds i) ((sp i).full (globalenvC p) (fds i)) := by
  apply Transport.table_sound
  intro n hn i
  refine ⟨fun m args x hpre j t s hj hrun => ?_, fun m args x hpre j t v m' hj hrun => ?_⟩
  · obtain ⟨hex, hall⟩ := h i m args x hpre.1 hpre.2
    have hg := guard_later (c := Ctx.ofTable S p hS hge fds sp) (Q := (sp i).Post x args m)
      (t := E0) hn (inv_of_flat hpre.2) hex (fun t' s' hs => hall t' s' hs n)
    rcases hg j t s hj hrun with ⟨v, m', rfl, _⟩ | hs
    · exact .inl ⟨v, m', rfl⟩
    · exact .inr hs
  · obtain ⟨hex, hall⟩ := h i m args x hpre.1 hpre.2
    have hg := guard_later (c := Ctx.ofTable S p hS hge fds sp) (Q := (sp i).Post x args m)
      (t := E0) hn (inv_of_flat hpre.2) hex (fun t' s' hs => hall t' s' hs n)
    rcases hg j t _ hj hrun with ⟨v', m'', he, hq⟩ | ⟨_, _, hs⟩
    · cases he; exact hq
    · exact absurd hs LocalStore.no_step_kret

/-! ## External functions -/

/-- An external function's `Spec` from its domain and result conditions
(`Transport.callOK_external_iff`). -/
theorem specOK_external {S : ExtSpec} {p : CsyntaxProgram} {ef : ExternalFunction}
    {targs : List CType} {tres : CType} {cc : CallingConvention} {sp : Spec.{u}}
    (hdom : ∀ m args x, sp.Pre m args x → ∃ t v m', externalCall S ef (globalenvC p) args m t v m')
    (hres : ∀ m args x t v m', sp.Pre m args x → externalCall S ef (globalenvC p) args m t v m' →
      sp.Post x args m t v m') :
    Transport.SpecOK S p (.External ef targs tres cc)
      (sp.full (globalenvC p) (.External ef targs tres cc)) :=
  Transport.callOK_external_iff.2
    ⟨fun m args x hp => hdom m args x hp.1, fun m args x t v m' hp hc => hres m args x t v m' hp.1 hc⟩

end WP
end CsemDirect
end SafeCompCert
