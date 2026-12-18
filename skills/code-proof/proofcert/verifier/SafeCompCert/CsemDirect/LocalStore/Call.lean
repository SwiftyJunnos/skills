/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.LocalStore.Frame
import SafeCompCert.CsemDirect.Bigstep.ContIndep
import SafeCompCert.VerifierWFFast

/-!
# Local store: call states at `Kstop` and the frame lemma of a WP call rule

(Adopted from review `csd-localstore-review2`.)  The per-call judgements of the transport
start at `Callstate fd args Kstop m` with an arbitrary memory and arguments.

* `inv_callstate_kstop_iff`: `Inv` there is exactly five flat facts (`Mem.Wf`, all-cells
  `MemOk ∅`, arguments and symbols below `nextblock`, `FunOK fd`); a WP precondition at a `Kstop`
  call state must carry them.  They are needed: a pointer at or beyond `nextblock` in memory or in
  the arguments would alias the first local allocated at entry.  **Where they come from**: the
  trusted statements quantify over Csem-reachable call states, while `inv_reachable` covers only
  Cstrategy-reachable states and the full `Inv` is not Csem-invariant (a Csem `lred` turns
  `Evar x` into `Eloc b_x`); a separate Csem invariant with nothing protected is needed (journal,
  "M4/M5 boundary").
* `inv_callstate_kstop`: a caller's call state (any continuation) gives the `Kstop` invariant of
  the callee;
* `call_frame`: a Cstrategy run of the callee from `Callstate fd args Kstop m` to a return
  leaves the promotable locals of the caller (continuation `k0`) and of the frames below
  unchanged, and gives back `Inv` at the return to `k0` (through the continuation
  extension and `runAbove_of_kstop`);
* `entry_protected`: at the state entered from a call of an internal function, every
  promotable local with a positive identifier has a block, and that block is protected.
-/

namespace SafeCompCert
namespace CsemDirect
namespace LocalStore

open CompCert
open Bigstep (Plugged RetAtStop)

/-! ## 1. Bridge at `Kstop` -/

/-- `Inv` at a `Kstop` call state is exactly five flat facts. -/
theorem inv_callstate_kstop_iff {ge : CGenv} {fd : CFundefC} {args : List Val} {m : Mem} :
    Inv ge (.Callstate fd args .Kstop m) ↔
      Mem.Wf m ∧ MemOk (fun _ => False) m ∧ ValsOk (fun _ => False) m.nextblock args ∧
      FunOK fd ∧ ∀ id b, Genv.findSymbol ge.genvGenv id = some b → b < m.nextblock := by
  constructor
  · rintro ⟨hwf, hok, hargs, hfd, _, hi, hhi, hc⟩
    exact ⟨hwf, hok, hargs, hfd, fun id b hb => Nat.lt_of_lt_of_le (hc id b hb) hhi⟩
  · rintro ⟨hwf, hok, hargs, hfd, hs⟩
    exact ⟨hwf, hok, hargs, hfd, rfl, m.nextblock, Nat.le_refl _, hs⟩

/-- A caller-side call state (any continuation) gives the `Kstop` invariant of the callee. -/
theorem inv_callstate_kstop {ge : CGenv} {fd : CFundefC} {args : List Val} {k : Cont} {m : Mem}
    (h : Inv ge (.Callstate fd args k m)) : Inv ge (.Callstate fd args .Kstop m) := by
  obtain ⟨hwf, hok, hargs, hfd, _, hi, hhi, hc⟩ := h
  obtain ⟨_, hs⟩ := contOk_bounds k hc
  exact inv_callstate_kstop_iff.2 ⟨hwf, memOk_mono (fun _ h => h.elim) hok,
    valsOk_mono (fun _ h => h.elim) (Nat.le_refl _) hargs, hfd,
    fun id b hb => Nat.lt_of_lt_of_le (hs id b hb).1 hhi⟩

/-! ## 2. Callee given by a contract at `Kstop`: the frame lemma of the call rule -/

theorem contTail_plug (k0 : Cont) : ∀ k : Cont, ContTail k0 (Bigstep.plug k0 k) := by
  intro k
  induction k with
  | Kstop => exact .refl
  | Kdo _ ih => exact .kdo ih
  | Kseq _ _ ih => exact .kseq ih
  | Kifthenelse _ _ _ ih => exact .kif ih
  | Kwhile1 _ _ _ ih => exact .kwhile1 ih
  | Kwhile2 _ _ _ ih => exact .kwhile2 ih
  | Kdowhile1 _ _ _ ih => exact .kdowhile1 ih
  | Kdowhile2 _ _ _ ih => exact .kdowhile2 ih
  | Kfor2 _ _ _ _ ih => exact .kfor2 ih
  | Kfor3 _ _ _ _ ih => exact .kfor3 ih
  | Kfor4 _ _ _ _ ih => exact .kfor4 ih
  | Kswitch1 _ _ ih => exact .kswitch1 ih
  | Kswitch2 _ ih => exact .kswitch2 ih
  | Kreturn _ ih => exact .kreturn ih
  | Kcall _ _ _ _ _ ih => exact .kcall ih

theorem plugged_above {k0 : Cont} {s₀ s : CState} (h : Plugged k0 s₀ s) (hnr : ¬ RetAtStop s₀)
    (hns : s₀ ≠ .Stuckstate) : Above k0 s := by
  subst h
  cases s₀ with
  | State _ _ k _ _ | ExprState _ _ k _ _ | Callstate _ _ k _ => exact contTail_plug k0 k
  | Returnstate v k m =>
      refine ⟨contTail_plug k0 k, fun he => hnr ⟨v, m, ?_⟩⟩
      rw [Bigstep.eq_stop_of_plug_eq he]
  | Stuckstate => exact absurd rfl hns

theorem no_step_stuck {S : ExtSpec} {ge : CGenv} {t : Trace} {s : CState} :
    ¬ Cstrategy.Step S ge .Stuckstate t s := by
  rintro (h | h) <;> cases h

theorem no_step_kret {S : ExtSpec} {ge : CGenv} {v : Val} {m : Mem} {t : Trace} {s : CState} :
    ¬ Cstrategy.Step S ge (.Returnstate v .Kstop m) t s := by
  rintro (h | h) <;> cases h

/-- The image under `Plugged k0` of a Cstrategy run from a `Kstop` state is a callee run
(`RunAbove k0`). -/
theorem runAbove_of_kstop {S : ExtSpec} {ge : CGenv} {k0 : Cont} (hk0 : isCallCont k0 = true)
    {s₀ s₀' : CState} {t : Trace} (h : Smallstep.Star (Cstrategy.Step S ge) s₀ t s₀') :
    ∀ {s : CState}, Plugged k0 s₀ s → ∃ s', Plugged k0 s₀' s' ∧ RunAbove S ge k0 s t s' := by
  induction h with
  | refl => intro s he; exact ⟨s, he, .refl _⟩
  | step hst _ ih =>
      intro s he
      have ha : Above k0 s := plugged_above he
        (fun ⟨v, m, hr⟩ => by subst hr; exact no_step_kret hst)
        (fun hr => by subst hr; exact no_step_stuck hst)
      obtain ⟨s₁', hs', he'⟩ := Bigstep.stepT_plug hk0 he hst
      obtain ⟨s', he2, hr⟩ := ih he'
      exact ⟨s', he2, .step ha hs' hr⟩

/-- **Frame lemma of the call rule.** The callee's correctness is a judgement on runs from
`Callstate fd args Kstop m` (`Transport.CallSpecS`); the caller is at continuation `k0`
(a `Kcall`). Any such `Kstop` run to a return leaves the caller's (and lower frames')
promotable locals unchanged and gives back `Inv` at the return to `k0`. -/
theorem call_frame {S : ExtSpec} {ge : CGenv} (hS : ExtHides S) (hge : GenvOk ge) {k0 : Cont}
    (hk0 : isCallCont k0 = true) {fd : CFundefC} {args : List Val} {m m' : Mem} {t : Trace}
    {v : Val} (hinv : Inv ge (.Callstate fd args k0 m))
    (hrun : Smallstep.Star (Cstrategy.Step S ge) (.Callstate fd args .Kstop m) t
      (.Returnstate v .Kstop m')) :
    Mem.UnchangedOn (fun b _ => protK k0 b) m m' ∧ Inv ge (.Returnstate v k0 m') := by
  obtain ⟨s', he, hr⟩ := runAbove_of_kstop hk0 hrun Bigstep.plugged_kstop_callstate
  have : s' = .Returnstate v k0 m' := he.symm
  subst this
  exact ⟨callee_unchanged hS hge hinv hr, star_inv hS hge hr.star hinv⟩

/-! ## Promoted locals are protected at entry -/

theorem allocVariables_dom {ge : CGenv} {e : CEnv} {m : Mem} {vars : List (Ident × CType)}
    {e' : CEnv} {m' : Mem} (h : AllocVariables ge e m vars e' m') :
    ∀ x, ((∃ v, e.get x = some v) ∨ ∃ ty, (x, ty) ∈ vars ∧ 1 ≤ x) → ∃ v, e'.get x = some v := by
  induction h with
  | alloc_variables_nil e m => intro x hx; rcases hx with hx | ⟨_, h, _⟩; exact hx; cases h
  | alloc_variables_cons e m id ty vars m₁ b₁ m₂ e₂ _ _ ih =>
      intro x hx
      apply ih
      by_cases hxi : x = id
      · subst hxi
        rcases hx with ⟨v, hv⟩ | ⟨_, _, hpos⟩
        · exact .inl ⟨(b₁, ty), PTree.get_set_same (PTree.get_pos hv) _ _⟩
        · exact .inl ⟨(b₁, ty), PTree.get_set_same hpos _ _⟩
      · rcases hx with ⟨v, hv⟩ | ⟨t, ht, hpos⟩
        · exact .inl ⟨v, by rw [PTree.get_set_ne hxi]; exact hv⟩
        · rcases List.mem_cons.1 ht with he | ht
          · cases he; exact absurd rfl hxi
          · exact .inr ⟨t, ht, hpos⟩

/-- At the state entered from a call of an internal function, every promotable local `x`
(positive identifier) has a block, which is protected. -/
theorem entry_protected {S : ExtSpec} {ge : CGenv} {f : Function} {vargs : List Val}
    {k : Cont} {m : Mem} {t : Trace} {s : CState}
    (hst : Cstrategy.Step S ge (.Callstate (.Internal f) vargs k m) t s) :
    ∃ e m', s = .State f f.fnBody k e m' ∧
      ∀ x, isPromotable f x = true → 1 ≤ x → ∃ b ty, e.get x = some (b, ty) ∧ protE f e b := by
  rcases hst with hst | hst
  · cases hst
  · cases hst with
    | step_internal_function _ _ _ _ e m₁ m₂ _ ha _ =>
        refine ⟨e, m₂, rfl, fun x hp hpos => ?_⟩
        have hdecl : ∃ ty, (x, ty) ∈ f.fnParams ++ f.fnVars := by
          simp only [isPromotable, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hp
          obtain ⟨⟨⟨⟨y, ty⟩, hm, hy⟩, _⟩, _⟩ := hp
          exact ⟨ty, by simp only at hy; subst hy; exact hm⟩
        obtain ⟨ty, hty⟩ := hdecl
        obtain ⟨⟨b, ty'⟩, hb⟩ := allocVariables_dom ha x (.inr ⟨ty, hty, hpos⟩)
        exact ⟨b, ty', hb, x, ty', hp, hb⟩

end LocalStore
end CsemDirect
end SafeCompCert
