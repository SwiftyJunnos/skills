/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcMemset
import SafeCompCert.CsemDirect.LocalStore.Call
import SafeCompCert.CsemDirect.Transport.Judgements

/-!
# `CsemWP`, part 1: the judgement

Track `csd-wp` (plan `docs/PLAN_CSEM_DIRECT.md`, §2.2, milestone M4).  A program logic on
**Cstrategy** states of a `Csyntax` program `p`, with no program transformation: proofs follow
the states of `Cstrategy.Step` (the deterministic left-to-right strategy of `Cstrategy.v`,
whose statement steps are those of `Csem`), and the transport of `CsemDirect/Transport` turns
the resulting per-call judgements into the trusted `Csem` statements.

## The judgement

`Wp c Q n t s` (index `n`, state `s` reached with trace `t` since the start of the call):
assuming the callee hypotheses of the context at index `n` (`c.E n`) and the local-store
invariant at `s` (`LocalStore.Inv`), every Cstrategy run of fewer than `n` steps from `s` ends
in a state that has a step or is a return to `Kstop` whose trace (from the start of the call)
and result satisfy `Q` (`Guard`).

* **Same-index rules.**  If every successor of `s` satisfies the judgement at index `n`, so does
  `s` (`wp_step`): a run of `j < n` steps from `s` is one step and a run of `j - 1 < n` steps.
  Hence symbolic execution never mentions the index.
* **One strict rule** (`wp_later`): every successor at index `n` gives `s` at index `n + 1`.
  It is used once per loop iteration (or per backward `goto`), with an induction on the index
  (`wp_ind`): invariants are stated directly on the states of a loop (`while`, `do`, `for`,
  labels), no loop encoding.
* **Calls** (`WP/Call.lean`): the callee hypotheses `c.E n` give the callee's judgement at
  index `n` (`Transport.CallOKN`), which is all a run of fewer than `n` steps needs
  (`Transport.call_split_N`); the local-store frame of the caller comes from
  `LocalStore.call_frame`.
* **Local store**: `Inv` is available at every state (it is preserved by every step under
  `ExtHides S` and `GenvOk ge`, `LocalStore.step_ok`), so the rules can hand out the frame
  facts of the promoted locals (`WP/Rules.lean`, `WP/Frame.lean`, `WP/Loc.lean`, `WP/Call.lean`).

`callOKN_of_wp` turns judgements at the call states `Callstate fd args Kstop m` into the
transport's `Transport.CallOKN` (`WP/Call.lean` adds the table form).
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert
open CompCert.Smallstep
open LocalStore (Inv GenvOk ExtHides)

universe u

/-- The context of a proof: the external functions `S`, the program `p`, the two hypotheses
of the local-store invariant (`ExtHides S`, `GenvOk (globalenvC p)`), and the callee
hypotheses `E n` available at index `n` (antitone in `n`). -/
structure Ctx where
  /-- the external functions -/
  S : ExtSpec
  /-- the program -/
  p : CsyntaxProgram
  /-- the external functions keep the protected blocks hidden -/
  hS : ExtHides S
  /-- every function of the program passes the local-store check -/
  hge : GenvOk (globalenvC p)
  /-- the callee hypotheses at index `n` -/
  E : Nat → Prop
  /-- they are antitone -/
  E_mono : ∀ {n n' : Nat}, n' ≤ n → E n → E n'

namespace Ctx

/-- The global environment. -/
abbrev ge (c : Ctx) : CGenv := globalenvC c.p

/-- The step relation: Cstrategy. -/
abbrev Step (c : Ctx) : CState → Trace → CState → Prop := Cstrategy.Step c.S c.ge

/-- The same context with other callee hypotheses. -/
def withE (c : Ctx) (E : Nat → Prop) (hE : ∀ {n n' : Nat}, n' ≤ n → E n → E n') : Ctx :=
  { c with E := E, E_mono := hE }

end Ctx

/-- The condition at the end of a run: a step exists, or the state is a return to `Kstop`
satisfying `Q`. -/
def Fin (c : Ctx) (Q : Trace → Val → Mem → Prop) (t : Trace) (s : CState) : Prop :=
  (∃ v m, s = .Returnstate v .Kstop m ∧ Q t v m) ∨ ∃ t' s', c.Step s t' s'

/-- Every run of fewer than `n` steps from `s` ends in a state satisfying `Fin`. -/
def Guard (c : Ctx) (n : Nat) (Q : Trace → Val → Mem → Prop) (s : CState) : Prop :=
  ∀ (j : Nat) (t : Trace) (s' : CState), j < n → StarN c.Step j s t s' → Fin c Q t s'

/-- **The judgement**: at index `n`, from the state `s` reached with trace `t`. -/
def Wp (c : Ctx) (Q : Trace → Val → Mem → Prop) (n : Nat) (t : Trace) (s : CState) : Prop :=
  c.E n → Inv c.ge s → Guard c n (fun t' => Q (t ++ t')) s

variable {c : Ctx} {Q : Trace → Val → Mem → Prop}

/-! ## Structural facts -/

theorem wp_zero {t : Trace} {s : CState} : Wp c Q 0 t s :=
  fun _ _ _ _ _ hj _ => absurd hj (Nat.not_lt_zero _)

theorem guard_mono {n n' : Nat} {s : CState} (h : Guard c n Q s) (hn : n' ≤ n) :
    Guard c n' Q s :=
  fun j t s' hj hrun => h j t s' (Nat.lt_of_lt_of_le hj hn) hrun

/-- The trace shift of a postcondition. -/
theorem fin_shift {t t₁ t₂ : Trace} {s : CState} (h : Fin c (fun t' => Q ((t ++ t₁) ++ t')) t₂ s) :
    Fin c (fun t' => Q (t ++ t')) (t₁ ++ t₂) s := by
  rcases h with ⟨v, m, hs, hq⟩ | h
  · exact .inl ⟨v, m, hs, by show Q (t ++ (t₁ ++ t₂)) v m; rw [← List.append_assoc]; exact hq⟩
  · exact .inr h

/-! ## The step rules -/

/-- **Step rule** (same index): if `s` has a step and every successor satisfies the judgement,
then so does `s`.  The invariant at `s` is available to prove both. -/
theorem wp_step {n : Nat} {t : Trace} {s : CState}
    (h : Inv c.ge s → (∃ t' s', c.Step s t' s') ∧
      ∀ t' s', c.Step s t' s' → Wp c Q n (t ++ t') s') : Wp c Q n t s := by
  intro hE hI j t₀ s₀ hj hrun
  obtain ⟨hex, hall⟩ := h hI
  cases hrun with
  | zero => exact .inr hex
  | @succ j' _ s₁ _ t₁ t₂ hs htail =>
      have hI₁ : Inv c.ge s₁ := (LocalStore.step_ok c.hS c.hge hs hI).1
      exact fin_shift (hall t₁ s₁ hs hE hI₁ j' t₂ s₀ (by omega) htail)

/-- The core of the strict rule: the callee hypotheses at index `n` suffice. -/
theorem guard_later {n : Nat} {t : Trace} {s : CState} (hE : c.E n) (hI : Inv c.ge s)
    (hex : ∃ t' s', c.Step s t' s')
    (hall : ∀ t' s', c.Step s t' s' → Wp c Q n (t ++ t') s') :
    Guard c (n + 1) (fun t' => Q (t ++ t')) s := by
  intro j t₀ s₀ hj hrun
  cases hrun with
  | zero => exact .inr hex
  | @succ j' _ s₁ _ t₁ t₂ hs htail =>
      have hI₁ : Inv c.ge s₁ := (LocalStore.step_ok c.hS c.hge hs hI).1
      exact fin_shift (hall t₁ s₁ hs hE hI₁ j' t₂ s₀ (by omega) htail)

/-- **Strict step rule**: every successor at index `n` gives `s` at index `n + 1`. -/
theorem wp_later {n : Nat} {t : Trace} {s : CState}
    (h : Inv c.ge s → (∃ t' s', c.Step s t' s') ∧
      ∀ t' s', c.Step s t' s' → Wp c Q n (t ++ t') s') : Wp c Q (n + 1) t s := by
  intro hE hI
  obtain ⟨hex, hall⟩ := h hI
  exact guard_later (c.E_mono (Nat.le_succ n) hE) hI hex hall

/-- A deterministic step: one successor, given. -/
theorem wp_step_det {n : Nat} {t t₁ : Trace} {s s₁ : CState}
    (hex : Inv c.ge s → c.Step s t₁ s₁)
    (huniq : ∀ t' s', c.Step s t' s' → t' = t₁ ∧ s' = s₁)
    (h : Wp c Q n (t ++ t₁) s₁) : Wp c Q n t s :=
  wp_step fun hI => ⟨⟨t₁, s₁, hex hI⟩, fun t' s' hs => by
    obtain ⟨rfl, rfl⟩ := huniq t' s' hs; exact h⟩

/-- A deterministic silent step. -/
theorem wp_step_det0 {n : Nat} {t : Trace} {s s₁ : CState}
    (hex : Inv c.ge s → c.Step s E0 s₁)
    (huniq : ∀ t' s', c.Step s t' s' → t' = E0 ∧ s' = s₁)
    (h : Wp c Q n t s₁) : Wp c Q n t s :=
  wp_step_det hex huniq (by rw [show t ++ E0 = t from List.append_nil t]; exact h)

/-- The strict form of `wp_step_det0`. -/
theorem wp_later_det0 {n : Nat} {t : Trace} {s s₁ : CState}
    (hex : Inv c.ge s → c.Step s E0 s₁)
    (huniq : ∀ t' s', c.Step s t' s' → t' = E0 ∧ s' = s₁)
    (h : Wp c Q n t s₁) : Wp c Q (n + 1) t s :=
  wp_later fun hI => ⟨⟨E0, s₁, hex hI⟩, fun t' s' hs => by
    obtain ⟨rfl, rfl⟩ := huniq t' s' hs
    rw [show t ++ E0 = t from List.append_nil t]; exact h⟩

/-- **Return to `Kstop`**: the postcondition at the current trace. -/
theorem wp_kret {n : Nat} {t : Trace} {v : Val} {m : Mem} (h : Q t v m) :
    Wp c Q n t (.Returnstate v .Kstop m) := by
  intro _ _ j t₀ s₀ _ hrun
  cases hrun with
  | zero => exact .inl ⟨v, m, rfl, by show Q (t ++ []) v m; rw [List.append_nil]; exact h⟩
  | succ hs _ => exact absurd hs LocalStore.no_step_kret

/-- **Induction on the index** (loops, backward `goto`): to prove the judgement at every index
for the states of an invariant `I`, prove it at index `n + 1` assuming it at index `n`.  Each
iteration uses `wp_later` once. -/
theorem wp_ind {I : Trace → CState → Prop}
    (h : ∀ n, (∀ t s, I t s → Wp c Q n t s) → ∀ t s, I t s → Wp c Q (n + 1) t s) :
    ∀ n t s, I t s → Wp c Q n t s := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => wp_zero
  | succ n ih => exact h n ih

/-- **Loop rule**: an invariant on the memories (and traces) at a loop head `mkS m`.  To prove
the judgement there, prove it at index `n + 1` assuming it at index `n` for every memory of the
invariant (`wp_later` once per iteration). -/
theorem wp_loop {Inv : Trace → Mem → Prop} {mkS : Mem → CState} {n : Nat} {t : Trace} {m₀ : Mem}
    (h : ∀ n, (∀ t m, Inv t m → Wp c Q n t (mkS m)) → ∀ t m, Inv t m → Wp c Q (n + 1) t (mkS m))
    (h₀ : Inv t m₀) : Wp c Q n t (mkS m₀) :=
  wp_ind (I := fun t s => ∃ m, s = mkS m ∧ Inv t m)
    (fun n ih t s ⟨m, hs, hm⟩ => hs ▸ h n (fun t m hm => ih t _ ⟨m, rfl, hm⟩) t m hm)
    n t _ ⟨m₀, rfl, h₀⟩

/-! ## From the judgement to the transport's contract -/

/-- The judgement at the call states `Callstate fd args Kstop m` of a precondition gives the
transport's step-indexed judgement `CallOKN`. -/
theorem callOKN_of_wp {n : Nat} {fd : CFundefC} {X : Type u} {Pre : Mem → List Val → X → Prop}
    {Post : X → List Val → Mem → Trace → Val → Mem → Prop}
    (hE : c.E n)
    (hinv : ∀ m args x, Pre m args x → Inv c.ge (.Callstate fd args .Kstop m))
    (h : ∀ m args x, Pre m args x → Wp c (Post x args m) n E0 (.Callstate fd args .Kstop m)) :
    Transport.CallOKN c.S c.p n fd Pre Post := by
  refine ⟨fun m args x hpre j t s hj hrun => ?_, fun m args x hpre j t v m' hj hrun => ?_⟩
  · rcases h m args x hpre hE (hinv m args x hpre) j t s hj hrun with ⟨v, m', rfl, _⟩ | hs
    · exact .inl ⟨v, m', rfl⟩
    · exact .inr hs
  · rcases h m args x hpre hE (hinv m args x hpre) j t _ hj hrun with ⟨v', m'', he, hq⟩ | ⟨_, _, hs⟩
    · cases he; exact hq
    · exact absurd hs LocalStore.no_step_kret

end WP
end CsemDirect
end SafeCompCert
