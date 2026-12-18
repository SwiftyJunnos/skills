/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.WP.Loc

/-!
# `CsemWP`, part 13: the statement layer (triples)

Hoare-style triples over the statements of a function body, on top of the judgement `Wp`
(review `csd-wp-review2`, lever 1).  A proof of a body is then a composition of per-statement
facts: the joins after an `if` are assertions, not restated continuations, and a huge function
can be split into per-statement (or per-case) lemmas.

**Index-uniform judgement.**  `Wp c Q n` is not antitone in `n` (the callee hypotheses `c.E n`
are a premise).  The layer uses `WpA c Q N t s := ∀ j ≤ N, Wp c Q j t s`, antitone by
construction, so that the continuations of a statement given at an index `N` serve every
smaller index (loops consume one index per iteration).

**Triples.**  For a body of `f` in the environment `e`, with the function's postcondition `Q`:

* `ETriple c Q f e P a Qv`: from any state satisfying `P`, the expression `a` (in any context
  `k`) reaches a value `v` with `Qv v` (or the function's postcondition is reached first);
* `Triple c Q f e P s Qn Qb Qc`: from `P`, the statement `s` ends normally in `Qn`, by `break`
  in `Qb`, by `continue` in `Qc`; a `return` inside `s` must establish `Q` (the continuations
  `k` are those of the body: `callCont k = Kstop`).

Rules: `triple_skip`, `triple_break`, `triple_continue`, `triple_seq`, `triple_do`,
`triple_if`, `triple_while`, `triple_dowhile`, `triple_for`, `triple_label`, `triple_return`,
`triple_return_none`, consequence and existential rules; `etriple_simple`, `etriple_conseq`;
`triple_run` (a body from its triple).  Inside an `ETriple` or a `triple_do` premise, the
expression-level rules and `csp_*` tactics of `WP/Loc.lean`, `WP/Tactics.lean` apply after
`intro j hj` (`WpA` unfolds to `Wp` at every `j ≤ N`).
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert LocalStore

/-- The judgement at every index up to `N` (antitone in `N`). -/
def WpA (c : Ctx) (Q : Trace → Val → Mem → Prop) (N : Nat) (t : Trace) (s : CState) : Prop :=
  ∀ j, j ≤ N → Wp c Q j t s

variable {c : Ctx} {Q : Trace → Val → Mem → Prop}

theorem WpA.mono {N N' : Nat} {t : Trace} {s : CState} (h : WpA c Q N t s) (hN : N' ≤ N) :
    WpA c Q N' t s := fun j hj => h j (Nat.le_trans hj hN)

theorem WpA.wp {N : Nat} {t : Trace} {s : CState} (h : WpA c Q N t s) : Wp c Q N t s :=
  h N (Nat.le_refl _)

theorem wpA_det {N : Nat} {t : Trace} {s s' : CState} (h : DetStep c.S c.ge s E0 s')
    (hw : WpA c Q N t s') : WpA c Q N t s := fun j hj => wp_det h (hw j hj)

theorem wpA_det_later {N : Nat} {t : Trace} {s s' : CState} (h : DetStep c.S c.ge s E0 s')
    (hw : WpA c Q N t s') : WpA c Q (N + 1) t s := fun j hj => by
  cases j with
  | zero => exact wp_zero
  | succ j => exact wp_det_later h (hw j (by omega))

theorem wpA_zero {t : Trace} {s : CState} : WpA c Q 0 t s := fun j hj => by
  obtain rfl : j = 0 := by omega
  exact wp_zero

/-- Induction on the index: a loop invariant at a loop head. -/
theorem wpA_loop {N : Nat} {Inv : Trace → Mem → Prop} {mkS : Mem → CState}
    (h : ∀ n, n < N → (∀ t m, Inv t m → WpA c Q n t (mkS m)) →
      ∀ t m, Inv t m → WpA c Q (n + 1) t (mkS m)) :
    ∀ t m, Inv t m → WpA c Q N t (mkS m) := by
  induction N with
  | zero => exact fun _ _ _ => wpA_zero
  | succ N ih =>
    exact h N (Nat.lt_succ_self _) (ih fun n hn hI => h n (Nat.lt_succ_of_lt hn) hI)

section
variable (c Q) (f : Function) (e : CEnv)

/-- The continuations of a statement at index `N`: normal end, `break`, `continue`. -/
structure Conts (k : Cont) (N : Nat) (Qn Qb Qc : Trace → Mem → Prop) : Prop where
  normal : ∀ t m, Qn t m → WpA c Q N t (.State f .Sskip k e m)
  brk : ∀ t m, Qb t m → WpA c Q N t (.State f .Sbreak k e m)
  cont : ∀ t m, Qc t m → WpA c Q N t (.State f .Scontinue k e m)

/-- **Expression triple**: from `P`, `a` evaluates (in any context) to a value satisfying
`Qv`. -/
def ETriple (P : Trace → Mem → Prop) (a : Expr) (Qv : Val → Trace → Mem → Prop) : Prop :=
  ∀ (k : Cont) (N : Nat),
    (∀ v t m, Qv v t m → WpA c Q N t (.ExprState f (.Eval v a.typeof) k e m)) →
    ∀ t m, P t m → WpA c Q N t (.ExprState f a k e m)

/-- **Statement triple** (the body's continuations: `callCont k = Kstop`). -/
def Triple (P : Trace → Mem → Prop) (s : Statement) (Qn Qb Qc : Trace → Mem → Prop) : Prop :=
  ∀ (k : Cont) (N : Nat), callCont k = .Kstop → Conts c Q f e k N Qn Qb Qc →
    ∀ t m, P t m → WpA c Q N t (.State f s k e m)

end

variable {f : Function} {e : CEnv}

theorem Conts.mono {k : Cont} {N N' : Nat} {Qn Qb Qc : Trace → Mem → Prop}
    (h : Conts c Q f e k N Qn Qb Qc) (hN : N' ≤ N) : Conts c Q f e k N' Qn Qb Qc :=
  ⟨fun t m hq => (h.normal t m hq).mono hN, fun t m hq => (h.brk t m hq).mono hN,
    fun t m hq => (h.cont t m hq).mono hN⟩

/-! ## Using a triple -/

/-- **Running a statement** from its triple (e.g. the body of a function from `Kstop`). -/
theorem triple_run {P Qn Qb Qc : Trace → Mem → Prop} {s : Statement} {k : Cont} {n : Nat}
    {t : Trace} {m : Mem} (h : Triple c Q f e P s Qn Qb Qc) (hk : callCont k = .Kstop)
    (hc : Conts c Q f e k n Qn Qb Qc) (hP : P t m) : Wp c Q n t (.State f s k e m) :=
  (h k n hk hc t m hP).wp

/-- The continuations of a whole body: falling off its end returns `Vundef` (a `void`
function), with the local state `Loc` in `Qn`; no `break`/`continue` escapes the body. -/
theorem conts_body {N : Nat} {Qn : Trace → Mem → Prop}
    (hn : ∀ t m, Qn t m → ∃ m₀ W vs, Loc c.ge f e m₀ W m vs ∧
      ∀ m', Mem.UnchangedOn (fun b o => ¬ W b o) m₀ m' →
        Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m' → Q t .Vundef m') :
    Conts c Q f e .Kstop N Qn (fun _ _ => False) (fun _ _ => False) :=
  ⟨fun t m hq j _ => by
      obtain ⟨m₀, W, vs, hL, hw⟩ := hn t m hq
      exact wp_skip_ret_loc hL hw,
    fun _ _ h => h.elim, fun _ _ h => h.elim⟩

/-! ## Structural rules -/

section
variable {P P' Qn Qb Qc Qn' Qb' Qc' : Trace → Mem → Prop} {s s1 s2 : Statement}

theorem triple_conseq (h : Triple c Q f e P' s Qn' Qb' Qc') (hP : ∀ t m, P t m → P' t m)
    (hn : ∀ t m, Qn' t m → Qn t m) (hb : ∀ t m, Qb' t m → Qb t m)
    (hc : ∀ t m, Qc' t m → Qc t m) : Triple c Q f e P s Qn Qb Qc :=
  fun k N hk hC t m hp => h k N hk ⟨fun t m hq => hC.normal t m (hn t m hq),
    fun t m hq => hC.brk t m (hb t m hq), fun t m hq => hC.cont t m (hc t m hq)⟩ t m (hP t m hp)

theorem triple_pre (h : Triple c Q f e P' s Qn Qb Qc) (hP : ∀ t m, P t m → P' t m) :
    Triple c Q f e P s Qn Qb Qc :=
  triple_conseq h hP (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)

/-- Existential elimination in the precondition. -/
theorem triple_exists {X : Sort u} {P : X → Trace → Mem → Prop}
    (h : ∀ x, Triple c Q f e (P x) s Qn Qb Qc) :
    Triple c Q f e (fun t m => ∃ x, P x t m) s Qn Qb Qc :=
  fun k N hk hC t m ⟨x, hp⟩ => h x k N hk hC t m hp

/-- A pure fact of the precondition. -/
theorem triple_pure {F : Prop} (h : F → Triple c Q f e P s Qn Qb Qc) :
    Triple c Q f e (fun t m => F ∧ P t m) s Qn Qb Qc :=
  fun k N hk hC t m ⟨hF, hp⟩ => h hF k N hk hC t m hp

theorem triple_skip : Triple c Q f e P .Sskip P Qb Qc :=
  fun _ _ _ hC t m hp => hC.normal t m hp

theorem triple_break : Triple c Q f e P .Sbreak Qn P Qc :=
  fun _ _ _ hC t m hp => hC.brk t m hp

theorem triple_continue : Triple c Q f e P .Scontinue Qn Qb P :=
  fun _ _ _ hC t m hp => hC.cont t m hp

/-- **Sequence.** -/
theorem triple_seq {R : Trace → Mem → Prop} (h1 : Triple c Q f e P s1 R Qb Qc)
    (h2 : Triple c Q f e R s2 Qn Qb Qc) : Triple c Q f e P (.Ssequence s1 s2) Qn Qb Qc := by
  intro k N hk hC t m hp
  refine wpA_det det_seq (h1 (.Kseq s2 k) N hk ⟨fun t m hr => ?_, fun t m hq => ?_,
    fun t m hq => ?_⟩ t m hp)
  · exact wpA_det det_skip_seq (h2 k N hk hC t m hr)
  · exact wpA_det det_break_seq (hC.brk t m hq)
  · exact wpA_det det_continue_seq (hC.cont t m hq)

theorem triple_label {lbl : Label} (h : Triple c Q f e P s Qn Qb Qc) :
    Triple c Q f e P (.Slabel lbl s) Qn Qb Qc :=
  fun k N hk hC t m hp => wpA_det det_label (h k N hk hC t m hp)

end

/-! ## Expressions -/

section
variable {P P' : Trace → Mem → Prop} {a : Expr} {Qv Qv' : Val → Trace → Mem → Prop}

theorem etriple_conseq (h : ETriple c Q f e P' a Qv') (hP : ∀ t m, P t m → P' t m)
    (hQ : ∀ v t m, Qv' v t m → Qv v t m) : ETriple c Q f e P a Qv :=
  fun k N hk t m hp => h k N (fun v t m hq => hk v t m (hQ v t m hq)) t m (hP t m hp)

/-- **A simple expression** is evaluated in one step. -/
theorem etriple_simple (hs : Cstrategy.Simple a = true) (hnv : ∀ v ty, a ≠ .Eval v ty)
    (h : ∀ t m, P t m → ∃ v, Cstrategy.EvalSimpleRvalue c.ge e m a v ∧ Qv v t m) :
    ETriple c Q f e P a Qv := by
  intro k N hk t m hp j hj
  obtain ⟨v, hev, hq⟩ := h t m hp
  exact wp_simple hs hnv hev (hk v t m hq j hj)

/-- A value is already evaluated. -/
theorem etriple_val {v : Val} {ty : CType} (h : ∀ t m, P t m → Qv v t m) :
    ETriple c Q f e P (.Eval v ty) Qv :=
  fun _ _ hk t m hp => hk v t m (h t m hp)

end

/-! ## Statements with expressions -/

section
variable {P Qn Qb Qc : Trace → Mem → Prop} {a : Expr}

/-- **Expression statement** `a;`. -/
theorem triple_do (h : ETriple c Q f e P a (fun _ t m => Qn t m)) :
    Triple c Q f e P (.Sdo a) Qn Qb Qc := by
  intro k N _ hC t m hp
  exact wpA_det det_do (h (.Kdo k) N (fun v t m hq => wpA_det det_val_do (hC.normal t m hq)) t m hp)

/-- **Conditional**: the test evaluates to a value whose boolean selects the branch. -/
theorem triple_if {s1 s2 : Statement} {Qv : Val → Trace → Mem → Prop}
    {P1 P2 : Trace → Mem → Prop} (hE : ETriple c Q f e P a Qv)
    (hb : ∀ v t m, Qv v t m → ∃ b, boolVal v a.typeof m = some b ∧
      (b = true → P1 t m) ∧ (b = false → P2 t m))
    (h1 : Triple c Q f e P1 s1 Qn Qb Qc) (h2 : Triple c Q f e P2 s2 Qn Qb Qc) :
    Triple c Q f e P (.Sifthenelse a s1 s2) Qn Qb Qc := by
  intro k N hk hC t m hp
  refine wpA_det det_if (hE (.Kifthenelse s1 s2 k) N (fun v t m hq => ?_) t m hp)
  obtain ⟨b, hbv, hb1, hb2⟩ := hb v t m hq
  refine wpA_det (det_val_if hbv) ?_
  cases b
  · exact h2 k N hk hC t m (hb2 rfl)
  · exact h1 k N hk hC t m (hb1 rfl)

/-- **`return a;`** to the `Kstop` of the call, with the local state at the return. -/
theorem triple_return {Qv : Val → Trace → Mem → Prop} (hE : ETriple c Q f e P a Qv)
    (hr : ∀ v t m, Qv v t m → ∃ v', semCast v a.typeof f.fnReturn m = some v' ∧
      ∃ m₀ W vs, Loc c.ge f e m₀ W m vs ∧
        ∀ m', Mem.UnchangedOn (fun b o => ¬ W b o) m₀ m' →
          Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m' → Q t v' m') :
    Triple c Q f e P (.Sreturn (some a)) Qn Qb Qc := by
  intro k N hk _ t m hp
  refine wpA_det det_return_some (hE (.Kreturn k) N (fun v t m hq j _ => ?_) t m hp)
  obtain ⟨v', hc, m₀, W, vs, hL, hw⟩ := hr v t m hq
  exact wp_ret_loc hL hk hc hw

/-- **`return;`** to the `Kstop` of the call. -/
theorem triple_return_none
    (hr : ∀ t m, P t m → ∃ m₀ W vs, Loc c.ge f e m₀ W m vs ∧
      ∀ m', Mem.UnchangedOn (fun b o => ¬ W b o) m₀ m' →
        Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m' → Q t .Vundef m') :
    Triple c Q f e P (.Sreturn none) Qn Qb Qc := by
  intro k N hk _ t m hp j _
  obtain ⟨m₀, W, vs, hL, hw⟩ := hr t m hp
  obtain ⟨args, m₂, hent⟩ := hL.ent
  obtain ⟨m', hfree, hun⟩ := frame_free hent hL.frame
  refine wp_det (det_return_none hfree) ?_
  rw [hk]
  exact wp_kret (hw m' (frw_close hL.fr hun) hun)

end

/-! ## Loops -/

section
variable {I J Qn Qb Qc : Trace → Mem → Prop} {x : Expr} {s : Statement}

/-- **`while (x) s`** with the invariant `I` at the loop head. -/
theorem triple_while {Qv : Val → Trace → Mem → Prop} {Pb : Trace → Mem → Prop}
    (hE : ETriple c Q f e I x Qv)
    (hb : ∀ v t m, Qv v t m → ∃ b, boolVal v x.typeof m = some b ∧
      (b = true → Pb t m) ∧ (b = false → Qn t m))
    (hbody : Triple c Q f e Pb s I Qn I) : Triple c Q f e I (.Swhile x s) Qn Qb Qc := by
  intro k N hk hC
  refine wpA_loop (mkS := fun m => .State f (.Swhile x s) k e m) fun n hn ih t m hI => ?_
  refine wpA_det_later det_while (hE (.Kwhile1 x s k) n (fun v t m hq => ?_) t m hI)
  obtain ⟨b, hbv, hb1, hb2⟩ := hb v t m hq
  cases b
  · exact wpA_det (det_val_while_false hbv) ((hC.normal t m (hb2 rfl)).mono (by omega))
  · refine wpA_det (det_val_while_true hbv) (hbody (.Kwhile2 x s k) n hk ⟨fun t m hI' => ?_,
      fun t m hq => ?_, fun t m hI' => ?_⟩ t m (hb1 rfl))
    · exact wpA_det det_skip_while (ih t m hI')
    · exact wpA_det det_break_while ((hC.normal t m hq).mono (by omega))
    · exact wpA_det det_continue_while (ih t m hI')

/-- **`do s while (x)`** with the invariant `I` at the loop head (`J` after the body). -/
theorem triple_dowhile {Qv : Val → Trace → Mem → Prop} (hbody : Triple c Q f e I s J Qn J)
    (hE : ETriple c Q f e J x Qv)
    (hb : ∀ v t m, Qv v t m → ∃ b, boolVal v x.typeof m = some b ∧
      (b = true → I t m) ∧ (b = false → Qn t m)) :
    Triple c Q f e I (.Sdowhile x s) Qn Qb Qc := by
  intro k N hk hC
  refine wpA_loop (mkS := fun m => .State f (.Sdowhile x s) k e m) fun n hn ih t m hI => ?_
  have htest : ∀ t m, J t m → WpA c Q n t (.ExprState f x (.Kdowhile2 x s k) e m) :=
    hE (.Kdowhile2 x s k) n fun v t m hq => by
      obtain ⟨b, hbv, hb1, hb2⟩ := hb v t m hq
      cases b
      · exact wpA_det (det_val_dowhile_false hbv) ((hC.normal t m (hb2 rfl)).mono (by omega))
      · exact wpA_det (det_val_dowhile_true hbv) (ih t m (hb1 rfl))
  refine wpA_det_later det_dowhile (hbody (.Kdowhile1 x s k) n hk ⟨fun t m hJ => ?_,
    fun t m hq => ?_, fun t m hJ => ?_⟩ t m hI)
  · exact wpA_det det_skip_dowhile (htest t m hJ)
  · exact wpA_det det_break_dowhile ((hC.normal t m hq).mono (by omega))
  · exact wpA_det det_continue_dowhile (htest t m hJ)

/-- **The loop of `for (; x; a3) s`** with the invariant `I` at the loop head, `J` after the
body (and before the increment `a3`). -/
theorem triple_for_loop {a3 : Statement} {Qv : Val → Trace → Mem → Prop}
    {Pb : Trace → Mem → Prop} (hE : ETriple c Q f e I x Qv)
    (hb : ∀ v t m, Qv v t m → ∃ b, boolVal v x.typeof m = some b ∧
      (b = true → Pb t m) ∧ (b = false → Qn t m))
    (hbody : Triple c Q f e Pb s J Qn J)
    (hincr : Triple c Q f e J a3 I (fun _ _ => False) (fun _ _ => False)) :
    Triple c Q f e I (.Sfor .Sskip x a3 s) Qn Qb Qc := by
  intro k N hk hC
  refine wpA_loop (mkS := fun m => .State f (.Sfor .Sskip x a3 s) k e m) fun n hn ih t m hI => ?_
  have hinc : ∀ t m, J t m → WpA c Q n t (.State f a3 (.Kfor4 x a3 s k) e m) :=
    hincr (.Kfor4 x a3 s k) n hk ⟨fun t m hI' => wpA_det det_skip_for4 (ih t m hI'),
      fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  refine wpA_det_later det_for (hE (.Kfor2 x a3 s k) n (fun v t m hq => ?_) t m hI)
  obtain ⟨b, hbv, hb1, hb2⟩ := hb v t m hq
  cases b
  · exact wpA_det (det_val_for_false hbv) ((hC.normal t m (hb2 rfl)).mono (by omega))
  · refine wpA_det (det_val_for_true hbv) (hbody (.Kfor3 x a3 s k) n hk ⟨fun t m hJ => ?_,
      fun t m hq => ?_, fun t m hJ => ?_⟩ t m (hb1 rfl))
    · exact wpA_det det_skip_for3 (hinc t m hJ)
    · exact wpA_det det_break_for3 ((hC.normal t m hq).mono (by omega))
    · exact wpA_det det_continue_for3 (hinc t m hJ)

/-- **`for (a1; x; a3) s`**: the initialisation, then the loop. -/
theorem triple_for {P : Trace → Mem → Prop} {a1 a3 : Statement} (ha1 : a1 ≠ .Sskip)
    (hinit : Triple c Q f e P a1 I (fun _ _ => False) (fun _ _ => False))
    (hloop : Triple c Q f e I (.Sfor .Sskip x a3 s) Qn Qb Qc) :
    Triple c Q f e P (.Sfor a1 x a3 s) Qn Qb Qc := by
  intro k N hk hC t m hp
  exact wpA_det (det_for_start ha1) (hinit (.Kseq (.Sfor .Sskip x a3 s) k) N hk
    ⟨fun t m hI => wpA_det det_skip_seq (hloop k N hk hC t m hI), fun _ _ h => h.elim,
      fun _ _ h => h.elim⟩ t m hp)

end

end WP
end CsemDirect
end SafeCompCert
