/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.WP.Triple

/-!
# `goto` by label invariants (M4b item 5)

A body with `goto` statements is proved with one invariant per label, `G : Label → Trace →
Mem → Prop`, and an induction on the index (`wp_ind` in the strong form `labels_ok`).

* `LabelsOK c Q f e G N`: entering the statement that follows the label `lbl` (with the
  continuation computed by `findLabel lbl f.fnBody Kstop`, the target of every `goto lbl` of the
  body) from a state of `G lbl` is safe at index `N`; `LabelsBelow G N`: at every index `< N`.
* `TripleG c Q f e G P s Qn Qb Qc`: the statement triple of `WP/Triple.lean` under the
  hypothesis `LabelsBelow G N` (a `goto` is a step, so the label invariants are needed one index
  lower). Rules: `tripleG_of` (a `Triple` without `goto` lifts), consequence, `tripleG_seq`,
  `tripleG_if`, `tripleG_label`, `tripleG_goto`, `tripleG_while`, `tripleG_dowhile`,
  `tripleG_for_loop`, `tripleG_for`, `tripleG_pure`; `switch`: `WP/Switch.lean`.
* `labels_ok`: if the code after each label, from its invariant, is safe at index `N` assuming
  the label invariants below `N`, the label invariants hold at every index. The obligation of a
  label is a judgement at the concrete continuation computed by `findLabel`; it is assembled
  from triples with the continuation builders `conts_seqG`, `conts_while2G`,
  `conts_dowhile1G`, `conts_for3G`, `conts_for4G` (the continuations `findLabel` creates for
  sequences and loop bodies).
* `tripleG_run`: a body from its `TripleG` and the label invariants.

Forward `goto`s (to a cleanup label after the jump sites) need no induction in substance: their
label obligation does not use the hypothesis. Backward `goto`s (a loop written with labels) use
it exactly once per iteration, like the loop rules.
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert LocalStore

section
variable (c : Ctx) (Q : Trace → Val → Mem → Prop) (f : Function) (e : CEnv)

/-- The label invariants are safe at index `N`. -/
def LabelsOK (G : Label → Trace → Mem → Prop) (N : Nat) : Prop :=
  ∀ lbl s' k', findLabel lbl f.fnBody .Kstop = some (s', k') →
    ∀ t m, G lbl t m → WpA c Q N t (.State f s' k' e m)

/-- The label invariants are safe at every index below `N`. -/
def LabelsBelow (G : Label → Trace → Mem → Prop) (N : Nat) : Prop :=
  ∀ n, n < N → LabelsOK c Q f e G n

/-- **Statement triple with label invariants** (`Triple` under `LabelsBelow G N`). -/
def TripleG (G : Label → Trace → Mem → Prop) (P : Trace → Mem → Prop) (s : Statement)
    (Qn Qb Qc : Trace → Mem → Prop) : Prop :=
  ∀ (k : Cont) (N : Nat), callCont k = .Kstop → LabelsBelow c Q f e G N →
    Conts c Q f e k N Qn Qb Qc → ∀ t m, P t m → WpA c Q N t (.State f s k e m)

end

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {f : Function} {e : CEnv}
  {G : Label → Trace → Mem → Prop}

theorem LabelsBelow.mono {N N' : Nat} (h : LabelsBelow c Q f e G N) (hN : N' ≤ N) :
    LabelsBelow c Q f e G N' := fun n hn => h n (by omega)

/-! ## The label invariants at every index -/

/-- **Label invariants by induction on the index**: each label's code, from its invariant, is
safe at `N` when the invariants are safe below `N`. -/
theorem labels_ok
    (h : ∀ lbl s' k', findLabel lbl f.fnBody .Kstop = some (s', k') → ∀ N,
      LabelsBelow c Q f e G N → ∀ t m, G lbl t m → WpA c Q N t (.State f s' k' e m)) :
    ∀ N, LabelsOK c Q f e G N := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih => exact fun lbl s' k' hl => h lbl s' k' hl N ih

/-- **Running a body** from its `TripleG` and the label invariants. -/
theorem tripleG_run {P Qn Qb Qc : Trace → Mem → Prop} {s : Statement} {k : Cont} {n : Nat}
    {t : Trace} {m : Mem} (h : TripleG c Q f e G P s Qn Qb Qc)
    (hG : ∀ N, LabelsOK c Q f e G N) (hk : callCont k = .Kstop)
    (hc : Conts c Q f e k n Qn Qb Qc) (hP : P t m) : Wp c Q n t (.State f s k e m) :=
  (h k n hk (fun j _ => hG j) hc t m hP).wp

/-! ## Rules -/

section
variable {P P' Qn Qb Qc Qn' Qb' Qc' : Trace → Mem → Prop} {s s1 s2 : Statement}

/-- A triple without `goto` lifts. -/
theorem tripleG_of (h : Triple c Q f e P s Qn Qb Qc) : TripleG c Q f e G P s Qn Qb Qc :=
  fun k N hk _ hC t m hp => h k N hk hC t m hp

theorem tripleG_conseq (h : TripleG c Q f e G P' s Qn' Qb' Qc') (hP : ∀ t m, P t m → P' t m)
    (hn : ∀ t m, Qn' t m → Qn t m) (hb : ∀ t m, Qb' t m → Qb t m)
    (hc : ∀ t m, Qc' t m → Qc t m) : TripleG c Q f e G P s Qn Qb Qc :=
  fun k N hk hL hC t m hp => h k N hk hL ⟨fun t m hq => hC.normal t m (hn t m hq),
    fun t m hq => hC.brk t m (hb t m hq), fun t m hq => hC.cont t m (hc t m hq)⟩ t m (hP t m hp)

theorem tripleG_pre (h : TripleG c Q f e G P' s Qn Qb Qc) (hP : ∀ t m, P t m → P' t m) :
    TripleG c Q f e G P s Qn Qb Qc :=
  tripleG_conseq h hP (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)

theorem tripleG_exists {X : Sort u} {P : X → Trace → Mem → Prop}
    (h : ∀ x, TripleG c Q f e G (P x) s Qn Qb Qc) :
    TripleG c Q f e G (fun t m => ∃ x, P x t m) s Qn Qb Qc :=
  fun k N hk hL hC t m ⟨x, hp⟩ => h x k N hk hL hC t m hp

/-- A pure fact of the precondition. -/
theorem tripleG_pure {F : Prop} (h : F → TripleG c Q f e G P s Qn Qb Qc) :
    TripleG c Q f e G (fun t m => F ∧ P t m) s Qn Qb Qc :=
  fun k N hk hL hC t m ⟨hF, hp⟩ => h hF k N hk hL hC t m hp

/-- The continuation `Kseq s2 k` (after `s1` in `s1; s2`). -/
theorem conts_seqG {k : Cont} {N : Nat} {R : Trace → Mem → Prop}
    (h2 : TripleG c Q f e G R s2 Qn Qb Qc) (hk : callCont k = .Kstop)
    (hL : LabelsBelow c Q f e G N) (hC : Conts c Q f e k N Qn Qb Qc) :
    Conts c Q f e (.Kseq s2 k) N R Qb Qc :=
  ⟨fun t m hr => wpA_det det_skip_seq (h2 k N hk hL hC t m hr),
    fun t m hq => wpA_det det_break_seq (hC.brk t m hq),
    fun t m hq => wpA_det det_continue_seq (hC.cont t m hq)⟩

/-- **Sequence.** -/
theorem tripleG_seq {R : Trace → Mem → Prop} (h1 : TripleG c Q f e G P s1 R Qb Qc)
    (h2 : TripleG c Q f e G R s2 Qn Qb Qc) : TripleG c Q f e G P (.Ssequence s1 s2) Qn Qb Qc :=
  fun k N hk hL hC t m hp =>
    wpA_det det_seq (h1 (.Kseq s2 k) N hk hL (conts_seqG h2 hk hL hC) t m hp)

theorem tripleG_label {lbl : Label} (h : TripleG c Q f e G P s Qn Qb Qc) :
    TripleG c Q f e G P (.Slabel lbl s) Qn Qb Qc :=
  fun k N hk hL hC t m hp => wpA_det det_label (h k N hk hL hC t m hp)

/-- **`goto lbl`** from the invariant of `lbl` (the label must exist in the body). -/
theorem tripleG_goto {lbl : Label}
    (hl : ∃ s' k', findLabel lbl f.fnBody .Kstop = some (s', k')) :
    TripleG c Q f e G (G lbl) (.Sgoto lbl) Qn Qb Qc := by
  intro k N hk hL _ t m hp
  obtain ⟨s', k', hfl⟩ := hl
  cases N with
  | zero => exact wpA_zero
  | succ N =>
    exact wpA_det_later (det_goto (by rw [hk]; exact hfl))
      (hL N (Nat.lt_succ_self _) lbl s' k' hfl t m hp)

end

section
variable {P Qn Qb Qc : Trace → Mem → Prop} {a : Expr} {s1 s2 : Statement}

/-- **Conditional.** -/
theorem tripleG_if {Qv : Val → Trace → Mem → Prop} {P1 P2 : Trace → Mem → Prop}
    (hE : ETriple c Q f e P a Qv)
    (hb : ∀ v t m, Qv v t m → ∃ b, boolVal v a.typeof m = some b ∧
      (b = true → P1 t m) ∧ (b = false → P2 t m))
    (h1 : TripleG c Q f e G P1 s1 Qn Qb Qc) (h2 : TripleG c Q f e G P2 s2 Qn Qb Qc) :
    TripleG c Q f e G P (.Sifthenelse a s1 s2) Qn Qb Qc := by
  intro k N hk hL hC t m hp
  refine wpA_det det_if (hE (.Kifthenelse s1 s2 k) N (fun v t m hq => ?_) t m hp)
  obtain ⟨b, hbv, hb1, hb2⟩ := hb v t m hq
  refine wpA_det (det_val_if hbv) ?_
  cases b
  · exact h2 k N hk hL hC t m (hb2 rfl)
  · exact h1 k N hk hL hC t m (hb1 rfl)

end

/-! ## Loops -/

section
variable {I J Qn Qb Qc : Trace → Mem → Prop} {x : Expr} {s : Statement}

/-- **`while (x) s`** with the invariant `I` at the loop head. -/
theorem tripleG_while {Qv : Val → Trace → Mem → Prop} {Pb : Trace → Mem → Prop}
    (hE : ETriple c Q f e I x Qv)
    (hb : ∀ v t m, Qv v t m → ∃ b, boolVal v x.typeof m = some b ∧
      (b = true → Pb t m) ∧ (b = false → Qn t m))
    (hbody : TripleG c Q f e G Pb s I Qn I) : TripleG c Q f e G I (.Swhile x s) Qn Qb Qc := by
  intro k N hk hL hC
  refine wpA_loop (mkS := fun m => .State f (.Swhile x s) k e m) fun n hn ih t m hI => ?_
  refine wpA_det_later det_while (hE (.Kwhile1 x s k) n (fun v t m hq => ?_) t m hI)
  obtain ⟨b, hbv, hb1, hb2⟩ := hb v t m hq
  cases b
  · exact wpA_det (det_val_while_false hbv) ((hC.normal t m (hb2 rfl)).mono (by omega))
  · refine wpA_det (det_val_while_true hbv) (hbody (.Kwhile2 x s k) n hk (hL.mono (by omega))
      ⟨fun t m hI' => ?_, fun t m hq => ?_, fun t m hI' => ?_⟩ t m (hb1 rfl))
    · exact wpA_det det_skip_while (ih t m hI')
    · exact wpA_det det_break_while ((hC.normal t m hq).mono (by omega))
    · exact wpA_det det_continue_while (ih t m hI')

/-- The continuation `Kwhile2 x s k` (after the body of `while (x) s`), from the loop. -/
theorem conts_while2G {k : Cont} {N : Nat} (hloop : TripleG c Q f e G I (.Swhile x s) Qn Qb Qc)
    (hk : callCont k = .Kstop) (hL : LabelsBelow c Q f e G N) (hC : Conts c Q f e k N Qn Qb Qc) :
    Conts c Q f e (.Kwhile2 x s k) N I Qn I :=
  ⟨fun t m hI => wpA_det det_skip_while (hloop k N hk hL hC t m hI),
    fun t m hq => wpA_det det_break_while (hC.normal t m hq),
    fun t m hI => wpA_det det_continue_while (hloop k N hk hL hC t m hI)⟩

/-- **`do s while (x)`** with the invariant `I` at the loop head (`J` after the body). -/
theorem tripleG_dowhile {Qv : Val → Trace → Mem → Prop} (hbody : TripleG c Q f e G I s J Qn J)
    (hE : ETriple c Q f e J x Qv)
    (hb : ∀ v t m, Qv v t m → ∃ b, boolVal v x.typeof m = some b ∧
      (b = true → I t m) ∧ (b = false → Qn t m)) :
    TripleG c Q f e G I (.Sdowhile x s) Qn Qb Qc := by
  intro k N hk hL hC
  refine wpA_loop (mkS := fun m => .State f (.Sdowhile x s) k e m) fun n hn ih t m hI => ?_
  have htest : ∀ t m, J t m → WpA c Q n t (.ExprState f x (.Kdowhile2 x s k) e m) :=
    hE (.Kdowhile2 x s k) n fun v t m hq => by
      obtain ⟨b, hbv, hb1, hb2⟩ := hb v t m hq
      cases b
      · exact wpA_det (det_val_dowhile_false hbv) ((hC.normal t m (hb2 rfl)).mono (by omega))
      · exact wpA_det (det_val_dowhile_true hbv) (ih t m (hb1 rfl))
  refine wpA_det_later det_dowhile (hbody (.Kdowhile1 x s k) n hk (hL.mono (by omega))
    ⟨fun t m hJ => ?_, fun t m hq => ?_, fun t m hJ => ?_⟩ t m hI)
  · exact wpA_det det_skip_dowhile (htest t m hJ)
  · exact wpA_det det_break_dowhile ((hC.normal t m hq).mono (by omega))
  · exact wpA_det det_continue_dowhile (htest t m hJ)

/-- The continuation `Kdowhile1 x s k` (after the body of `do s while (x)`), from the loop and
its test. -/
theorem conts_dowhile1G {k : Cont} {N : Nat} {Qv : Val → Trace → Mem → Prop}
    (hloop : TripleG c Q f e G I (.Sdowhile x s) Qn Qb Qc) (hE : ETriple c Q f e J x Qv)
    (hb : ∀ v t m, Qv v t m → ∃ b, boolVal v x.typeof m = some b ∧
      (b = true → I t m) ∧ (b = false → Qn t m))
    (hk : callCont k = .Kstop) (hL : LabelsBelow c Q f e G N) (hC : Conts c Q f e k N Qn Qb Qc) :
    Conts c Q f e (.Kdowhile1 x s k) N J Qn J := by
  have htest : ∀ t m, J t m → WpA c Q N t (.ExprState f x (.Kdowhile2 x s k) e m) :=
    hE (.Kdowhile2 x s k) N fun v t m hq => by
      obtain ⟨b, hbv, hb1, hb2⟩ := hb v t m hq
      cases b
      · exact wpA_det (det_val_dowhile_false hbv) (hC.normal t m (hb2 rfl))
      · exact wpA_det (det_val_dowhile_true hbv) (hloop k N hk hL hC t m (hb1 rfl))
  exact ⟨fun t m hJ => wpA_det det_skip_dowhile (htest t m hJ),
    fun t m hq => wpA_det det_break_dowhile (hC.normal t m hq),
    fun t m hJ => wpA_det det_continue_dowhile (htest t m hJ)⟩

/-- **The loop of `for (; x; a3) s`** with the invariant `I` at the loop head, `J` after the
body. -/
theorem tripleG_for_loop {a3 : Statement} {Qv : Val → Trace → Mem → Prop}
    {Pb : Trace → Mem → Prop} (hE : ETriple c Q f e I x Qv)
    (hb : ∀ v t m, Qv v t m → ∃ b, boolVal v x.typeof m = some b ∧
      (b = true → Pb t m) ∧ (b = false → Qn t m))
    (hbody : TripleG c Q f e G Pb s J Qn J)
    (hincr : TripleG c Q f e G J a3 I (fun _ _ => False) (fun _ _ => False)) :
    TripleG c Q f e G I (.Sfor .Sskip x a3 s) Qn Qb Qc := by
  intro k N hk hL hC
  refine wpA_loop (mkS := fun m => .State f (.Sfor .Sskip x a3 s) k e m) fun n hn ih t m hI => ?_
  have hinc : ∀ t m, J t m → WpA c Q n t (.State f a3 (.Kfor4 x a3 s k) e m) :=
    hincr (.Kfor4 x a3 s k) n hk (hL.mono (by omega))
      ⟨fun t m hI' => wpA_det det_skip_for4 (ih t m hI'), fun _ _ h => h.elim,
        fun _ _ h => h.elim⟩
  refine wpA_det_later det_for (hE (.Kfor2 x a3 s k) n (fun v t m hq => ?_) t m hI)
  obtain ⟨b, hbv, hb1, hb2⟩ := hb v t m hq
  cases b
  · exact wpA_det (det_val_for_false hbv) ((hC.normal t m (hb2 rfl)).mono (by omega))
  · refine wpA_det (det_val_for_true hbv) (hbody (.Kfor3 x a3 s k) n hk (hL.mono (by omega))
      ⟨fun t m hJ => ?_, fun t m hq => ?_, fun t m hJ => ?_⟩ t m (hb1 rfl))
    · exact wpA_det det_skip_for3 (hinc t m hJ)
    · exact wpA_det det_break_for3 ((hC.normal t m hq).mono (by omega))
    · exact wpA_det det_continue_for3 (hinc t m hJ)

/-- The continuation `Kfor4 x a3 s k` (after the increment), from the loop. -/
theorem conts_for4G {a3 : Statement} {k : Cont} {N : Nat}
    (hloop : TripleG c Q f e G I (.Sfor .Sskip x a3 s) Qn Qb Qc) (hk : callCont k = .Kstop)
    (hL : LabelsBelow c Q f e G N) (hC : Conts c Q f e k N Qn Qb Qc) :
    Conts c Q f e (.Kfor4 x a3 s k) N I (fun _ _ => False) (fun _ _ => False) :=
  ⟨fun t m hI => wpA_det det_skip_for4 (hloop k N hk hL hC t m hI), fun _ _ h => h.elim,
    fun _ _ h => h.elim⟩

/-- The continuation `Kfor3 x a3 s k` (after the body), from the loop and the increment. -/
theorem conts_for3G {a3 : Statement} {k : Cont} {N : Nat}
    (hloop : TripleG c Q f e G I (.Sfor .Sskip x a3 s) Qn Qb Qc)
    (hincr : TripleG c Q f e G J a3 I (fun _ _ => False) (fun _ _ => False))
    (hk : callCont k = .Kstop) (hL : LabelsBelow c Q f e G N) (hC : Conts c Q f e k N Qn Qb Qc) :
    Conts c Q f e (.Kfor3 x a3 s k) N J Qn J := by
  have hinc : ∀ t m, J t m → WpA c Q N t (.State f a3 (.Kfor4 x a3 s k) e m) :=
    hincr (.Kfor4 x a3 s k) N hk hL (conts_for4G hloop hk hL hC)
  exact ⟨fun t m hJ => wpA_det det_skip_for3 (hinc t m hJ),
    fun t m hq => wpA_det det_break_for3 (hC.normal t m hq),
    fun t m hJ => wpA_det det_continue_for3 (hinc t m hJ)⟩

/-- **`for (a1; x; a3) s`**: the initialisation, then the loop. -/
theorem tripleG_for {P : Trace → Mem → Prop} {a1 a3 : Statement} (ha1 : a1 ≠ .Sskip)
    (hinit : TripleG c Q f e G P a1 I (fun _ _ => False) (fun _ _ => False))
    (hloop : TripleG c Q f e G I (.Sfor .Sskip x a3 s) Qn Qb Qc) :
    TripleG c Q f e G P (.Sfor a1 x a3 s) Qn Qb Qc := by
  intro k N hk hL hC t m hp
  exact wpA_det (det_for_start ha1) (hinit (.Kseq (.Sfor .Sskip x a3 s) k) N hk hL
    ⟨fun t m hI => wpA_det det_skip_seq (hloop k N hk hL hC t m hI), fun _ _ h => h.elim,
      fun _ _ h => h.elim⟩ t m hp)

end

end WP
end CsemDirect
end SafeCompCert
