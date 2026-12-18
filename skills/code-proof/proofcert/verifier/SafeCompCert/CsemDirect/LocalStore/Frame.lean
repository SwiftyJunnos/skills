/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.LocalStore.Step

/-!
# Local store: the payoff lemmas for a WP

In a state satisfying the invariant, the promotable locals of the current frame behave as a
ghost store `x ↦ v` (`ghost`):

* `read_promoted`: reading `x` (`Evalof (Evar x ty) ty`) evaluates exactly to the ghost value
  `Mem.load chunk m b 0` of its block;
* `assign_promoted`: a write to `x` is the store of the value into its block and nothing else
  (no event); every other promotable local, of this frame or of a frame below, keeps its
  contents (`assign_promoted_frame`);
* `assign_other_unchanged`: a write through any other simple l-value (a pointer dereference,
  a field, a global, an address-taken local) leaves every protected block unchanged;
* `builtin_unchanged`: an external call inside an expression leaves every protected block
  unchanged;
* `callee_unchanged`: a callee run, from the call state to the first return to the caller
  (`RunAbove`), leaves the promotable locals of the caller and of every frame below unchanged
  (the callee's own allocations and `Mem.free_list` at its return included);
  `star_split_above`: every run from a call state either stays in the callee or passes through
  its first return to the caller.
-/

namespace SafeCompCert
namespace CsemDirect
namespace LocalStore

open CompCert
open Cstrategy

section Payoff

variable {ge : CGenv} {f : Function} {e : CEnv} {k : Cont} {m : Mem} {lo : Block}

/-- The access chunk of a promotable type. -/
theorem promoted_chunk (h : FrameInv ge f e k m lo) {x : Ident} {b : Block} {ty : CType}
    (hp : isPromotable f x = true) (hx : e.get x = some (b, ty)) :
    ∃ chunk, accessMode ty = .By_value chunk ∧ typeIsVolatile ty = false :=
  promotableType_byValue (h.frame.ty x b ty hp hx)

/-- The ghost value of the promotable local `x` (block `b`, access chunk `chunk`). -/
def ghost (m : Mem) (chunk : MemoryChunk) (b : Block) : Option Val := Mem.load chunk m b 0

/-- **Read**: `x` evaluates to its ghost value. -/
theorem read_promoted {x : Ident} {b : Block} {ty : CType}
    {chunk : MemoryChunk} (hx : e.get x = some (b, ty))
    (hm : accessMode ty = .By_value chunk) (hvol : typeIsVolatile ty = false) (v : Val) :
    EvalSimpleRvalue ge e m (.Evalof (.Evar x ty) ty) v ↔ ghost m chunk b = some v := by
  constructor
  · intro hev
    cases hev with
    | esr_rvalof b' ofs bf l ty' v hl _ _ hd =>
        cases hl with
        | esl_var_local _ _ _ hx' =>
            rw [hx] at hx'; cases hx'
            cases hd with
            | deref_loc_value chunk' _ hm' _ hl =>
                rw [hm] at hm'; cases hm'; exact hl
            | deref_loc_volatile _ _ _ _ hv' => rw [hvol] at hv'; cases hv'
            | deref_loc_reference hm' => rw [hm] at hm'; cases hm'
            | deref_loc_copy hm' => rw [hm] at hm'; cases hm'
        | esl_var_global _ _ _ hnone => rw [hx] at hnone; cases hnone
  · intro hl
    exact .esr_rvalof b Ptrofs.zero .Full (.Evar x ty) ty v (.esl_var_local x ty b hx) rfl hvol
      (.deref_loc_value chunk v hm hvol hl)

/-- **Write**: an assignment to `x` stores the value in its block, without event. -/
theorem assign_promoted {b : Block} {ty : CType} {chunk : MemoryChunk}
    (hm : accessMode ty = .By_value chunk) (hvol : typeIsVolatile ty = false)
    {v : Val} {t : Trace} {m' : Mem} {v' : Val}
    (ha : AssignLoc ge ty m b Ptrofs.zero .Full v t m' v') :
    t = E0 ∧ v' = v ∧ Mem.store chunk m b 0 v = some m' := by
  cases ha with
  | assign_loc_value _ chunk' _ hm' _ hs => rw [hm] at hm'; cases hm'; exact ⟨rfl, rfl, hs⟩
  | assign_loc_volatile _ _ _ _ _ hv' => rw [hvol] at hv'; cases hv'
  | assign_loc_copy _ _ _ _ hm' => rw [hm] at hm'; cases hm'

/-- The blocks of two distinct promotable locals of the frame are distinct. -/
theorem promoted_ne (h : FrameInv ge f e k m lo) {x y : Ident} {b b' : Block} {ty ty' : CType}
    (hp : isPromotable f x = true) (hx : e.get x = some (b, ty))
    (hy : e.get y = some (b', ty')) (hne : y ≠ x) : b' ≠ b := by
  intro hb; subst hb; exact hne (h.frame.inj x y b' ty ty' hp hx hy)

/-- A write to `x` keeps the other promotable locals of the frame and of the frames below. -/
theorem assign_promoted_frame (h : FrameInv ge f e k m lo) {b : Block} {ty : CType}
    {v : Val} {t : Trace} {m' : Mem} {v' : Val}
    (ha : AssignLoc ge ty m b Ptrofs.zero .Full v t m' v')
    (hv : ValOk (protS f e k) m.nextblock v) :
    Mem.UnchangedOn (fun b' _ => protS f e k b' ∧ b' ≠ b) m m' := by
  obtain ⟨_, _, _, _, hu⟩ := assignLoc_ok h.wf h.mem ha hv
  exact hu (fun b' => protS f e k b' ∧ b' ≠ b) fun hb => hb.2 rfl

/-- **Store through anything else**: a write through a simple l-value that is not a
promotable local of the frame leaves every protected block unchanged. -/
theorem assign_other_unchanged (h : FrameInv ge f e k m lo) {l : Expr} {b : Block}
    {ofs : Ptrofs} {bf : Bitfield} (hl : EvalSimpleLvalue ge e m l b ofs bf)
    (hok : ExprOk (isPromotable f) (protS f e k) m.nextblock l)
    (hnot : ∀ x ty, l = .Evar x ty → isPromotable f x = false)
    {ty : CType} {v : Val} {t : Trace} {m' : Mem} {v' : Val}
    (ha : AssignLoc ge ty m b ofs bf v t m' v')
    (hv : ValOk (protS f e k) m.nextblock v) :
    Mem.UnchangedOn (fun b' _ => protS f e k b') m m' := by
  obtain ⟨_, _, _, _, hu⟩ := assignLoc_ok h.wf h.mem ha hv
  apply hu
  rcases lvalue_cases h hl hok with hc | ⟨x, ty', rfl, hp, _, _, _⟩
  · exact hc.2
  · rw [hnot x ty' rfl] at hp; cases hp

/-- **External calls in expressions** leave every protected block unchanged. -/
theorem builtin_unchanged {S : ExtSpec} (hS : ExtHides S) (h : FrameInv ge f e k m lo)
    {ef : ExternalFunction} {vargs : List Val} {t : Trace} {vres : Val} {m' : Mem}
    (hcall : externalCall S ef ge vargs m t vres m')
    (hargs : ValsOk (protS f e k) m.nextblock vargs) :
    Mem.UnchangedOn (fun b _ => protS f e k b) m m' :=
  (externalCall_hides hS ef (protS f e k) _ vargs m t vres m' hcall h.wf h.mem hargs
    (fun _ hb => h.prot_lt hb) (fun _ _ hb => h.symb hb)).2.2.2

end Payoff

/-! ## Callee runs -/

/-- `k₀` is a tail of `k`. -/
inductive ContTail (k₀ : Cont) : Cont → Prop where
  | refl : ContTail k₀ k₀
  | kdo {k} : ContTail k₀ k → ContTail k₀ (.Kdo k)
  | kseq {s k} : ContTail k₀ k → ContTail k₀ (.Kseq s k)
  | kif {s₁ s₂ k} : ContTail k₀ k → ContTail k₀ (.Kifthenelse s₁ s₂ k)
  | kwhile1 {r s k} : ContTail k₀ k → ContTail k₀ (.Kwhile1 r s k)
  | kwhile2 {r s k} : ContTail k₀ k → ContTail k₀ (.Kwhile2 r s k)
  | kdowhile1 {r s k} : ContTail k₀ k → ContTail k₀ (.Kdowhile1 r s k)
  | kdowhile2 {r s k} : ContTail k₀ k → ContTail k₀ (.Kdowhile2 r s k)
  | kfor2 {r s₃ s k} : ContTail k₀ k → ContTail k₀ (.Kfor2 r s₃ s k)
  | kfor3 {r s₃ s k} : ContTail k₀ k → ContTail k₀ (.Kfor3 r s₃ s k)
  | kfor4 {r s₃ s k} : ContTail k₀ k → ContTail k₀ (.Kfor4 r s₃ s k)
  | kswitch1 {ls k} : ContTail k₀ k → ContTail k₀ (.Kswitch1 ls k)
  | kswitch2 {k} : ContTail k₀ k → ContTail k₀ (.Kswitch2 k)
  | kreturn {k} : ContTail k₀ k → ContTail k₀ (.Kreturn k)
  | kcall {f e C ty k} : ContTail k₀ k → ContTail k₀ (.Kcall f e C ty k)

theorem ContTail.protK {k₀ k : Cont} (h : ContTail k₀ k) {b : Block} (hb : protK k₀ b) :
    LocalStore.protK k b := by
  induction h with
  | refl => exact hb
  | kcall _ ih => exact .inr ih
  | _ _ ih => exact ih

theorem ContTail.trans {k₀ k₁ k₂ : Cont} (h₁ : ContTail k₀ k₁) (h₂ : ContTail k₁ k₂) :
    ContTail k₀ k₂ := by
  induction h₂ with
  | refl => exact h₁
  | kdo _ ih => exact .kdo ih
  | kseq _ ih => exact .kseq ih
  | kif _ ih => exact .kif ih
  | kwhile1 _ ih => exact .kwhile1 ih
  | kwhile2 _ ih => exact .kwhile2 ih
  | kdowhile1 _ ih => exact .kdowhile1 ih
  | kdowhile2 _ ih => exact .kdowhile2 ih
  | kfor2 _ ih => exact .kfor2 ih
  | kfor3 _ ih => exact .kfor3 ih
  | kfor4 _ ih => exact .kfor4 ih
  | kswitch1 _ ih => exact .kswitch1 ih
  | kswitch2 _ ih => exact .kswitch2 ih
  | kreturn _ ih => exact .kreturn ih
  | kcall _ ih => exact .kcall ih

theorem contTail_callCont {k₀ : Cont} (h₀ : isCallCont k₀ = true) :
    ∀ {k : Cont}, ContTail k₀ k → ContTail k₀ (callCont k) := by
  intro k h
  induction h with
  | refl => cases k₀ <;> simp_all [isCallCont, callCont] <;> exact .refl
  | kdo h _ => exact h
  | kcall h _ => exact .kcall h
  | kseq _ ih | kif _ ih | kwhile1 _ ih | kwhile2 _ ih | kdowhile1 _ ih | kdowhile2 _ ih
  | kfor2 _ ih | kfor3 _ ih | kfor4 _ ih | kswitch1 _ ih | kswitch2 _ ih | kreturn _ ih =>
      exact ih

mutual
theorem findLabel_tail (lbl : Label) : ∀ (s : Statement) (k : Cont) {s' : Statement} {k' : Cont},
    findLabel lbl s k = some (s', k') → ContTail k k'
  | .Ssequence s₁ s₂, k, s', k', h => by
      simp only [findLabel] at h
      split at h
      · rename_i sk h₁; cases h
        exact ContTail.trans (.kseq .refl) (findLabel_tail lbl s₁ _ h₁)
      · exact findLabel_tail lbl s₂ k h
  | .Sifthenelse _ s₁ s₂, k, s', k', h => by
      simp only [findLabel] at h
      split at h
      · rename_i sk h₁; cases h; exact findLabel_tail lbl s₁ k h₁
      · exact findLabel_tail lbl s₂ k h
  | .Swhile a s₁, k, s', k', h => by
      simp only [findLabel] at h
      exact ContTail.trans (.kwhile2 .refl) (findLabel_tail lbl s₁ _ h)
  | .Sdowhile a s₁, k, s', k', h => by
      simp only [findLabel] at h
      exact ContTail.trans (.kdowhile1 .refl) (findLabel_tail lbl s₁ _ h)
  | .Sfor a₁ a₂ a₃ s₁, k, s', k', h => by
      simp only [findLabel] at h
      split at h
      · rename_i sk h₁; cases h
        exact ContTail.trans (.kseq .refl) (findLabel_tail lbl a₁ _ h₁)
      · split at h
        · rename_i sk h₁; cases h
          exact ContTail.trans (.kfor3 .refl) (findLabel_tail lbl s₁ _ h₁)
        · exact ContTail.trans (.kfor4 .refl) (findLabel_tail lbl a₃ _ h)
  | .Sswitch _ ls, k, s', k', h => by
      simp only [findLabel] at h
      exact ContTail.trans (.kswitch2 .refl) (findLabelLs_tail lbl ls _ h)
  | .Slabel l s₁, k, s', k', h => by
      simp only [findLabel] at h
      split at h
      · cases h; exact .refl
      · exact findLabel_tail lbl s₁ k h
  | .Sskip, _, _, _, h | .Sdo _, _, _, _, h | .Sbreak, _, _, _, h
  | .Scontinue, _, _, _, h | .Sreturn _, _, _, _, h | .Sgoto _, _, _, _, h => by
      simp [findLabel] at h
theorem findLabelLs_tail (lbl : Label) : ∀ (ls : LabeledStatements) (k : Cont) {s' : Statement}
    {k' : Cont}, findLabelLs lbl ls k = some (s', k') → ContTail k k'
  | .LSnil, _, _, _, h => by simp [findLabelLs] at h
  | .LScons _ s ls, k, s', k', h => by
      simp only [findLabelLs] at h
      split at h
      · rename_i sk h₁; cases h
        exact ContTail.trans (.kseq .refl) (findLabel_tail lbl s _ h₁)
      · exact findLabelLs_tail lbl ls k h
end

/-- The state is still running the callee of a call whose continuation is `k₀`. -/
def Above (k₀ : Cont) : CState → Prop
  | .State _ _ k _ _ | .ExprState _ _ k _ _ | .Callstate _ _ k _ => ContTail k₀ k
  | .Returnstate _ k _ => ContTail k₀ k ∧ k ≠ k₀
  | .Stuckstate => False

theorem Above.lowerProt {k₀ : Cont} : ∀ {s : CState}, Above k₀ s → ∀ b, protK k₀ b →
    LocalStore.lowerProt s b
  | .State _ _ _ _ _, h, _, hb | .ExprState _ _ _ _ _, h, _, hb
  | .Callstate _ _ _ _, h, _, hb => h.protK hb
  | .Returnstate _ _ _, h, _, hb => h.1.protK hb
  | .Stuckstate, h, _, _ => h.elim

section Above

variable {S : ExtSpec} {ge : CGenv} {k₀ : Cont}

private theorem ret_or {k : Cont} (h : ContTail k₀ k) (v : Val) (m : Mem) :
    Above k₀ (.Returnstate v k m) ∨ (∃ v' m', CState.Returnstate v k m = .Returnstate v' k₀ m') ∨
      CState.Returnstate v k m = .Stuckstate := by
  by_cases hk : k = k₀
  · subst hk; exact .inr (.inl ⟨v, m, rfl⟩)
  · exact .inl ⟨h, hk⟩

/-- A step of the callee stays in the callee, returns to the caller, or gets stuck. -/
theorem step_above (h₀ : isCallCont k₀ = true) {s s' : CState} {t : Trace}
    (hst : Cstrategy.Step S ge s t s') (ha : Above k₀ s) :
    Above k₀ s' ∨ (∃ v m, s' = .Returnstate v k₀ m) ∨ s' = .Stuckstate := by
  have nc : ∀ {k : Cont}, ContTail k₀ k → isCallCont k = false → k ≠ k₀ := by
    intro k _ hk he; subst he; rw [h₀] at hk; cases hk
  rcases hst with hst | hst
  · cases hst <;> first
      | exact .inr (.inr rfl)
      | exact .inl ha
      | exact .inl (.kcall ha)
  · cases hst with
    | step_do_1 => exact .inl (.kdo ha)
    | step_do_2 =>
        cases ha with
        | refl => exact absurd rfl (nc .refl rfl)
        | kdo h => exact .inl h
    | step_seq => exact .inl (.kseq ha)
    | step_skip_seq | step_continue_seq | step_break_seq =>
        cases ha with
        | refl => exact absurd rfl (nc .refl rfl)
        | kseq h => first | exact .inl h | exact .inl (.kseq h)
    | step_ifthenelse_1 => exact .inl (.kif ha)
    | step_ifthenelse_2 =>
        cases ha with
        | refl => exact absurd rfl (nc .refl rfl)
        | kif h => exact .inl h
    | step_while => exact .inl (.kwhile1 ha)
    | step_while_false | step_while_true =>
        cases ha with
        | refl => exact absurd rfl (nc .refl rfl)
        | kwhile1 h => first | exact .inl h | exact .inl (.kwhile2 h)
    | step_skip_or_continue_while | step_break_while =>
        cases ha with
        | refl => exact absurd rfl (nc .refl rfl)
        | kwhile2 h => exact .inl h
    | step_dowhile => exact .inl (.kdowhile1 ha)
    | step_skip_or_continue_dowhile =>
        cases ha with
        | refl => exact absurd rfl (nc .refl rfl)
        | kdowhile1 h => exact .inl (.kdowhile2 h)
    | step_break_dowhile =>
        cases ha with
        | refl => exact absurd rfl (nc .refl rfl)
        | kdowhile1 h => exact .inl h
    | step_dowhile_false | step_dowhile_true =>
        cases ha with
        | refl => exact absurd rfl (nc .refl rfl)
        | kdowhile2 h => exact .inl h
    | step_for_start => exact .inl (.kseq ha)
    | step_for => exact .inl (.kfor2 ha)
    | step_for_false | step_for_true =>
        cases ha with
        | refl => exact absurd rfl (nc .refl rfl)
        | kfor2 h => first | exact .inl h | exact .inl (.kfor3 h)
    | step_skip_or_continue_for3 | step_break_for3 =>
        cases ha with
        | refl => exact absurd rfl (nc .refl rfl)
        | kfor3 h => first | exact .inl h | exact .inl (.kfor4 h)
    | step_skip_for4 =>
        cases ha with
        | refl => exact absurd rfl (nc .refl rfl)
        | kfor4 h => exact .inl h
    | step_return_0 f k e m m' _ => exact ret_or (contTail_callCont h₀ ha) _ _
    | step_return_1 => exact .inl (.kreturn ha)
    | step_return_2 f v1 ty k e m v2 m' _ _ =>
        exact ret_or (contTail_callCont h₀ (k := .Kreturn k) ha) _ _
    | step_skip_call f k e m m' _ _ => exact ret_or ha _ _
    | step_switch => exact .inl (.kswitch1 ha)
    | step_expr_switch =>
        cases ha with
        | refl => exact absurd rfl (nc .refl rfl)
        | kswitch1 h => exact .inl (.kswitch2 h)
    | step_skip_break_switch | step_continue_switch =>
        cases ha with
        | refl => exact absurd rfl (nc .refl rfl)
        | kswitch2 h => exact .inl h
    | step_label => exact .inl ha
    | step_goto f lbl k e m s' k' hfind =>
        exact .inl ((contTail_callCont h₀ ha).trans (findLabel_tail lbl _ _ hfind))
    | step_internal_function => exact .inl ha
    | step_external_function ef targs tres cc vargs k m vres t m' _ => exact ret_or ha _ _
    | step_returnstate v f e C ty k m =>
        cases ha.1 with
        | refl => exact absurd rfl ha.2
        | kcall h => exact .inl h

/-- A run of the callee: every state but the last one is still in the callee. -/
inductive RunAbove (S : ExtSpec) (ge : CGenv) (k₀ : Cont) : CState → Trace → CState → Prop where
  | refl (s : CState) : RunAbove S ge k₀ s [] s
  | step {s s₁ s₂ : CState} {t₁ t₂ : Trace} : Above k₀ s → Cstrategy.Step S ge s t₁ s₁ →
      RunAbove S ge k₀ s₁ t₂ s₂ → RunAbove S ge k₀ s (t₁ ++ t₂) s₂

theorem RunAbove.star {s s' : CState} {t : Trace} (h : RunAbove S ge k₀ s t s') :
    Smallstep.Star (Cstrategy.Step S ge) s t s' := by
  induction h with
  | refl => exact .refl _
  | step _ hst _ ih => exact .step hst ih

/-- A callee run leaves the protected blocks of the caller and of the frames below
unchanged. -/
theorem runAbove_unchanged (hS : ExtHides S) (hge : GenvOk ge) {s s' : CState} {t : Trace}
    (h : RunAbove S ge k₀ s t s') (hinv : Inv ge s) :
    ∀ m m', memOf s = some m → memOf s' = some m' →
      Mem.UnchangedOn (fun b _ => protK k₀ b) m m' := by
  induction h with
  | refl => intro m m' h1 h2; rw [h1] at h2; cases h2; exact Mem.unchangedOn_refl _ _
  | @step s s₁ s₂ t₁ t₂ ha hst hrun ih =>
      intro m m' h1 h2
      obtain ⟨hinv₁, hu⟩ := step_ok hS hge hst hinv
      cases hm₁ : memOf s₁ with
      | none =>
          cases s₁ <;> simp [memOf] at hm₁
          cases hrun with
          | refl => simp [memOf] at h2
          | step ha' _ _ => exact ha'.elim
      | some m₁ =>
          exact Mem.unchangedOn_trans
            (Mem.unchangedOn_mono (hu m m₁ h1 hm₁) fun b _ hb _ => ha.lowerProt b hb)
            (ih hinv₁ m₁ m' hm₁ h2)

/-- **Callee frame**: from a call state to the first return to the caller, the promotable
locals of the caller and of every frame below keep their contents and permissions. -/
theorem callee_unchanged (hS : ExtHides S) (hge : GenvOk ge) {fd : CFundefC} {args : List Val}
    {m m' : Mem} {t : Trace} {v : Val}
    (hinv : Inv ge (.Callstate fd args k₀ m))
    (hrun : RunAbove S ge k₀ (.Callstate fd args k₀ m) t (.Returnstate v k₀ m')) :
    Mem.UnchangedOn (fun b _ => protK k₀ b) m m' :=
  runAbove_unchanged hS hge hrun hinv m m' rfl rfl

/-- Every run from a call state either stays in the callee or passes through the first return
to the caller. -/
theorem star_split_above (h₀ : isCallCont k₀ = true) {s s' : CState} {t : Trace}
    (hst : Smallstep.Star (Cstrategy.Step S ge) s t s') (ha : Above k₀ s) :
    RunAbove S ge k₀ s t s' ∨
      ∃ t₁ t₂ v m₁, RunAbove S ge k₀ s t₁ (.Returnstate v k₀ m₁) ∧
        Smallstep.Star (Cstrategy.Step S ge) (.Returnstate v k₀ m₁) t₂ s' ∧ t = t₁ ++ t₂ := by
  induction hst with
  | refl => exact .inl (.refl _)
  | @step s₁ s₂ s₃ t₁ t₂ h₁ hrest ih =>
      rcases step_above h₀ h₁ ha with ha₂ | ⟨v, m₁, rfl⟩ | rfl
      · rcases ih ha₂ with hr | ⟨u₁, u₂, v, m₁, hr, hs, rfl⟩
        · exact .inl (.step ha h₁ hr)
        · exact .inr ⟨t₁ ++ u₁, u₂, v, m₁, .step ha h₁ hr, hs, by simp [List.append_assoc]⟩
      · refine .inr ⟨t₁, t₂, v, m₁, ?_, hrest, rfl⟩
        have := RunAbove.step (S := S) (ge := ge) ha h₁ (.refl _)
        simpa using this
      · cases hrest with
        | refl =>
            have := RunAbove.step (S := S) (ge := ge) ha h₁ (.refl _)
            exact .inl (by simpa using this)
        | step h _ =>
            rcases h with h | h <;> cases h

end Above

end LocalStore
end CsemDirect
end SafeCompCert
