/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.LocalStore.Eval
import CompCert.Common.EventsBuiltinPureProof
import CompCert.Common.EventsRelProof

/-! (Track compile-perf/pilot: the former modules `LocalStore.Entry`, `LocalStore.Control` and
`LocalStore.ExtCall` are the first parts of this file, in this order; the declarations are unchanged and keep
their names.  One module instead of four on the import chain that every module of the verifier waits for, whose
proofs are now elaborated in parallel: `docs/agents/compile-perf/pilot.md`, M3.) -/


/-!
# Local store: function entry

`step_internal_function` allocates one fresh block per parameter and local variable
(`AllocVariables`) and stores the arguments into the parameter blocks (`BindParameters`).

* `allocVariables_facts`: the new blocks are fresh (`[nextblock, nextblock')`), each name is
  bound to the declared type, the environment stays injective, `MemOk` is kept for every
  protected set that only adds fresh blocks, and the older blocks are unchanged;
* `bindParameters_facts`: storing clean arguments into blocks outside `Q` keeps `MemOk` and
  leaves `Q` unchanged;
* `entry_frameInv`: the frame invariant of the new frame, with lower bound the old
  `nextblock`, and the protected blocks of the frames below are unchanged.
-/

namespace SafeCompCert
namespace CsemDirect
namespace LocalStore

open CompCert

/-- An injective local environment. -/
def EnvInj (e : CEnv) : Prop :=
  ∀ x y b ty ty', e.get x = some (b, ty) → e.get y = some (b, ty') → y = x

theorem env_get_set {e : CEnv} {id x : Ident} {v w : Block × CType}
    (h : (e.set id v).get x = some w) : (x = id ∧ w = v) ∨ (x ≠ id ∧ e.get x = some w) := by
  by_cases hx : x = id
  · subst hx
    by_cases h1 : 1 ≤ x
    · rw [PTree.get_set_same h1] at h; cases h; exact .inl ⟨rfl, rfl⟩
    · have h0 : x = 0 := Nat.le_zero.mp (Nat.not_lt.mp h1)
      subst h0; rw [PTree.get_zero] at h; cases h
  · rw [PTree.get_set_ne hx] at h; exact .inr ⟨hx, h⟩

theorem allocVariables_facts {ge : CGenv} {e : CEnv} {m : Mem}
    {vars : List (Ident × CType)} {e' : CEnv} {m' : Mem}
    (h : AllocVariables ge e m vars e' m') :
    m.nextblock ≤ m'.nextblock ∧
    (Mem.Wf m → Mem.Wf m') ∧
    (∀ x b ty, e'.get x = some (b, ty) →
      e.get x = some (b, ty) ∨ (m.nextblock ≤ b ∧ b < m'.nextblock ∧ (x, ty) ∈ vars)) ∧
    ((∀ x b ty, e.get x = some (b, ty) → b < m.nextblock) → EnvInj e → EnvInj e') ∧
    (∀ {B B' : Block → Prop}, MemOk B m → (∀ b, B' b → B b ∨ m.nextblock ≤ b) →
      MemOk B' m') ∧
    (∀ Q : Block → Prop, (∀ b, Q b → b < m.nextblock) →
      Mem.UnchangedOn (fun b _ => Q b) m m') := by
  induction h with
  | alloc_variables_nil e m =>
      refine ⟨Nat.le_refl _, id, fun _ _ _ hx => .inl hx, fun _ hi => hi, ?_,
        fun _ _ => Mem.unchangedOn_refl _ _⟩
      intro B B' hok hB
      exact memOk_mono' (fun b hb hb' => (hB b hb').resolve_right (Nat.not_le.mpr hb)) hok
  | alloc_variables_cons e m id ty vars m₁ b₁ m₂ e₂ ha _ ih =>
      have hm₁ : m₁ = (Mem.alloc m 0 (sizeof ge.genvCenv ty)).1 := congrArg Prod.fst ha.symm
      have hb₁ : b₁ = m.nextblock := (congrArg Prod.snd ha.symm).trans (Mem.alloc_result _ _ _)
      have hn₁ : m₁.nextblock = m.nextblock + 1 := by rw [hm₁]; rfl
      obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ := ih
      refine ⟨by bomega, fun hwf => ih2 (hm₁ ▸ Mem.wf_alloc m hwf _ _), ?_, ?_, ?_, ?_⟩
      · intro x b t hx
        rcases ih3 x b t hx with hx | ⟨h1, h2, h3⟩
        · rcases env_get_set hx with ⟨rfl, hv⟩ | ⟨_, hx⟩
          · cases hv
            exact .inr ⟨Nat.le_of_eq hb₁.symm, by bomega, List.mem_cons_self⟩
          · exact .inl hx
        · exact .inr ⟨by bomega, h2, List.mem_cons_of_mem _ h3⟩
      · intro hlt hinj
        apply ih4
        · intro x b t hx
          rcases env_get_set hx with ⟨_, hv⟩ | ⟨_, hx⟩
          · cases hv; bomega
          · have := hlt x b t hx; bomega
        · intro x y b t t' hx hy
          rcases env_get_set hx with ⟨hxe, hv⟩ | ⟨hxn, hx'⟩ <;>
            rcases env_get_set hy with ⟨hye, hw⟩ | ⟨hyn, hy'⟩
          · rw [hxe, hye]
          · cases hv; have := hlt y _ t' hy'; bomega
          · cases hw; have := hlt x _ t hx'; bomega
          · exact hinj x y b t t' hx' hy'
      · intro B B' hok hB
        have hok₁ : MemOk (fun b => B b ∨ m.nextblock ≤ b) m₁ :=
          hm₁ ▸ alloc_memOk _ _ hok fun b hb => hb
        exact ih5 hok₁ fun b hb => by
          rcases hB b hb with h | h
          · exact .inl (.inl h)
          · exact .inl (.inr h)
      · intro Q hQ
        have hnQ : ¬ Q m.nextblock := fun h => Nat.lt_irrefl _ (hQ _ h)
        refine Mem.unchangedOn_trans (hm₁ ▸ alloc_unchanged m _ _ hnQ) (ih6 Q fun b hb => ?_)
        have := hQ b hb; bomega

theorem bindParameters_facts {ge : CGenv} {e : CEnv} {B Q : Block → Prop} {m : Mem}
    {params : List (Ident × CType)} {vargs : List Val} {m' : Mem}
    (h : BindParameters ge e m params vargs m')
    (hQ : ∀ x b ty, e.get x = some (b, ty) → ¬ Q b) :
    Mem.Wf m → MemOk B m → ValsOk B m.nextblock vargs →
      Mem.Wf m' ∧ MemOk B m' ∧ m'.nextblock = m.nextblock ∧
        Mem.UnchangedOn (fun b _ => Q b) m m' := by
  induction h with
  | bind_parameters_nil m => intro hwf hok _; exact ⟨hwf, hok, rfl, Mem.unchangedOn_refl _ _⟩
  | bind_parameters_cons m id ty params v₁ vl v₁' b m₁ m₂ hid ha _ ih =>
      intro hwf hok hargs
      obtain ⟨h1, h2, h3, _, h5⟩ := assignLoc_ok hwf hok ha (hargs _ List.mem_cons_self)
      obtain ⟨i1, i2, i3, i4⟩ := ih h1 h2 (by
        rw [h3]; exact fun v hv => hargs v (List.mem_cons_of_mem _ hv))
      exact ⟨i1, i2, i3.trans h3, Mem.unchangedOn_trans (h5 Q (hQ id b ty hid)) i4⟩

theorem emptyEnv_get (x : Ident) : (emptyEnv : CEnv).get x = none := by
  simp [emptyEnv, PTree.empty, PTree.get]

/-- The frame invariant at function entry. -/
theorem entry_frameInv {ge : CGenv} {f : Function} {vargs : List Val} {k : Cont}
    {m m₁ m₂ : Mem} {e : CEnv} {hi : Block}
    (hfd : BodyOk f)
    (ha : AllocVariables ge emptyEnv m (f.fnParams ++ f.fnVars) e m₁)
    (hb : BindParameters ge e m₁ f.fnParams vargs m₂)
    (hwf : Mem.Wf m) (hok : MemOk (protK k) m) (hargs : ValsOk (protK k) m.nextblock vargs)
    (hk : isCallCont k = true) (hhi : hi ≤ m.nextblock) (hcont : ContOk ge m.nextblock hi k) :
    FrameInv ge f e k m₂ m.nextblock ∧ StmtSyn (isPromotable f) f.fnBody ∧
      Mem.UnchangedOn (fun b _ => protK k b) m m₂ := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := allocVariables_facts ha
  have hrange : ∀ x b ty, e.get x = some (b, ty) →
      m.nextblock ≤ b ∧ b < m₁.nextblock ∧ (x, ty) ∈ f.fnParams ++ f.fnVars := by
    intro x b ty hx
    rcases a3 x b ty hx with h | h
    · rw [emptyEnv_get] at h; cases h
    · exact h
  have hinj : EnvInj e := a4 (fun x b ty hx => by rw [emptyEnv_get] at hx; cases hx)
    (fun x y b ty ty' hx => by rw [emptyEnv_get] at hx; cases hx)
  have hprotK : ∀ b, protK k b → b < m.nextblock :=
    fun b hb => Nat.lt_of_lt_of_le ((contOk_bounds k hcont).1 b hb) hhi
  have hprotE : ∀ b, protE f e b → m.nextblock ≤ b := by
    rintro b ⟨x, ty, _, hx⟩; exact (hrange x b ty hx).1
  have hok₁ : MemOk (protS f e k) m₁ := a5 hok fun b hb => by
    rcases hb with hb | hb
    · exact .inr (hprotE b hb)
    · exact .inl hb
  have hargs₁ : ValsOk (protS f e k) m₁.nextblock vargs :=
    valsOk_mono' (fun b hb hb' => by
      rcases hb' with hb' | hb'
      · exact absurd (hprotE b hb') (Nat.not_le.mpr hb)
      · exact hb') a1 hargs
  obtain ⟨b1, b2, b3, b4⟩ := bindParameters_facts (Q := protK k) hb
    (fun x b ty hx hq => absurd (hrange x b ty hx).1 (Nat.not_le.mpr (hprotK b hq)))
    (a2 hwf) hok₁ hargs₁
  refine ⟨⟨b1, b2, by bomega, ?_, ?_, ?_⟩, stmtSyn_body hfd,
    Mem.unchangedOn_trans (a6 _ hprotK) b4⟩
  · refine ⟨hfd, fun x b ty hx => ?_, fun x y b ty ty' _ hx hy => hinj x y b ty ty' hx hy,
      fun x b ty hp hx => isPromotable_type hp (hrange x b ty hx).2.2⟩
    have := hrange x b ty hx
    exact ⟨this.1, by rw [b3]; exact this.2.1⟩
  · cases k <;> simp_all [isCallCont, ContSyn]
  · exact contOk_mono (by bomega) k hhi hcont

end LocalStore
end CsemDirect
end SafeCompCert

-- ===== (former module `LocalStore.Control`) =====


/-!
# Local store: statement fragments under `switch` and `goto`

The statements reached by `switch` (`selectSwitch`, `seqOfLabeledStatement`) and by `goto`
(`findLabel`) are fragments of the function body, and the continuation built by `findLabel`
only adds statement continuations on top of the given one (`SameFrames`).
-/

namespace SafeCompCert
namespace CsemDirect
namespace LocalStore

open CompCert
open VerifierWF (exprAll exprlistAll stmtAll labeledAll)

/-- `k'` adds only statement continuations on top of `k`: same saved frames. -/
def SameFrames (k' k : Cont) : Prop :=
  protK k' = protK k ∧ ∀ ge n hi, ContOk ge n hi k' ↔ ContOk ge n hi k

theorem SameFrames.refl (k : Cont) : SameFrames k k := ⟨rfl, fun _ _ _ => Iff.rfl⟩

theorem SameFrames.trans {k₁ k₂ k₃ : Cont} (h₁ : SameFrames k₁ k₂) (h₂ : SameFrames k₂ k₃) :
    SameFrames k₁ k₃ :=
  ⟨h₁.1.trans h₂.1, fun ge n hi => (h₁.2 ge n hi).trans (h₂.2 ge n hi)⟩

section Frag

variable {P : Ident → Bool}

theorem seqOfLabeled_syn : ∀ {ls : LabeledStatements}, LabeledSyn P ls →
    StmtSyn P (seqOfLabeledStatement ls)
  | .LSnil, _ => rfl
  | .LScons _ s ls, h => by
      simp only [LabeledSyn, labeledAll, Bool.and_eq_true] at h
      simp only [StmtSyn, seqOfLabeledStatement, stmtAll, Bool.and_eq_true]
      exact ⟨h.1, seqOfLabeled_syn h.2⟩

theorem selectSwitchDefault_syn : ∀ {ls : LabeledStatements}, LabeledSyn P ls →
    LabeledSyn P (selectSwitchDefault ls)
  | .LSnil, _ => rfl
  | .LScons none _ _, h => h
  | .LScons (some _) _ ls, h => by
      simp only [LabeledSyn, labeledAll, Bool.and_eq_true] at h
      simp only [selectSwitchDefault]
      exact selectSwitchDefault_syn (ls := ls) h.2

theorem selectSwitchCase_syn (n : Int) : ∀ {ls ls' : LabeledStatements}, LabeledSyn P ls →
    selectSwitchCase n ls = some ls' → LabeledSyn P ls'
  | .LSnil, _, _, h' => by simp [selectSwitchCase] at h'
  | .LScons none _ ls, _, h, h' => by
      simp only [LabeledSyn, labeledAll, Bool.and_eq_true] at h
      simp only [selectSwitchCase] at h'
      exact selectSwitchCase_syn n h.2 h'
  | .LScons (some c) s ls, ls', h, h' => by
      simp only [selectSwitchCase] at h'
      split at h'
      · cases h'; exact h
      · simp only [LabeledSyn, labeledAll, Bool.and_eq_true] at h
        exact selectSwitchCase_syn n h.2 h'

theorem selectSwitch_syn (n : Int) {ls : LabeledStatements} (h : LabeledSyn P ls) :
    StmtSyn P (seqOfLabeledStatement (selectSwitch n ls)) := by
  apply seqOfLabeled_syn
  unfold selectSwitch
  split
  · rename_i ls' h'; exact selectSwitchCase_syn n h h'
  · exact selectSwitchDefault_syn h

mutual
theorem findLabel_ok (lbl : Label) : ∀ (s : Statement) (k : Cont) {s' : Statement} {k' : Cont},
    findLabel lbl s k = some (s', k') → StmtSyn P s → ContSyn P k →
      StmtSyn P s' ∧ ContSyn P k' ∧ SameFrames k' k
  | .Ssequence s₁ s₂, k, s', k', h, hs, hk => by
      simp only [StmtSyn, stmtAll, Bool.and_eq_true] at hs
      simp only [findLabel] at h
      split at h
      · rename_i sk h₁
        cases h
        obtain ⟨h1, h2, h3⟩ := findLabel_ok lbl s₁ (.Kseq s₂ k) h₁ hs.1 ⟨hs.2, hk⟩
        exact ⟨h1, h2, h3.trans (SameFrames.refl k)⟩
      · exact findLabel_ok lbl s₂ k h hs.2 hk
  | .Sifthenelse _ s₁ s₂, k, s', k', h, hs, hk => by
      simp only [StmtSyn, stmtAll, Bool.and_eq_true] at hs
      simp only [findLabel] at h
      split at h
      · rename_i sk h₁
        cases h
        exact findLabel_ok lbl s₁ k h₁ hs.1.2 hk
      · exact findLabel_ok lbl s₂ k h hs.2 hk
  | .Swhile a s₁, k, s', k', h, hs, hk => by
      simp only [StmtSyn, stmtAll, Bool.and_eq_true] at hs
      simp only [findLabel] at h
      obtain ⟨h1, h2, h3⟩ := findLabel_ok lbl s₁ (.Kwhile2 a s₁ k) h hs.2 ⟨hs.1, hs.2, hk⟩
      exact ⟨h1, h2, h3.trans (SameFrames.refl k)⟩
  | .Sdowhile a s₁, k, s', k', h, hs, hk => by
      simp only [StmtSyn, stmtAll, Bool.and_eq_true] at hs
      simp only [findLabel] at h
      obtain ⟨h1, h2, h3⟩ := findLabel_ok lbl s₁ (.Kdowhile1 a s₁ k) h hs.2 ⟨hs.1, hs.2, hk⟩
      exact ⟨h1, h2, h3.trans (SameFrames.refl k)⟩
  | .Sfor a₁ a₂ a₃ s₁, k, s', k', h, hs, hk => by
      simp only [StmtSyn, stmtAll, Bool.and_eq_true] at hs
      simp only [findLabel] at h
      split at h
      · rename_i sk h₁
        cases h
        have hfor : StmtSyn P (.Sfor .Sskip a₂ a₃ s₁) := by
          simp only [StmtSyn, stmtAll, Bool.and_eq_true]
          exact ⟨⟨⟨trivial, hs.1.1.2⟩, hs.1.2⟩, hs.2⟩
        obtain ⟨h1, h2, h3⟩ := findLabel_ok lbl a₁ _ h₁ hs.1.1.1 ⟨hfor, hk⟩
        exact ⟨h1, h2, h3.trans (SameFrames.refl k)⟩
      · split at h
        · rename_i sk h₁
          cases h
          obtain ⟨h1, h2, h3⟩ := findLabel_ok lbl s₁ (.Kfor3 a₂ a₃ s₁ k) h₁ hs.2
            ⟨hs.1.1.2, hs.1.2, hs.2, hk⟩
          exact ⟨h1, h2, h3.trans (SameFrames.refl k)⟩
        · obtain ⟨h1, h2, h3⟩ := findLabel_ok lbl a₃ (.Kfor4 a₂ a₃ s₁ k) h hs.1.2
            ⟨hs.1.1.2, hs.1.2, hs.2, hk⟩
          exact ⟨h1, h2, h3.trans (SameFrames.refl k)⟩
  | .Sswitch _ ls, k, s', k', h, hs, hk => by
      simp only [StmtSyn, stmtAll, Bool.and_eq_true] at hs
      simp only [findLabel] at h
      obtain ⟨h1, h2, h3⟩ := findLabelLs_ok lbl ls (.Kswitch2 k) h hs.2 hk
      exact ⟨h1, h2, h3.trans (SameFrames.refl k)⟩
  | .Slabel l s₁, k, s', k', h, hs, hk => by
      simp only [StmtSyn, stmtAll] at hs
      simp only [findLabel] at h
      split at h
      · cases h; exact ⟨hs, hk, SameFrames.refl k⟩
      · exact findLabel_ok lbl s₁ k h hs hk
  | .Sskip, _, _, _, h, _, _ | .Sdo _, _, _, _, h, _, _ | .Sbreak, _, _, _, h, _, _
  | .Scontinue, _, _, _, h, _, _ | .Sreturn _, _, _, _, h, _, _ | .Sgoto _, _, _, _, h, _, _ => by
      simp [findLabel] at h

theorem findLabelLs_ok (lbl : Label) : ∀ (ls : LabeledStatements) (k : Cont) {s' : Statement}
    {k' : Cont}, findLabelLs lbl ls k = some (s', k') → LabeledSyn P ls → ContSyn P k →
      StmtSyn P s' ∧ ContSyn P k' ∧ SameFrames k' k
  | .LSnil, _, _, _, h, _, _ => by simp [findLabelLs] at h
  | .LScons _ s ls, k, s', k', h, hs, hk => by
      have hseq := seqOfLabeled_syn (P := P) (ls := ls) (by
        simp only [LabeledSyn, labeledAll, Bool.and_eq_true] at hs; exact hs.2)
      simp only [LabeledSyn, labeledAll, Bool.and_eq_true] at hs
      simp only [findLabelLs] at h
      split at h
      · rename_i sk h₁
        cases h
        obtain ⟨h1, h2, h3⟩ := findLabel_ok lbl s _ h₁ hs.1 ⟨hseq, hk⟩
        exact ⟨h1, h2, h3.trans (SameFrames.refl k)⟩
      · exact findLabelLs_ok lbl ls k h hs.2 hk
end

end Frag

end LocalStore
end CsemDirect
end SafeCompCert

-- ===== (former module `LocalStore.ExtCall`) =====


/-!
# Local store: external calls

The one hypothesis of the local-store theorem on the external functions, stated explicitly:

* `ExtcallHidesSet sem`: for every set `B` of protected blocks, a call of `sem` from a
  well-formed memory without pointers into `B` (`MemOk B`), with clean arguments, `B` valid
  and the global symbols clean, returns a clean value, creates no pointer into `B`, keeps the
  memory well formed and leaves the blocks of `B` unchanged (`Mem.UnchangedOn`).
  Intuitively: an external function only reaches memory through its arguments and the global
  symbols, and pointers cannot be forged from integers in CompCert's memory model.
* `ExtHides S`: the two abstract families of `S` (`externalFunctionsSem`,
  `inlineAssemblySem`) satisfy it.  `externalCall_hides`: then **every** external function
  does — the port's own semantics of `EF_malloc`, `EF_free`, `EF_memcpy`, volatile accesses,
  annotations, debug and known builtins are proved here.

Satisfiability: `extcallHidesSet_of_pure` (an external that leaves the memory unchanged and
returns a non-pointer, e.g. `getchar`, `putchar`, `strlen`), `extcallHidesSet_of_noTransition`,
and `noExt_hides` (the external specification without transitions).
-/

namespace SafeCompCert
namespace CsemDirect
namespace LocalStore

open CompCert

/-- An external call keeps the protected blocks `B` hidden. -/
def ExtcallHidesSet (sem : ExtcallSem) : Prop :=
  ∀ (B : Block → Prop) (ge : Senv) vargs m t vres m', sem ge vargs m t vres m' →
    Mem.Wf m → MemOk B m → ValsOk B m.nextblock vargs →
    (∀ b, B b → b < m.nextblock) →
    (∀ id b, ge.findSymbol id = some b → b < m.nextblock ∧ ¬ B b) →
    Mem.Wf m' ∧ MemOk B m' ∧ ValOk B m'.nextblock vres ∧
      Mem.UnchangedOn (fun b _ => B b) m m'

/-- The hypothesis on an external specification. -/
def ExtHides (S : ExtSpec) : Prop :=
  (∀ name sg, ExtcallHidesSet (S.externalFunctionsSem name sg)) ∧
  (∀ text sg, ExtcallHidesSet (S.inlineAssemblySem text sg))

/-! ## Satisfiability -/

theorem extcallHidesSet_of_noTransition {sem : ExtcallSem}
    (h : ∀ ge vargs m t vres m', ¬ sem ge vargs m t vres m') : ExtcallHidesSet sem :=
  fun _ ge vargs m t vres m' hs => absurd hs (h ge vargs m t vres m')

/-- An external that leaves the memory unchanged and returns a clean value
(input/output functions, pure functions returning integers) hides every block. -/
theorem extcallHidesSet_of_same {sem : ExtcallSem}
    (h : ∀ (B : Block → Prop) ge vargs m t vres m', sem ge vargs m t vres m' →
      ValsOk B m.nextblock vargs → m' = m ∧ ValOk B m.nextblock vres) :
    ExtcallHidesSet sem := by
  intro B ge vargs m t vres m' hs hwf hok hargs _ _
  obtain ⟨rfl, hv⟩ := h B ge vargs m t vres m' hs hargs
  exact ⟨hwf, hok, hv, Mem.unchangedOn_refl _ _⟩

theorem extcallHidesSet_of_pure {sem : ExtcallSem}
    (h : ∀ ge vargs m t vres m', sem ge vargs m t vres m' →
      m' = m ∧ ∀ b o, vres ≠ .Vptr b o) : ExtcallHidesSet sem :=
  extcallHidesSet_of_same fun _ ge vargs m t vres m' hs _ =>
    ⟨(h ge vargs m t vres m' hs).1, valOk_of_nonptr (h ge vargs m t vres m' hs).2⟩

/-- The external specification without any transition. -/
def noExt : ExtSpec where
  externalFunctionsSem := fun _ _ _ _ _ _ _ _ => False
  inlineAssemblySem := fun _ _ _ _ _ _ _ _ => False

theorem noExt_hides : ExtHides noExt :=
  ⟨fun _ _ => extcallHidesSet_of_noTransition fun _ _ _ _ _ _ h => h,
   fun _ _ => extcallHidesSet_of_noTransition fun _ _ _ _ _ _ h => h⟩

/-! ## The port's own external semantics -/

theorem eventval_ok_senv {ge : Senv} {B : Block → Prop} {n : Block}
    (hsym : ∀ id b, ge.findSymbol id = some b → b < n ∧ ¬ B b)
    {ev : Eventval} {ty : Typ} {v : Val} (h : EventvalMatch ge ev ty v) : ValOk B n v := by
  cases h with
  | ev_match_ptr id b ofs _ hs => exact valOk_ptr.2 (hsym id b hs)
  | _ => simp

theorem knownBuiltin_hides (bf : StandardBuiltin) : ExtcallHidesSet (KnownBuiltinSem bf) := by
  apply extcallHidesSet_of_same
  intro B ge vargs m t vres m' hs hargs
  cases hs with
  | known_builtin_sem_intro _ _ hsem =>
      refine ⟨rfl, ?_⟩
      have hl : Val.InjectList (hide B m.nextblock) vargs vargs := by
        clear hsem
        induction vargs with
        | nil => exact .nil
        | cons v vs ih =>
            exact .cons (hargs v List.mem_cons_self)
              (ih fun v' hv' => hargs v' (List.mem_cons_of_mem _ hv'))
      obtain ⟨tres, htr, hinj⟩ := builtinFunctionSem_inject _ bf hl hsem
      rw [hsem] at htr; cases htr; exact hinj

theorem debug_hides : ExtcallHidesSet ExtcallDebugSem :=
  extcallHidesSet_of_same fun _ _ _ _ _ _ _ hs _ => by cases hs; exact ⟨rfl, by simp⟩

theorem annot_hides (text : String) (targs : List Typ) :
    ExtcallHidesSet (ExtcallAnnotSem text targs) :=
  extcallHidesSet_of_same fun _ _ _ _ _ _ _ hs _ => by cases hs; exact ⟨rfl, by simp⟩

theorem annotVal_hides (text : String) (targ : Typ) :
    ExtcallHidesSet (ExtcallAnnotValSem text targ) :=
  extcallHidesSet_of_same fun _ _ _ _ _ _ _ hs hargs => by
    cases hs; exact ⟨rfl, hargs _ List.mem_cons_self⟩

theorem vload_hides (chunk : MemoryChunk) : ExtcallHidesSet (VolatileLoadSem chunk) := by
  intro B ge vargs m t vres m' hs hwf hok _ _ hsym
  cases hs with
  | volatile_load_sem_intro b ofs _ _ v hvl =>
      refine ⟨hwf, hok, ?_, Mem.unchangedOn_refl _ _⟩
      cases hvl with
      | volatile_load_vol id ev v _ _ hev =>
          exact loadResult_ok chunk (eventval_ok_senv hsym hev)
      | volatile_load_nonvol v _ hl => exact load_ok hok hl

theorem vstore_hides (chunk : MemoryChunk) : ExtcallHidesSet (VolatileStoreSem chunk) := by
  intro B ge vargs m t vres m' hs hwf hok hargs _ _
  cases hs with
  | volatile_store_sem_intro b ofs _ v _ _ hvs =>
      have hb : b < m.nextblock ∧ ¬ B b := valOk_ptr.1 (hargs _ List.mem_cons_self)
      have hv : ValOk B m.nextblock v := hargs _ (List.mem_cons_of_mem _ List.mem_cons_self)
      cases hvs with
      | volatile_store_vol => exact ⟨hwf, hok, by simp, Mem.unchangedOn_refl _ _⟩
      | volatile_store_nonvol _ _ _ hst =>
          obtain ⟨h1, h2, h3, h4⟩ := store_facts hst hwf hok hv
          exact ⟨h1, h2, by simp, h4 B hb.2⟩

theorem malloc_hides : ExtcallHidesSet ExtcallMallocSem := by
  intro B ge vargs m t vres m' hs hwf hok _ hBv _
  cases hs with
  | extcall_malloc_sem_intro sz _ m₁ b _ ha hst =>
      have hm₁ : m₁ = (Mem.alloc m _ _).1 := congrArg Prod.fst ha.symm
      have hb : b = (Mem.alloc m _ _).2 := congrArg Prod.snd ha.symm
      subst hm₁ hb
      have hnB : ¬ B m.nextblock := fun h => Nat.lt_irrefl _ (hBv _ h)
      have hok₁ : MemOk B (Mem.alloc m (-MemoryChunk.Mptr.size) (Ptrofs.unsigned sz)).1 :=
        alloc_memOk _ _ hok fun b hb => .inl hb
      have hwf₁ := Mem.wf_alloc m hwf (-MemoryChunk.Mptr.size) (Ptrofs.unsigned sz)
      obtain ⟨h1, h2, h3, h4⟩ := store_facts hst hwf₁ hok₁ (valOk_vptrofs sz)
      refine ⟨h1, h2, ?_, ?_⟩
      · rw [h3]
        exact valOk_ptr.2 ⟨by simp, hnB⟩
      · exact Mem.unchangedOn_trans (alloc_unchanged m _ _ hnB) (h4 B hnB)

theorem free_hides : ExtcallHidesSet ExtcallFreeSem := by
  intro B ge vargs m t vres m' hs hwf hok hargs _ _
  cases hs with
  | extcall_free_sem_ptr b lo sz _ _ _ hf =>
      have hb : b < m.nextblock ∧ ¬ B b := valOk_ptr.1 (hargs _ List.mem_cons_self)
      refine ⟨?_, free_memOk hf hok, by simp, free_unchanged hf hb.2⟩
      by_cases h1 : 1 ≤ b
      · exact Mem.wf_free hwf h1 hf
      · have h0 : b = 0 := Nat.le_zero.mp (Nat.not_lt.mp h1)
        subst h0
        rw [Mem.free_result hf]
        have : Mem.uncheckedFree m 0 (Ptrofs.unsigned lo - MemoryChunk.Mptr.size)
            (Ptrofs.unsigned lo + Ptrofs.unsigned sz) = m := by
          cases m with
          | mk c a nb => simp only [Mem.uncheckedFree]; rw [pmap_set_zero]
        rw [this]; exact hwf
  | extcall_free_sem_null => exact ⟨hwf, hok, by simp, Mem.unchangedOn_refl _ _⟩

theorem memcpy_hides (sz al : Int) : ExtcallHidesSet (ExtcallMemcpySem sz al) := by
  intro B ge vargs m t vres m' hs hwf hok hargs _ _
  cases hs with
  | extcall_memcpy_sem_intro bdst odst bsrc osrc _ bytes _ _ _ _ _ _ _ hl hst =>
      have hb : bdst < m.nextblock ∧ ¬ B bdst := valOk_ptr.1 (hargs _ List.mem_cons_self)
      obtain ⟨h1, h2, _, h4⟩ := storebytes_facts hst hwf hok (loadbytes_ok hok hl)
      exact ⟨h1, h2, by simp, h4 B hb.2⟩

theorem builtinOrExternal_hides {S : ExtSpec} (hS : ExtHides S) (name : String)
    (sg : Signature) : ExtcallHidesSet (builtinOrExternalSem S name sg) := by
  unfold builtinOrExternalSem
  split
  · exact knownBuiltin_hides _
  · exact hS.1 name sg

/-- Under `ExtHides S`, every external function hides the protected blocks. -/
theorem externalCall_hides {S : ExtSpec} (hS : ExtHides S) :
    ∀ ef, ExtcallHidesSet (externalCall S ef)
  | .EF_external name sg => hS.1 name sg
  | .EF_builtin name sg => builtinOrExternal_hides hS name sg
  | .EF_runtime name sg => builtinOrExternal_hides hS name sg
  | .EF_vload chunk => vload_hides chunk
  | .EF_vstore chunk => vstore_hides chunk
  | .EF_malloc => malloc_hides
  | .EF_free => free_hides
  | .EF_memcpy sz al => memcpy_hides sz al
  | .EF_annot _ text targs => annot_hides text targs
  | .EF_annot_val _ text targ => annotVal_hides text targ
  | .EF_inline_asm text sg _ => hS.2 text sg
  | .EF_debug _ _ _ => debug_hides

/-! ## `ExtHides` from `ExtSpec.Properties` and the memory conjunct

(Adopted from review `csd-localstore-review2`.)  `ExtcallInjectWf` applied to the actual
execution, with the injection `hide B m.nextblock` on both sides, already gives `Mem.Wf m'`,
`ValOk B m'.nextblock vres` (through `freeblocks` and `InjectSeparated`) and
`Mem.UnchangedOn B m m'`.  The only conjunct it cannot give is the all-cells `MemOk B m'`: an
external that allocates a fresh block, writes a pointer into a protected block in it and returns
an integer satisfies `ExtcallInjectWf` (the fresh block is left unmapped) but not `MemOk`.  So
for a specification whose `Properties` are known, `ExtHides` costs `ExtcallMemOk` per entry. -/

/-- The memory conjunct of `ExtcallHidesSet` alone. -/
def ExtcallMemOk (sem : ExtcallSem) : Prop :=
  ∀ (B : Block → Prop) (ge : Senv) vargs m t vres m', sem ge vargs m t vres m' →
    Mem.Wf m → MemOk B m → ValsOk B m.nextblock vargs →
    (∀ b, B b → b < m.nextblock) →
    (∀ id b, ge.findSymbol id = some b → b < m.nextblock ∧ ¬ B b) →
    MemOk B m'

theorem injectList_of_valsOk {B : Block → Prop} {n : Block} :
    ∀ {vs : List Val}, ValsOk B n vs → Val.InjectList (hide B n) vs vs
  | [], _ => .nil
  | v :: _, h => .cons (h v List.mem_cons_self)
      (injectList_of_valsOk fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem extcallHidesSet_of_inject {sem : ExtcallSem} (hinj : ExtcallInjectWf sem)
    (hmem : ExtcallMemOk sem) : ExtcallHidesSet sem := by
  intro B ge vargs m t vres m' hs hwf hok hargs hB hsym
  have hsi : Senv.SymbolsInject (hide B m.nextblock) ge ge := {
    publicSymbols := fun _ => rfl
    mappedSymbols := by
      intro id b₁ b₂ d hf hfs
      obtain ⟨rfl, rfl, _, _⟩ := hide_eq_some hf
      exact ⟨rfl, hfs⟩
    publicMapped := by
      intro id b₁ _ hfs
      exact ⟨b₁, hide_some (hsym id b₁ hfs).1 (hsym id b₁ hfs).2, hfs⟩
    volatileSymbols := by
      intro b₁ b₂ d hf
      obtain ⟨rfl, rfl, _, _⟩ := hide_eq_some hf
      rfl }
  obtain ⟨f', vres₂, m₂', _, hv, hinj', hunch, _, _, hsep, hwf', _⟩ :=
    hinj ge ge vargs m t vres m' (hide B m.nextblock) m vargs hsi hs (selfInject hok)
      (injectList_of_valsOk hargs) hwf hwf
  refine ⟨hwf', hmem B ge vargs m t vres m' hs hwf hok hargs hB hsym, ?_, ?_⟩
  · refine valOk_iff.2 fun b o he => ?_
    subst he
    cases hv with
    | ptr _ _ b₂ _ d hf' _ =>
        have hval := Mem.validBlock_inject_source hinj' hf'
        refine ⟨by simpa [Mem.validBlock] using hval, fun hb => ?_⟩
        have hlt := hB b hb
        have hnone : hide B m.nextblock b = none := hide_none (.inr hb)
        have := (hsep b b₂ d hnone hf').1
        simp [Mem.validBlock] at this
        exact absurd hlt (Nat.not_lt.mpr this)
  · exact Mem.unchangedOn_mono hunch fun b _ hb _ => hide_none (.inr hb)

/-- `ExtHides` from `ExtSpec.Properties` and the memory conjunct of both families. -/
theorem extHides_of_properties {S : ExtSpec} (hp : S.Properties)
    (hf : ∀ name sg, ExtcallMemOk (S.externalFunctionsSem name sg))
    (ha : ∀ text sg, ExtcallMemOk (S.inlineAssemblySem text sg)) : ExtHides S :=
  ⟨fun name sg => extcallHidesSet_of_inject (hp.externalFunctionsInject name sg) (hf name sg),
   fun text sg => extcallHidesSet_of_inject (hp.inlineAssemblyInject text sg) (ha text sg)⟩

end LocalStore
end CsemDirect
end SafeCompCert

-- ===== (former module `LocalStore.Step`) =====


/-!
# Local store: preservation by every Cstrategy step

`step_ok`: under `ExtHides S` (external calls) and `GenvOk ge` (every function of the global
environment passes the program check), every step of Cstrategy (`Cstrategy.Step`: the
strategy's expression steps and Csem's statement, call and return steps) from a state
satisfying `Inv` reaches a state satisfying `Inv`, and leaves unchanged the protected blocks
of the frames below the current one (`lowerProt`): stores through pointers, function entry
and exit, and external calls never touch them.
-/

namespace SafeCompCert
namespace CsemDirect
namespace LocalStore

open CompCert
open Cstrategy
open VerifierWF (exprAll exprlistAll stmtAll labeledAll)

/-- Every function of the global environment passes the program check. -/
def GenvOk (ge : CGenv) : Prop := ∀ vf fd, Genv.findFunct ge.genvGenv vf = some fd → FunOK fd

/-- The memory of a state. -/
def memOf : CState → Option Mem
  | .State _ _ _ _ m | .ExprState _ _ _ _ m | .Callstate _ _ _ m | .Returnstate _ _ m => some m
  | .Stuckstate => none

/-- The protected blocks of the frames below the current one. -/
def lowerProt : CState → Block → Prop
  | .State _ _ k _ _ | .ExprState _ _ k _ _ | .Callstate _ _ k _ | .Returnstate _ k _ => protK k
  | .Stuckstate => fun _ => False

/-- The conclusion of the step lemma. -/
def StepOk (ge : CGenv) (s s' : CState) : Prop :=
  Inv ge s' ∧ ∀ m m', memOf s = some m → memOf s' = some m' →
    Mem.UnchangedOn (fun b _ => lowerProt s b) m m'

/-! ## Statement fragments -/

section Frag

variable {P : Ident → Bool}

theorem stmtSyn_skip : StmtSyn P .Sskip := rfl
theorem stmtSyn_do {a : Expr} (h : StmtSyn P (.Sdo a)) : ExprSyn P a := h
theorem stmtSyn_return {a : Expr} (h : StmtSyn P (.Sreturn (some a))) : ExprSyn P a := h
theorem stmtSyn_label {l : Label} {s : Statement} (h : StmtSyn P (.Slabel l s)) :
    StmtSyn P s := h
theorem stmtSyn_seq {s₁ s₂ : Statement} (h : StmtSyn P (.Ssequence s₁ s₂)) :
    StmtSyn P s₁ ∧ StmtSyn P s₂ := by
  simpa [StmtSyn, stmtAll] using h
theorem stmtSyn_if {a : Expr} {s₁ s₂ : Statement} (h : StmtSyn P (.Sifthenelse a s₁ s₂)) :
    ExprSyn P a ∧ StmtSyn P s₁ ∧ StmtSyn P s₂ := by
  simp only [StmtSyn, stmtAll, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
theorem stmtSyn_while {a : Expr} {s : Statement} :
    StmtSyn P (.Swhile a s) ↔ ExprSyn P a ∧ StmtSyn P s := by
  simp [StmtSyn, ExprSyn, stmtAll]
theorem stmtSyn_dowhile {a : Expr} {s : Statement} :
    StmtSyn P (.Sdowhile a s) ↔ ExprSyn P a ∧ StmtSyn P s := by
  simp [StmtSyn, ExprSyn, stmtAll]
theorem stmtSyn_for {s₁ s₂ s₃ : Statement} {a : Expr} :
    StmtSyn P (.Sfor s₁ a s₂ s₃) ↔ StmtSyn P s₁ ∧ ExprSyn P a ∧ StmtSyn P s₂ ∧ StmtSyn P s₃ := by
  simp [StmtSyn, ExprSyn, stmtAll, and_assoc]
theorem stmtSyn_switch {a : Expr} {ls : LabeledStatements} (h : StmtSyn P (.Sswitch a ls)) :
    ExprSyn P a ∧ LabeledSyn P ls := by
  simp only [StmtSyn, stmtAll, Bool.and_eq_true] at h
  exact h

end Frag

/-! ## Frame invariant updates -/

section Update

variable {ge : CGenv} {f : Function} {e : CEnv} {k : Cont} {m : Mem} {lo : Block}

theorem FrameInv.update (h : FrameInv ge f e k m lo) {m' : Mem} (hwf : Mem.Wf m')
    (hok : MemOk (protS f e k) m') (hn : m.nextblock ≤ m'.nextblock) :
    FrameInv ge f e k m' lo where
  wf := hwf
  mem := hok
  lo_le := Nat.le_trans h.lo_le hn
  frame := h.frame.mono hn
  csyn := h.csyn
  cont := contOk_mono hn k (Nat.le_refl _) h.cont

theorem protS_eq {k' : Cont} (hs : SameFrames k' k) : protS f e k' = protS f e k := by
  funext b; simp only [protS, hs.1]

theorem FrameInv.frames (h : FrameInv ge f e k m lo) {k' : Cont} (hs : SameFrames k' k)
    (hc : ContSyn (isPromotable f) k') : FrameInv ge f e k' m lo where
  wf := h.wf
  mem := by rw [protS_eq hs]; exact h.mem
  lo_le := h.lo_le
  frame := h.frame
  csyn := hc
  cont := (hs.2 ge m.nextblock lo).2 h.cont

/-- A statement step in the frame, without memory change. -/
theorem stmt_ok (h : FrameInv ge f e k m lo) {s s' : Statement} {k' : Cont}
    (hs : SameFrames k' k) (hc : ContSyn (isPromotable f) k')
    (hst : StmtSyn (isPromotable f) s') : StepOk ge (.State f s k e m) (.State f s' k' e m) :=
  ⟨⟨lo, h.frames hs hc, hst⟩, fun _ _ h1 h2 => by
    cases h1; cases h2; exact Mem.unchangedOn_refl _ _⟩

theorem stmt_expr_ok (h : FrameInv ge f e k m lo) {s : Statement} {a : Expr} {k' : Cont}
    (hs : SameFrames k' k) (hc : ContSyn (isPromotable f) k')
    (ha : ExprSyn (isPromotable f) a) : StepOk ge (.State f s k e m) (.ExprState f a k' e m) :=
  ⟨⟨lo, h.frames hs hc, exprOk_of_syn ha⟩, fun _ _ h1 h2 => by
    cases h1; cases h2; exact Mem.unchangedOn_refl _ _⟩

theorem expr_stmt_ok (h : FrameInv ge f e k m lo) {s : Statement} {a : Expr} {k' : Cont}
    (hs : SameFrames k' k) (hc : ContSyn (isPromotable f) k')
    (hst : StmtSyn (isPromotable f) s) : StepOk ge (.ExprState f a k e m) (.State f s k' e m) :=
  ⟨⟨lo, h.frames hs hc, hst⟩, fun _ _ h1 h2 => by
    cases h1; cases h2; exact Mem.unchangedOn_refl _ _⟩

/-- An expression step in a left context. -/
theorem lctx_ok (h : FrameInv ge f e k m lo) {C : Expr → Expr}
    (hC : Leftcontext .RV .RV C) {a a' : Expr} {m' : Mem}
    (hCa : ExprOk (isPromotable f) (protS f e k) m.nextblock (C a))
    (hwf : Mem.Wf m') (hok : MemOk (protS f e k) m') (hn : m.nextblock ≤ m'.nextblock)
    (ha' : ExprOk (isPromotable f) (protS f e k) m'.nextblock a')
    (hu : Mem.UnchangedOn (fun b _ => protK k b) m m') :
    StepOk ge (.ExprState f (C a) k e m) (.ExprState f (C a') k e m') :=
  ⟨⟨lo, h.update hwf hok hn,
    exprOk_lctx_replace hC (exprOk_mono (fun _ hb => hb) hn _ hCa) ha'⟩,
   fun _ _ h1 h2 => by cases h1; cases h2; exact hu⟩

/-- An expression step in a left context, without memory change. -/
theorem lctx_ok' (h : FrameInv ge f e k m lo) {C : Expr → Expr}
    (hC : Leftcontext .RV .RV C) {a a' : Expr}
    (hCa : ExprOk (isPromotable f) (protS f e k) m.nextblock (C a))
    (ha' : ExprOk (isPromotable f) (protS f e k) m.nextblock a') :
    StepOk ge (.ExprState f (C a) k e m) (.ExprState f (C a') k e m) :=
  lctx_ok h hC hCa h.wf h.mem (Nat.le_refl _) ha' (Mem.unchangedOn_refl _ _)

/-- The return of the current function: freeing its blocks. -/
theorem return_ok (h : FrameInv ge f e k m lo) {k' : Cont} {v : Val} {m' : Mem}
    (hk' : SameFrames k' k)
    (hfree : Mem.freeList m (blocksOfEnv ge e) = some m')
    (hv : ValOk (protS f e k) m.nextblock v) {s : CState} (hs : memOf s = some m)
    (hl : lowerProt s = protK k) :
    StepOk ge s (.Returnstate v k' m') := by
  have hn := freeList_nextblock hfree
  have hnot : ∀ x ∈ blocksOfEnv ge e, ¬ protK k x.1 := by
    intro x hx
    simp only [blocksOfEnv, List.mem_map] at hx
    obtain ⟨⟨id, b, ty⟩, hmem, rfl⟩ := hx
    exact h.local_not_protK (PTree.elements_complete _ _ _ hmem)
  refine ⟨⟨freeList_wf hfree h.wf, ?_, ?_, lo, ?_, ?_⟩, ?_⟩
  · rw [hk'.1]
    exact memOk_mono (fun b hb => .inr hb) (freeList_memOk hfree h.mem)
  · rw [hk'.1, hn]
    exact valOk_mono (fun b hb => .inr hb) (Nat.le_refl _) hv
  · rw [hn]; exact h.lo_le
  · rw [hn]; exact (hk'.2 ge m.nextblock lo).2 h.cont
  · intro m₁ m₂ h1 h2
    rw [hs] at h1; cases h1; cases h2
    rw [hl]
    exact freeList_unchanged hfree hnot

end Update

theorem sameFrames_callCont (k : Cont) : SameFrames (callCont k) k :=
  ⟨protK_callCont k, fun _ _ _ => contOk_callCont k⟩

/-! ## The step lemma -/

section StepLemma

variable {S : ExtSpec} {ge : CGenv}

theorem estep_ok (hS : ExtHides S) (hge : GenvOk ge) {s s' : CState} {t : Trace}
    (hst : Cstrategy.Estep S ge s t s') (hinv : Inv ge s) : StepOk ge s s' := by
  cases hst with
  | step_expr f r k e m v ty heval _ _ =>
      obtain ⟨lo, h, hr⟩ := hinv
      exact ⟨⟨lo, h, rvalue_ok h heval hr⟩, fun _ _ h1 h2 => by
        cases h1; cases h2; exact Mem.unchangedOn_refl _ _⟩
  | step_rvalof_volatile f C l ty k e m b ofs bf t v hC hl hd hty _ =>
      obtain ⟨lo, h, hCa⟩ := hinv
      have hx := exprOk_lctx_inner hC hCa
      subst hty
      exact lctx_ok' h hC hCa ((lvalue_cases h hl hx).deref_ok h hd)
  | step_seqand_true f C r1 r2 ty k e m v hC _ _ =>
      obtain ⟨lo, h, hCa⟩ := hinv
      exact lctx_ok' h hC hCa (exprOk_lctx_inner hC hCa).2
  | step_seqand_false f C r1 r2 ty k e m v hC _ _ =>
      obtain ⟨lo, h, hCa⟩ := hinv
      exact lctx_ok' h hC hCa (by simp [ExprOk])
  | step_seqor_true f C r1 r2 ty k e m v hC _ _ =>
      obtain ⟨lo, h, hCa⟩ := hinv
      exact lctx_ok' h hC hCa (by simp [ExprOk])
  | step_seqor_false f C r1 r2 ty k e m v hC _ _ =>
      obtain ⟨lo, h, hCa⟩ := hinv
      exact lctx_ok' h hC hCa (exprOk_lctx_inner hC hCa).2
  | step_condition f C r1 r2 r3 ty k e m v b hC _ _ =>
      obtain ⟨lo, h, hCa⟩ := hinv
      have hx := exprOk_lctx_inner hC hCa
      exact lctx_ok' h hC hCa (by cases b <;> simp only [ExprOk] <;> simp [hx.2.1, hx.2.2])
  | step_assign f C l r ty k e m b ofs bf v v1 t m' v' hC hl hr hcast hass hty =>
      obtain ⟨lo, h, hCa⟩ := hinv
      have hx := exprOk_lctx_inner hC hCa
      have hlv := lvalue_cases h hl hx.1
      have hv1 := cast_ok h.wf h.mem hcast (rvalue_ok h hr hx.2)
      obtain ⟨a1, a2, a3, a4, a5⟩ := assignLoc_ok h.wf h.mem hass hv1
      exact lctx_ok h hC hCa a1 a2 (Nat.le_of_eq a3.symm) (by rw [a3]; exact a4)
        (a5 _ (hlv.not_protK h))
  | step_assignop f C op l r tyres ty k e m b ofs bf v1 v2 v3 v4 t1 t2 m' v' t
      hC hl hd hr hbin hcast hass hty _ =>
      obtain ⟨lo, h, hCa⟩ := hinv
      have hx := exprOk_lctx_inner hC hCa
      have hlv := lvalue_cases h hl hx.1
      have hv1 := hlv.deref_ok h hd
      have hv3 := binop_ok h.wf h.mem hbin hv1 (rvalue_ok h hr hx.2)
      have hv4 := cast_ok h.wf h.mem hcast hv3
      obtain ⟨a1, a2, a3, a4, a5⟩ := assignLoc_ok h.wf h.mem hass hv4
      exact lctx_ok h hC hCa a1 a2 (Nat.le_of_eq a3.symm) (by rw [a3]; exact a4)
        (a5 _ (hlv.not_protK h))
  | step_assignop_stuck => exact ⟨trivial, fun _ _ _ h2 => by cases h2⟩
  | step_postincr f C id l ty k e m b ofs bf v1 v2 v3 t1 t2 m' v' t
      hC hl hd hincr hcast hass hty _ =>
      obtain ⟨lo, h, hCa⟩ := hinv
      have hx := exprOk_lctx_inner hC hCa
      have hlv := lvalue_cases h hl hx
      subst hty
      have hv1 := hlv.deref_ok h hd
      have hv2 := incrdecr_ok h.wf h.mem hincr hv1
      have hv3 := cast_ok h.wf h.mem hcast hv2
      obtain ⟨a1, a2, a3, a4, a5⟩ := assignLoc_ok h.wf h.mem hass hv3
      exact lctx_ok h hC hCa a1 a2 (Nat.le_of_eq a3.symm) (by rw [a3]; exact hv1)
        (a5 _ (hlv.not_protK h))
  | step_postincr_stuck => exact ⟨trivial, fun _ _ _ h2 => by cases h2⟩
  | step_comma f C r1 r2 ty k e m v hC _ _ =>
      obtain ⟨lo, h, hCa⟩ := hinv
      exact lctx_ok' h hC hCa (exprOk_lctx_inner hC hCa).2
  | step_paren f C r tycast ty k e m v1 v hC hr hcast =>
      obtain ⟨lo, h, hCa⟩ := hinv
      have hx := exprOk_lctx_inner hC hCa
      exact lctx_ok' h hC hCa (cast_ok h.wf h.mem hcast (rvalue_ok h hr hx))
  | step_call f C rf rargs ty k e m targs tres cc vf vargs fd hC _ _ hargs hfind _ =>
      obtain ⟨lo, h, hCa⟩ := hinv
      have hx := exprOk_lctx_inner hC hCa
      refine ⟨⟨h.wf, h.mem, evalSimpleList_ok h hargs hx.2, hge _ _ hfind, rfl,
        m.nextblock, Nat.le_refl _, lo, h.lo_le, h.frame, h.csyn, ?_, h.cont⟩,
        fun _ _ h1 h2 => by cases h1; cases h2; exact Mem.unchangedOn_refl _ _⟩
      intro n' hn' a ha
      exact exprOk_lctx_replace hC (exprOk_mono (fun _ hb => hb) hn' _ hCa) ha
  | step_builtin f C ef tyargs rargs ty k e m vargs t vres m' hC hargs hcall =>
      obtain ⟨lo, h, hCa⟩ := hinv
      have hx := exprOk_lctx_inner hC hCa
      obtain ⟨a1, a2, a3, a4⟩ := externalCall_hides hS ef (protS f e k) _ vargs m t vres m'
        hcall h.wf h.mem (evalSimpleList_ok h hargs hx) (fun b hb => h.prot_lt hb)
        (fun id b hb => h.symb hb)
      exact lctx_ok h hC hCa a1 a2 a4.nextblock a3
        (Mem.unchangedOn_mono a4 fun b _ hb _ => .inr hb)

theorem sstep_ok (hS : ExtHides S) {s s' : CState} {t : Trace}
    (hst : Sstep S ge s t s') (hinv : Inv ge s) : StepOk ge s s' := by
  cases hst with
  | step_do_1 f x k e m =>
      obtain ⟨lo, h, hs⟩ := hinv
      exact stmt_expr_ok h (SameFrames.refl k) h.csyn (stmtSyn_do hs)
  | step_do_2 f v ty k e m =>
      obtain ⟨lo, h, _⟩ := hinv
      exact expr_stmt_ok h (SameFrames.refl k) h.csyn stmtSyn_skip
  | step_seq f s1 s2 k e m =>
      obtain ⟨lo, h, hs⟩ := hinv
      exact stmt_ok h (SameFrames.refl k) ⟨(stmtSyn_seq hs).2, h.csyn⟩ (stmtSyn_seq hs).1
  | step_skip_seq f s k e m =>
      obtain ⟨lo, h, _⟩ := hinv
      exact stmt_ok h (SameFrames.refl k) h.csyn.2 h.csyn.1
  | step_continue_seq f s k e m =>
      obtain ⟨lo, h, hs⟩ := hinv
      exact stmt_ok h (SameFrames.refl k) h.csyn.2 hs
  | step_break_seq f s k e m =>
      obtain ⟨lo, h, hs⟩ := hinv
      exact stmt_ok h (SameFrames.refl k) h.csyn.2 hs
  | step_ifthenelse_1 f a s1 s2 k e m =>
      obtain ⟨lo, h, hs⟩ := hinv
      obtain ⟨h1, h2, h3⟩ := stmtSyn_if hs
      exact stmt_expr_ok h (SameFrames.refl k) ⟨h2, h3, h.csyn⟩ h1
  | step_ifthenelse_2 f v ty s1 s2 k e m b _ =>
      obtain ⟨lo, h, _⟩ := hinv
      exact expr_stmt_ok h (SameFrames.refl k) h.csyn.2.2
        (by cases b; exact h.csyn.2.1; exact h.csyn.1)
  | step_while f x s k e m =>
      obtain ⟨lo, h, hs⟩ := hinv
      obtain ⟨h1, h2⟩ := stmtSyn_while.1 hs
      exact stmt_expr_ok h (SameFrames.refl k) ⟨h1, h2, h.csyn⟩ h1
  | step_while_false f v ty x s k e m _ =>
      obtain ⟨lo, h, _⟩ := hinv
      exact expr_stmt_ok h (SameFrames.refl k) h.csyn.2.2 stmtSyn_skip
  | step_while_true f v ty x s k e m _ =>
      obtain ⟨lo, h, _⟩ := hinv
      exact expr_stmt_ok h (SameFrames.refl k) h.csyn h.csyn.2.1
  | step_skip_or_continue_while f s0 x s k e m _ =>
      obtain ⟨lo, h, _⟩ := hinv
      exact stmt_ok h (SameFrames.refl k) h.csyn.2.2 (stmtSyn_while.2 ⟨h.csyn.1, h.csyn.2.1⟩)
  | step_break_while f x s k e m =>
      obtain ⟨lo, h, _⟩ := hinv
      exact stmt_ok h (SameFrames.refl k) h.csyn.2.2 stmtSyn_skip
  | step_dowhile f a s k e m =>
      obtain ⟨lo, h, hs⟩ := hinv
      obtain ⟨h1, h2⟩ := stmtSyn_dowhile.1 hs
      exact stmt_ok h (SameFrames.refl k) ⟨h1, h2, h.csyn⟩ h2
  | step_skip_or_continue_dowhile f s0 x s k e m _ =>
      obtain ⟨lo, h, _⟩ := hinv
      exact stmt_expr_ok h (SameFrames.refl k) h.csyn h.csyn.1
  | step_dowhile_false f v ty x s k e m _ =>
      obtain ⟨lo, h, _⟩ := hinv
      exact expr_stmt_ok h (SameFrames.refl k) h.csyn.2.2 stmtSyn_skip
  | step_dowhile_true f v ty x s k e m _ =>
      obtain ⟨lo, h, _⟩ := hinv
      exact expr_stmt_ok h (SameFrames.refl k) h.csyn.2.2
        (stmtSyn_dowhile.2 ⟨h.csyn.1, h.csyn.2.1⟩)
  | step_break_dowhile f a s k e m =>
      obtain ⟨lo, h, _⟩ := hinv
      exact stmt_ok h (SameFrames.refl k) h.csyn.2.2 stmtSyn_skip
  | step_for_start f a1 a2 a3 s k e m _ =>
      obtain ⟨lo, h, hs⟩ := hinv
      obtain ⟨h1, h2, h3, h4⟩ := stmtSyn_for.1 hs
      exact stmt_ok h (SameFrames.refl k)
        ⟨stmtSyn_for.2 ⟨stmtSyn_skip, h2, h3, h4⟩, h.csyn⟩ h1
  | step_for f a2 a3 s k e m =>
      obtain ⟨lo, h, hs⟩ := hinv
      obtain ⟨_, h2, h3, h4⟩ := stmtSyn_for.1 hs
      exact stmt_expr_ok h (SameFrames.refl k) ⟨h2, h3, h4, h.csyn⟩ h2
  | step_for_false f v ty a2 a3 s k e m _ =>
      obtain ⟨lo, h, _⟩ := hinv
      exact expr_stmt_ok h (SameFrames.refl k) h.csyn.2.2.2 stmtSyn_skip
  | step_for_true f v ty a2 a3 s k e m _ =>
      obtain ⟨lo, h, _⟩ := hinv
      exact expr_stmt_ok h (SameFrames.refl k) h.csyn h.csyn.2.2.1
  | step_skip_or_continue_for3 f x a2 a3 s k e m _ =>
      obtain ⟨lo, h, _⟩ := hinv
      exact stmt_ok h (SameFrames.refl k) h.csyn h.csyn.2.1
  | step_break_for3 f a2 a3 s k e m =>
      obtain ⟨lo, h, _⟩ := hinv
      exact stmt_ok h (SameFrames.refl k) h.csyn.2.2.2 stmtSyn_skip
  | step_skip_for4 f a2 a3 s k e m =>
      obtain ⟨lo, h, _⟩ := hinv
      exact stmt_ok h (SameFrames.refl k) h.csyn.2.2.2
        (stmtSyn_for.2 ⟨stmtSyn_skip, h.csyn.1, h.csyn.2.1, h.csyn.2.2.1⟩)
  | step_return_0 f k e m m' hfree =>
      obtain ⟨lo, h, _⟩ := hinv
      exact return_ok h (sameFrames_callCont k) hfree (by simp) rfl rfl
  | step_return_1 f x k e m =>
      obtain ⟨lo, h, hs⟩ := hinv
      exact stmt_expr_ok h (SameFrames.refl k) h.csyn (stmtSyn_return hs)
  | step_return_2 f v1 ty k e m v2 m' hcast hfree =>
      obtain ⟨lo, h, hv⟩ := hinv
      have h' : FrameInv ge f e k m lo := h.frames (SameFrames.refl k) h.csyn
      exact return_ok (k := .Kreturn k) h (sameFrames_callCont k) hfree
        (cast_ok h.wf h.mem hcast hv) rfl rfl
  | step_skip_call f k e m m' _ hfree =>
      obtain ⟨lo, h, _⟩ := hinv
      exact return_ok h (SameFrames.refl k) hfree (by simp) rfl rfl
  | step_switch f x sl k e m =>
      obtain ⟨lo, h, hs⟩ := hinv
      obtain ⟨h1, h2⟩ := stmtSyn_switch hs
      exact stmt_expr_ok h (SameFrames.refl k) ⟨h2, h.csyn⟩ h1
  | step_expr_switch f ty sl k e m v n _ =>
      obtain ⟨lo, h, _⟩ := hinv
      exact expr_stmt_ok h (SameFrames.refl k) h.csyn.2 (selectSwitch_syn n h.csyn.1)
  | step_skip_break_switch f x k e m _ =>
      obtain ⟨lo, h, _⟩ := hinv
      exact stmt_ok h (SameFrames.refl k) h.csyn stmtSyn_skip
  | step_continue_switch f k e m =>
      obtain ⟨lo, h, hs⟩ := hinv
      exact stmt_ok h (SameFrames.refl k) h.csyn hs
  | step_label f lbl s k e m =>
      obtain ⟨lo, h, hs⟩ := hinv
      exact stmt_ok h (SameFrames.refl k) h.csyn (stmtSyn_label hs)
  | step_goto f lbl k e m s' k' hfind =>
      obtain ⟨lo, h, _⟩ := hinv
      obtain ⟨h1, h2, h3⟩ := findLabel_ok lbl f.fnBody (callCont k) hfind
        (stmtSyn_body h.frame.body) (contSyn_callCont _ k h.csyn)
      exact stmt_ok h (h3.trans (sameFrames_callCont k)) h2 h1
  | step_internal_function f vargs k m e m1 m2 _ ha hb =>
      obtain ⟨hwf, hok, hargs, hfd, hk, hi, hhi, hcont⟩ := hinv
      obtain ⟨h1, h2, h3⟩ := entry_frameInv hfd ha hb hwf hok hargs hk hhi hcont
      exact ⟨⟨m.nextblock, h1, h2⟩, fun _ _ e1 e2 => by cases e1; cases e2; exact h3⟩
  | step_external_function ef targs tres cc vargs k m vres t m' hcall =>
      obtain ⟨hwf, hok, hargs, _, _, hi, hhi, hcont⟩ := hinv
      obtain ⟨hp, hsy⟩ := contOk_bounds k hcont
      obtain ⟨a1, a2, a3, a4⟩ := externalCall_hides hS ef (protK k) _ vargs m t vres m'
        hcall hwf hok hargs (fun b hb => Nat.lt_of_lt_of_le (hp b hb) hhi)
        (fun id b hb => ⟨Nat.lt_of_lt_of_le (hsy id b hb).1 hhi, (hsy id b hb).2⟩)
      exact ⟨⟨a1, a2, a3, hi, Nat.le_trans hhi a4.nextblock,
        contOk_mono a4.nextblock k (Nat.le_refl _) hcont⟩,
        fun _ _ e1 e2 => by cases e1; cases e2; exact a4⟩
  | step_returnstate v f e C ty k m =>
      obtain ⟨hwf, hok, hv, hi, hhi, lo, hlo, hfr, hcs, hctx, hcont⟩ := hinv
      exact ⟨⟨lo, ⟨hwf, hok, Nat.le_trans hlo hhi, hfr.mono hhi, hcs, hcont⟩,
        hctx m.nextblock (Nat.le_refl _) _ hv⟩,
        fun _ _ e1 e2 => by cases e1; cases e2; exact Mem.unchangedOn_refl _ _⟩

/-- **Preservation**: every Cstrategy step keeps the invariant and leaves the protected
blocks of the frames below unchanged. -/
theorem step_ok (hS : ExtHides S) (hge : GenvOk ge) {s s' : CState} {t : Trace}
    (hst : Cstrategy.Step S ge s t s') (hinv : Inv ge s) : StepOk ge s s' := by
  rcases hst with h | h
  · exact estep_ok hS hge h hinv
  · exact sstep_ok hS h hinv

/-- The invariant holds along every Cstrategy run. -/
theorem star_inv (hS : ExtHides S) (hge : GenvOk ge) {s s' : CState} {t : Trace}
    (hst : Smallstep.Star (Cstrategy.Step S ge) s t s') (hinv : Inv ge s) : Inv ge s' := by
  induction hst with
  | refl => exact hinv
  | step h _ ih => exact ih (step_ok hS hge h hinv).1

end StepLemma

end LocalStore
end CsemDirect
end SafeCompCert
