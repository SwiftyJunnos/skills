/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.LocalStore.Step
import SafeCompCert.CsemDirect.LocalStore.Call

/-!
# Entry invariant: the flat Csem state invariant

The local-store invariant `LocalStore.Inv` protects the blocks of the promotable locals and is
preserved by Cstrategy only: a Csem step may reduce `Evar x` of a promotable `x` to `Eloc b` in an
arbitrary context, which `LocalStore.Inv` forbids.  The facts a call needs at its entry
(`LocalStore.inv_callstate_kstop_iff`: well-formed memory, no cell holding a dangling pointer,
clean arguments, symbols below `nextblock`) do not mention protection, so they follow from the
same invariant with *nothing protected*: the promotion predicate `fun _ => false` (`NoP`) and the
empty protected set (`NoB`).  This file defines that invariant, `FInv`, separately from
`LocalStore.Inv` (whose statements stay unchanged), reusing the local-store vocabulary:

* `XOk n a := ExprOk NoP NoB n a`: every value of the run-time expression `a` points below `n`
  and every `Eloc b` has `b < n`;
* `EnvOk n e`: the blocks of the local environment `e` lie below `n`;
* `FCont n k`: every frame saved in `k` (`Kcall f e C ty k'`) has a checked body (`BodyOk f`), its
  blocks below `n`, statement fragments of its body in `k'` (`ContSyn`) and a pending context `C`
  mapping every `XOk` expression to an `XOk` expression (`KCtxOk`);
* `FInv ge s`: the memory facts (`MemFacts`: `Mem.Wf`, `MemOk NoB`, symbols below `nextblock`),
  the frame facts of the current frame (`FrameFacts`), the statement fragments or the run-time
  expression of the state, the arguments of a call state and the result of a return state.

Shared structural lemmas: monotonicity in `n`, `callCont`, `findLabel` (`findLabel_callCont`), and
replacement in *every* Csem context, l-value contexts included (`xok_ctx_replace`).
-/

namespace SafeCompCert
namespace CsemDirect
namespace EntryInv

open CompCert
open LocalStore
open VerifierWF (exprAll exprlistAll stmtAll labeledAll)

/-! ## Nothing protected -/

/-- The promotion predicate that promotes nothing. -/
abbrev NoP : Ident → Bool := fun _ => false

/-- The empty set of protected blocks. -/
abbrev NoB : Block → Prop := fun _ => False

/-- A run-time expression whose values and locations point below `n`. -/
abbrev XOk (n : Block) (a : Expr) : Prop := ExprOk NoP NoB n a

/-- A run-time expression list whose values and locations point below `n`. -/
abbrev XlOk (n : Block) (al : Exprlist) : Prop := ExprlistOk NoP NoB n al

theorem addrOk_noP (a : Expr) : AddrOk NoP a := by
  cases a <;> first | rfl | trivial

mutual
/-- Forgetting the promotion predicate. -/
theorem exprOk_noP {P : Ident → Bool} {B : Block → Prop} {n : Block} :
    ∀ (a : Expr), ExprOk P B n a → ExprOk NoP B n a
  | .Eval _ _, h => h
  | .Evar _ _, _ => trivial
  | .Esizeof _ _, _ => trivial
  | .Ealignof _ _, _ => trivial
  | .Eloc _ _ _ _, h => h
  | .Efield a _ _, h => exprOk_noP a h
  | .Evalof a _, h => exprOk_noP a h
  | .Ederef a _, h => exprOk_noP a h
  | .Eaddrof a _, h => ⟨addrOk_noP a, exprOk_noP a h.2⟩
  | .Eunop _ a _, h => exprOk_noP a h
  | .Ebinop _ a₁ a₂ _, h => ⟨exprOk_noP a₁ h.1, exprOk_noP a₂ h.2⟩
  | .Ecast a _, h => exprOk_noP a h
  | .Eseqand a₁ a₂ _, h => ⟨exprOk_noP a₁ h.1, exprOk_noP a₂ h.2⟩
  | .Eseqor a₁ a₂ _, h => ⟨exprOk_noP a₁ h.1, exprOk_noP a₂ h.2⟩
  | .Econdition a₁ a₂ a₃ _, h => ⟨exprOk_noP a₁ h.1, exprOk_noP a₂ h.2.1, exprOk_noP a₃ h.2.2⟩
  | .Eassign a₁ a₂ _, h => ⟨exprOk_noP a₁ h.1, exprOk_noP a₂ h.2⟩
  | .Eassignop _ a₁ a₂ _ _, h => ⟨exprOk_noP a₁ h.1, exprOk_noP a₂ h.2⟩
  | .Epostincr _ a _, h => exprOk_noP a h
  | .Ecomma a₁ a₂ _, h => ⟨exprOk_noP a₁ h.1, exprOk_noP a₂ h.2⟩
  | .Ecall a al _, h => ⟨exprOk_noP a h.1, exprlistOk_noP al h.2⟩
  | .Ebuiltin _ _ al _, h => exprlistOk_noP al h
  | .Eparen a _ _, h => exprOk_noP a h

theorem exprlistOk_noP {P : Ident → Bool} {B : Block → Prop} {n : Block} :
    ∀ (al : Exprlist), ExprlistOk P B n al → ExprlistOk NoP B n al
  | .Enil, _ => trivial
  | .Econs a al, h => ⟨exprOk_noP a h.1, exprlistOk_noP al h.2⟩
end

/-- Forgetting the promotion predicate and the protected set. -/
theorem exprOk_flat {P : Ident → Bool} {B : Block → Prop} {n : Block} {a : Expr}
    (h : ExprOk P B n a) : XOk n a :=
  exprOk_noP a (exprOk_mono (fun _ hb => hb.elim) (Nat.le_refl n) a h)

/-- A source expression is `XOk` at every bound. -/
theorem xok_of_syn {P : Ident → Bool} {n : Block} {a : Expr} (h : ExprSyn P a) : XOk n a :=
  exprOk_flat (B := NoB) (exprOk_of_syn h)

theorem xok_mono {n n' : Block} (hn : n ≤ n') {a : Expr} (h : XOk n a) : XOk n' a :=
  exprOk_mono (fun _ hb => hb) hn a h

/-- Plugging an `XOk` expression into any Csem context of an `XOk` expression, l-value contexts
included (no `&x` restriction: nothing is promoted). -/
theorem xok_ctx_replace {n : Block} {k₁ k₂ : Kind} {C : Expr → Expr} (hC : Context k₁ k₂ C) :
    ∀ {a a' : Expr}, XOk n (C a) → XOk n a' → XOk n (C a') := by
  induction hC using Context.rec
    (motive_2 := fun C _ => ∀ {a a' : Expr}, XlOk n (C a) → XOk n a' → XlOk n (C a')) with
  | ctx_top => intro a a' _ h'; exact h'
  | ctx_deref _ _ _ ih => intro a a' h h'; exact ih h h'
  | ctx_field _ _ _ _ ih => intro a a' h h'; exact ih h h'
  | ctx_rvalof _ _ _ ih => intro a a' h h'; exact ih h h'
  | ctx_addrof _ _ _ ih => intro a a' h h'; exact ⟨addrOk_noP _, ih h.2 h'⟩
  | ctx_unop _ _ _ _ ih => intro a a' h h'; exact ih h h'
  | ctx_binop_left _ _ _ _ _ ih => intro a a' h h'; exact ⟨ih h.1 h', h.2⟩
  | ctx_binop_right _ _ _ _ _ ih => intro a a' h h'; exact ⟨h.1, ih h.2 h'⟩
  | ctx_cast _ _ _ ih => intro a a' h h'; exact ih h h'
  | ctx_seqand _ _ _ _ ih => intro a a' h h'; exact ⟨ih h.1 h', h.2⟩
  | ctx_seqor _ _ _ _ ih => intro a a' h h'; exact ⟨ih h.1 h', h.2⟩
  | ctx_condition _ _ _ _ _ ih => intro a a' h h'; exact ⟨ih h.1 h', h.2⟩
  | ctx_assign_left _ _ _ _ ih => intro a a' h h'; exact ⟨ih h.1 h', h.2⟩
  | ctx_assign_right _ _ _ _ ih => intro a a' h h'; exact ⟨h.1, ih h.2 h'⟩
  | ctx_assignop_left _ _ _ _ _ _ ih => intro a a' h h'; exact ⟨ih h.1 h', h.2⟩
  | ctx_assignop_right _ _ _ _ _ _ ih => intro a a' h h'; exact ⟨h.1, ih h.2 h'⟩
  | ctx_postincr _ _ _ _ ih => intro a a' h h'; exact ih h h'
  | ctx_call_left _ _ _ _ ih => intro a a' h h'; exact ⟨ih h.1 h', h.2⟩
  | ctx_call_right _ _ _ _ ih => intro a a' h h'; exact ⟨h.1, ih h.2 h'⟩
  | ctx_builtin _ _ _ _ _ ih => intro a a' h h'; exact ih h h'
  | ctx_comma _ _ _ _ ih => intro a a' h h'; exact ⟨ih h.1 h', h.2⟩
  | ctx_paren _ _ _ _ ih => intro a a' h h'; exact ih h h'
  | ctx_list_head _ _ _ ih => rename_i a a' h h'; exact ⟨ih h.1 h', h.2⟩
  | ctx_list_tail _ _ _ ih => rename_i a a' h h'; exact ⟨h.1, ih h.2 h'⟩

/-! ## Frames and continuations -/

/-- The blocks of the local environment lie below `n`. -/
def EnvOk (n : Block) (e : CEnv) : Prop := ∀ x b ty, e.get x = some (b, ty) → b < n

theorem EnvOk.mono {n n' : Block} {e : CEnv} (h : EnvOk n e) (hn : n ≤ n') : EnvOk n' e :=
  fun x b ty hx => Nat.lt_of_lt_of_le (h x b ty hx) hn

/-- A pending calling context maps `XOk` expressions to `XOk` expressions, at every later
bound. -/
def KCtxOk (n : Block) (C : Expr → Expr) : Prop := ∀ n', n ≤ n' → ∀ a, XOk n' a → XOk n' (C a)

theorem KCtxOk.mono {n n' : Block} {C : Expr → Expr} (h : KCtxOk n C) (hn : n ≤ n') :
    KCtxOk n' C :=
  fun n'' hn'' a ha => h n'' (Nat.le_trans hn hn'') a ha

/-- The frames saved in `k`. -/
def FCont (n : Block) : Cont → Prop
  | .Kstop => True
  | .Kdo k => FCont n k
  | .Kseq _ k => FCont n k
  | .Kifthenelse _ _ k => FCont n k
  | .Kwhile1 _ _ k => FCont n k
  | .Kwhile2 _ _ k => FCont n k
  | .Kdowhile1 _ _ k => FCont n k
  | .Kdowhile2 _ _ k => FCont n k
  | .Kfor2 _ _ _ k => FCont n k
  | .Kfor3 _ _ _ k => FCont n k
  | .Kfor4 _ _ _ k => FCont n k
  | .Kswitch1 _ k => FCont n k
  | .Kswitch2 k => FCont n k
  | .Kreturn k => FCont n k
  | .Kcall f e C _ k =>
      BodyOk f ∧ EnvOk n e ∧ ContSyn (isPromotable f) k ∧ KCtxOk n C ∧ FCont n k

theorem fcont_mono {n n' : Block} (hn : n ≤ n') : ∀ (k : Cont), FCont n k → FCont n' k
  | .Kstop, _ => trivial
  | .Kdo k, h | .Kseq _ k, h | .Kifthenelse _ _ k, h | .Kwhile1 _ _ k, h | .Kwhile2 _ _ k, h
  | .Kdowhile1 _ _ k, h | .Kdowhile2 _ _ k, h | .Kfor2 _ _ _ k, h | .Kfor3 _ _ _ k, h
  | .Kfor4 _ _ _ k, h | .Kswitch1 _ k, h | .Kswitch2 k, h | .Kreturn k, h => fcont_mono hn k h
  | .Kcall _ _ _ _ k, ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2.mono hn, h3, h4.mono hn, fcont_mono hn k h5⟩

theorem fcont_callCont {n : Block} : ∀ (k : Cont), FCont n (callCont k) ↔ FCont n k
  | .Kstop => Iff.rfl
  | .Kdo _ => Iff.rfl
  | .Kseq _ k | .Kifthenelse _ _ k | .Kwhile1 _ _ k | .Kwhile2 _ _ k
  | .Kdowhile1 _ _ k | .Kdowhile2 _ _ k | .Kfor2 _ _ _ k | .Kfor3 _ _ _ k
  | .Kfor4 _ _ _ k | .Kswitch1 _ k | .Kswitch2 k | .Kreturn k => by
      simp only [callCont, FCont]; exact fcont_callCont k
  | .Kcall _ _ _ _ _ => Iff.rfl

mutual
/-- `findLabel` only adds statement continuations on top of the given one. -/
theorem findLabel_callCont (lbl : Label) : ∀ (s : Statement) (k : Cont) {s' : Statement}
    {k' : Cont}, findLabel lbl s k = some (s', k') → callCont k' = callCont k
  | .Ssequence s₁ s₂, k, s', k', h => by
      simp only [findLabel] at h
      split at h
      · rename_i sk h₁
        cases h
        exact findLabel_callCont lbl s₁ (.Kseq s₂ k) h₁
      · exact findLabel_callCont lbl s₂ k h
  | .Sifthenelse _ s₁ s₂, k, s', k', h => by
      simp only [findLabel] at h
      split at h
      · rename_i sk h₁
        cases h
        exact findLabel_callCont lbl s₁ k h₁
      · exact findLabel_callCont lbl s₂ k h
  | .Swhile a s₁, k, s', k', h => by
      simp only [findLabel] at h
      exact findLabel_callCont lbl s₁ (.Kwhile2 a s₁ k) h
  | .Sdowhile a s₁, k, s', k', h => by
      simp only [findLabel] at h
      exact findLabel_callCont lbl s₁ (.Kdowhile1 a s₁ k) h
  | .Sfor a₁ a₂ a₃ s₁, k, s', k', h => by
      simp only [findLabel] at h
      split at h
      · rename_i sk h₁
        cases h
        exact findLabel_callCont lbl a₁ (.Kseq (.Sfor .Sskip a₂ a₃ s₁) k) h₁
      · split at h
        · rename_i sk h₁
          cases h
          exact findLabel_callCont lbl s₁ (.Kfor3 a₂ a₃ s₁ k) h₁
        · exact findLabel_callCont lbl a₃ (.Kfor4 a₂ a₃ s₁ k) h
  | .Sswitch _ ls, k, s', k', h => by
      simp only [findLabel] at h
      exact findLabelLs_callCont lbl ls (.Kswitch2 k) h
  | .Slabel l s₁, k, s', k', h => by
      simp only [findLabel] at h
      split at h
      · cases h; rfl
      · exact findLabel_callCont lbl s₁ k h
  | .Sskip, _, _, _, h | .Sdo _, _, _, _, h | .Sbreak, _, _, _, h
  | .Scontinue, _, _, _, h | .Sreturn _, _, _, _, h | .Sgoto _, _, _, _, h => by
      simp [findLabel] at h

theorem findLabelLs_callCont (lbl : Label) : ∀ (ls : LabeledStatements) (k : Cont)
    {s' : Statement} {k' : Cont}, findLabelLs lbl ls k = some (s', k') → callCont k' = callCont k
  | .LSnil, _, _, _, h => by simp [findLabelLs] at h
  | .LScons _ s ls, k, s', k', h => by
      simp only [findLabelLs] at h
      split at h
      · rename_i sk h₁
        cases h
        exact findLabel_callCont lbl s (.Kseq (seqOfLabeledStatement ls) k) h₁
      · exact findLabelLs_callCont lbl ls k h
end

theorem fcont_findLabel {n : Block} {lbl : Label} {s s' : Statement} {k k' : Cont}
    (h : findLabel lbl s k = some (s', k')) : FCont n k' ↔ FCont n k := by
  rw [← fcont_callCont k', findLabel_callCont lbl s k h, fcont_callCont]

/-! ## The invariant -/

/-- The global symbols lie below `n`. -/
def SymOk (ge : CGenv) (n : Block) : Prop :=
  ∀ id b, Genv.findSymbol ge.genvGenv id = some b → b < n

theorem SymOk.mono {ge : CGenv} {n n' : Block} (h : SymOk ge n) (hn : n ≤ n') : SymOk ge n' :=
  fun id b hb => Nat.lt_of_lt_of_le (h id b hb) hn

/-- The memory facts: well formed, no cell holding a pointer at or beyond `nextblock`, the
global symbols below `nextblock`. -/
structure MemFacts (ge : CGenv) (m : Mem) : Prop where
  wf : Mem.Wf m
  mem : MemOk NoB m
  symb : SymOk ge m.nextblock

/-- The facts of the current frame `(f, e)` with continuation `k`. -/
structure FrameFacts (ge : CGenv) (f : Function) (e : CEnv) (k : Cont) (m : Mem) : Prop where
  mf : MemFacts ge m
  body : BodyOk f
  env : EnvOk m.nextblock e
  csyn : ContSyn (isPromotable f) k
  cont : FCont m.nextblock k

/-- **The flat Csem state invariant.** -/
def FInv (ge : CGenv) : CState → Prop
  | .State f s k e m => FrameFacts ge f e k m ∧ StmtSyn (isPromotable f) s
  | .ExprState f a k e m => FrameFacts ge f e k m ∧ XOk m.nextblock a
  | .Callstate fd args k m =>
      MemFacts ge m ∧ ValsOk NoB m.nextblock args ∧ FunOK fd ∧ isCallCont k = true ∧
        FCont m.nextblock k
  | .Returnstate v k m => MemFacts ge m ∧ ValOk NoB m.nextblock v ∧ FCont m.nextblock k
  | .Stuckstate => True

/-- The flat facts at the entry of a call: the hypothesis `R` of `Transport.ReachCallInv` left
open by the WP pilot (`LocalStore.inv_callstate_kstop_iff` without `FunOK`). -/
def FlatFacts (ge : CGenv) (m : Mem) (args : List Val) : Prop :=
  Mem.Wf m ∧ MemOk (fun _ => False) m ∧ ValsOk (fun _ => False) m.nextblock args ∧
    ∀ id b, Genv.findSymbol ge.genvGenv id = some b → b < m.nextblock

/-- With `FunOK`, the flat facts are exactly the local-store invariant at a `Kstop` call
state. -/
theorem flatFacts_iff_inv {ge : CGenv} {fd : CFundefC} {args : List Val} {m : Mem} :
    FlatFacts ge m args ∧ FunOK fd ↔ LocalStore.Inv ge (.Callstate fd args .Kstop m) := by
  rw [inv_callstate_kstop_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨h1, h2, h3, h5, h4⟩
  · rintro ⟨h1, h2, h3, h5, h4⟩; exact ⟨⟨h1, h2, h3, h4⟩, h5⟩

theorem FrameFacts.update {ge : CGenv} {f : Function} {e : CEnv} {k : Cont} {m m' : Mem}
    (h : FrameFacts ge f e k m) (hwf : Mem.Wf m') (hok : MemOk NoB m')
    (hn : m.nextblock ≤ m'.nextblock) : FrameFacts ge f e k m' where
  mf := ⟨hwf, hok, h.mf.symb.mono hn⟩
  body := h.body
  env := h.env.mono hn
  csyn := h.csyn
  cont := fcont_mono hn k h.cont

end EntryInv
end CsemDirect
end SafeCompCert
