/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.LocalStore.Syntax
import SafeCompCert.CsemDirect.LocalStore.Clean

/-! (Track compile-perf/pilot: the former module `LocalStore.ExprInv` is the first part of this file; the
declarations are unchanged and keep their names.  One module instead of two on the import chain that every
module of the verifier waits for: `docs/agents/compile-perf/pilot.md`, M3.) -/


/-!
# Local store: the run-time expression invariant

`ExprOk P B n a`: every value and every `Eloc` block of the run-time expression `a` is clean
(`ValOk B n`: not a pointer into the protected blocks `B`, nor beyond `n`), and `a` contains
no `&x` with `P x` (`AddrOk`).  Source expressions satisfy it for every `B`, `n`
(`exprOk_of_syn`); it is monotone (`exprOk_mono`); a sub-expression in a reduction context
satisfies it (`exprOk_ctx_inner`), and plugging a satisfying expression into an r-value context
of a satisfying expression keeps it (`exprOk_ctx_replace`).
-/

namespace SafeCompCert
namespace CsemDirect
namespace LocalStore

open CompCert
open VerifierWF (exprAll exprlistAll stmtAll labeledAll)

/-- `&a` is allowed: `a` is not a promotable variable. -/
def AddrOk (P : Ident → Bool) : Expr → Prop
  | .Evar x _ => P x = false
  | _ => True

mutual
/-- The run-time expression invariant. -/
def ExprOk (P : Ident → Bool) (B : Block → Prop) (n : Block) : Expr → Prop
  | .Eval v _ => ValOk B n v
  | .Evar _ _ => True
  | .Esizeof _ _ => True
  | .Ealignof _ _ => True
  | .Eloc b _ _ _ => b < n ∧ ¬ B b
  | .Efield a _ _ => ExprOk P B n a
  | .Evalof a _ => ExprOk P B n a
  | .Ederef a _ => ExprOk P B n a
  | .Eaddrof a _ => AddrOk P a ∧ ExprOk P B n a
  | .Eunop _ a _ => ExprOk P B n a
  | .Ebinop _ a₁ a₂ _ => ExprOk P B n a₁ ∧ ExprOk P B n a₂
  | .Ecast a _ => ExprOk P B n a
  | .Eseqand a₁ a₂ _ => ExprOk P B n a₁ ∧ ExprOk P B n a₂
  | .Eseqor a₁ a₂ _ => ExprOk P B n a₁ ∧ ExprOk P B n a₂
  | .Econdition a₁ a₂ a₃ _ => ExprOk P B n a₁ ∧ ExprOk P B n a₂ ∧ ExprOk P B n a₃
  | .Eassign a₁ a₂ _ => ExprOk P B n a₁ ∧ ExprOk P B n a₂
  | .Eassignop _ a₁ a₂ _ _ => ExprOk P B n a₁ ∧ ExprOk P B n a₂
  | .Epostincr _ a _ => ExprOk P B n a
  | .Ecomma a₁ a₂ _ => ExprOk P B n a₁ ∧ ExprOk P B n a₂
  | .Ecall a al _ => ExprOk P B n a ∧ ExprlistOk P B n al
  | .Ebuiltin _ _ al _ => ExprlistOk P B n al
  | .Eparen a _ _ => ExprOk P B n a

/-- `ExprOk` for every expression of the list. -/
def ExprlistOk (P : Ident → Bool) (B : Block → Prop) (n : Block) : Exprlist → Prop
  | .Enil => True
  | .Econs a al => ExprOk P B n a ∧ ExprlistOk P B n al
end

/-! ## Monotonicity -/

mutual
theorem exprOk_mono {P : Ident → Bool} {B B' : Block → Prop} {n n' : Block}
    (hB : ∀ b, B' b → B b) (hn : n ≤ n') :
    ∀ (a : Expr), ExprOk P B n a → ExprOk P B' n' a
  | .Eval _ _, h => valOk_mono hB hn h
  | .Evar _ _, _ => trivial
  | .Esizeof _ _, _ => trivial
  | .Ealignof _ _, _ => trivial
  | .Eloc _ _ _ _, h => ⟨Nat.lt_of_lt_of_le h.1 hn, fun h' => h.2 (hB _ h')⟩
  | .Efield a _ _, h => exprOk_mono hB hn a h
  | .Evalof a _, h => exprOk_mono hB hn a h
  | .Ederef a _, h => exprOk_mono hB hn a h
  | .Eaddrof a _, h => ⟨h.1, exprOk_mono hB hn a h.2⟩
  | .Eunop _ a _, h => exprOk_mono hB hn a h
  | .Ebinop _ a₁ a₂ _, h => ⟨exprOk_mono hB hn a₁ h.1, exprOk_mono hB hn a₂ h.2⟩
  | .Ecast a _, h => exprOk_mono hB hn a h
  | .Eseqand a₁ a₂ _, h => ⟨exprOk_mono hB hn a₁ h.1, exprOk_mono hB hn a₂ h.2⟩
  | .Eseqor a₁ a₂ _, h => ⟨exprOk_mono hB hn a₁ h.1, exprOk_mono hB hn a₂ h.2⟩
  | .Econdition a₁ a₂ a₃ _, h =>
      ⟨exprOk_mono hB hn a₁ h.1, exprOk_mono hB hn a₂ h.2.1, exprOk_mono hB hn a₃ h.2.2⟩
  | .Eassign a₁ a₂ _, h => ⟨exprOk_mono hB hn a₁ h.1, exprOk_mono hB hn a₂ h.2⟩
  | .Eassignop _ a₁ a₂ _ _, h => ⟨exprOk_mono hB hn a₁ h.1, exprOk_mono hB hn a₂ h.2⟩
  | .Epostincr _ a _, h => exprOk_mono hB hn a h
  | .Ecomma a₁ a₂ _, h => ⟨exprOk_mono hB hn a₁ h.1, exprOk_mono hB hn a₂ h.2⟩
  | .Ecall a al _, h => ⟨exprOk_mono hB hn a h.1, exprlistOk_mono hB hn al h.2⟩
  | .Ebuiltin _ _ al _, h => exprlistOk_mono hB hn al h
  | .Eparen a _ _, h => exprOk_mono hB hn a h

theorem exprlistOk_mono {P : Ident → Bool} {B B' : Block → Prop} {n n' : Block}
    (hB : ∀ b, B' b → B b) (hn : n ≤ n') :
    ∀ (al : Exprlist), ExprlistOk P B n al → ExprlistOk P B' n' al
  | .Enil, _ => trivial
  | .Econs a al, h => ⟨exprOk_mono hB hn a h.1, exprlistOk_mono hB hn al h.2⟩
end

/-! ## Source expressions -/

section Syn

variable {P : Ident → Bool} {B : Block → Prop} {n : Block}

mutual
theorem exprOk_of_all : ∀ (a : Expr), exprAll (synNode P) a = true → ExprOk P B n a
  | .Eval v _, h => by
      cases v <;> simp [exprAll, synNode, noRuntimeNode] at h <;> simp [ExprOk]
  | .Evar _ _, _ => trivial
  | .Esizeof _ _, _ => trivial
  | .Ealignof _ _, _ => trivial
  | .Eloc _ _ _ _, h => by simp [exprAll, synNode, noRuntimeNode] at h
  | .Efield a _ _, h | .Evalof a _, h | .Ederef a _, h | .Eunop _ a _, h | .Ecast a _, h
  | .Epostincr _ a _, h | .Eparen a _ _, h => by
      simp only [exprAll, Bool.and_eq_true] at h
      exact exprOk_of_all a h.2
  | .Eaddrof a _, h => by
      simp only [exprAll, Bool.and_eq_true] at h
      refine ⟨?_, exprOk_of_all a h.2⟩
      cases a with
      | Evar x _ =>
          show P x = false
          have := h.1
          simp only [synNode, noRuntimeNode, Bool.true_and, Bool.not_eq_true'] at this
          exact this
      | _ => trivial
  | .Ebinop _ a₁ a₂ _, h | .Eseqand a₁ a₂ _, h | .Eseqor a₁ a₂ _, h | .Eassign a₁ a₂ _, h
  | .Eassignop _ a₁ a₂ _ _, h | .Ecomma a₁ a₂ _, h => by
      simp only [exprAll, Bool.and_eq_true] at h
      exact ⟨exprOk_of_all a₁ h.2.1, exprOk_of_all a₂ h.2.2⟩
  | .Econdition a₁ a₂ a₃ _, h => by
      simp only [exprAll, Bool.and_eq_true] at h
      exact ⟨exprOk_of_all a₁ h.2.1.1, exprOk_of_all a₂ h.2.1.2, exprOk_of_all a₃ h.2.2⟩
  | .Ecall a al _, h => by
      simp only [exprAll, Bool.and_eq_true] at h
      exact ⟨exprOk_of_all a h.2.1, exprlistOk_of_all al h.2.2⟩
  | .Ebuiltin _ _ al _, h => by
      simp only [exprAll, Bool.and_eq_true] at h
      exact exprlistOk_of_all al h.2

theorem exprlistOk_of_all : ∀ (al : Exprlist), exprlistAll (synNode P) al = true →
    ExprlistOk P B n al
  | .Enil, _ => trivial
  | .Econs a al, h => by
      simp only [exprlistAll, Bool.and_eq_true] at h
      exact ⟨exprOk_of_all a h.1, exprlistOk_of_all al h.2⟩
end

theorem exprOk_of_syn {a : Expr} (h : ExprSyn P a) : ExprOk P B n a := exprOk_of_all a h

end Syn

/-! ## Reduction contexts -/

section Ctx

variable {P : Ident → Bool} {B : Block → Prop} {n : Block}

theorem exprOk_ctx_inner {k₁ k₂ : Kind} {C : Expr → Expr} (hC : Context k₁ k₂ C) :
    ∀ {a : Expr}, ExprOk P B n (C a) → ExprOk P B n a := by
  induction hC using Context.rec
    (motive_2 := fun C _ => ∀ {a : Expr}, ExprlistOk P B n (C a) → ExprOk P B n a) with
  | ctx_top => intro a h; exact h
  | ctx_deref _ _ _ ih => intro a h; exact ih h
  | ctx_field _ _ _ _ ih => intro a h; exact ih h
  | ctx_rvalof _ _ _ ih => intro a h; exact ih h
  | ctx_addrof _ _ _ ih => intro a h; exact ih h.2
  | ctx_unop _ _ _ _ ih => intro a h; exact ih h
  | ctx_binop_left _ _ _ _ _ ih => intro a h; exact ih h.1
  | ctx_binop_right _ _ _ _ _ ih => intro a h; exact ih h.2
  | ctx_cast _ _ _ ih => intro a h; exact ih h
  | ctx_seqand _ _ _ _ ih => intro a h; exact ih h.1
  | ctx_seqor _ _ _ _ ih => intro a h; exact ih h.1
  | ctx_condition _ _ _ _ _ ih => intro a h; exact ih h.1
  | ctx_assign_left _ _ _ _ ih => intro a h; exact ih h.1
  | ctx_assign_right _ _ _ _ ih => intro a h; exact ih h.2
  | ctx_assignop_left _ _ _ _ _ _ ih => intro a h; exact ih h.1
  | ctx_assignop_right _ _ _ _ _ _ ih => intro a h; exact ih h.2
  | ctx_postincr _ _ _ _ ih => intro a h; exact ih h
  | ctx_call_left _ _ _ _ ih => intro a h; exact ih h.1
  | ctx_call_right _ _ _ _ ih => intro a h; exact ih h.2
  | ctx_builtin _ _ _ _ _ ih => intro a h; exact ih h
  | ctx_comma _ _ _ _ ih => intro a h; exact ih h.1
  | ctx_paren _ _ _ _ ih => intro a h; exact ih h
  | ctx_list_head _ _ _ ih => rename_i a h; exact ih h.1
  | ctx_list_tail _ _ _ ih => rename_i a h; exact ih h.2

/-- An l-value context with an r-value hole never puts the hole right under `&`. -/
theorem addrOk_ctx_lv {C : Expr → Expr} (hC : Context .RV .LV C) (x : Expr) :
    AddrOk P (C x) := by
  cases hC <;> trivial

theorem exprOk_ctx_replace {k₂ : Kind} {C : Expr → Expr} (hC : Context .RV k₂ C) :
    ∀ {a a' : Expr}, ExprOk P B n (C a) → ExprOk P B n a' →
      ExprOk P B n (C a') := by
  induction hC using Context.rec
    (motive_2 := fun C _ => ∀ {a a' : Expr}, ExprlistOk P B n (C a) →
      ExprOk P B n a' → ExprlistOk P B n (C a')) with
  | ctx_top => intro a a' _ h'; exact h'
  | ctx_deref _ _ _ ih => intro a a' h h'; exact ih h h'
  | ctx_field _ _ _ _ ih => intro a a' h h'; exact ih h h'
  | ctx_rvalof _ _ _ ih => intro a a' h h'; exact ih h h'
  | ctx_addrof C' _ hC' ih =>
      intro a a' h h'
      exact ⟨addrOk_ctx_lv hC' a', ih h.2 h'⟩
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

/-- The same for Cstrategy's left contexts. -/
theorem exprOk_lctx_replace {C : Expr → Expr} (hC : Cstrategy.Leftcontext .RV .RV C)
    {a a' : Expr} (h : ExprOk P B n (C a)) (h' : ExprOk P B n a') : ExprOk P B n (C a') :=
  exprOk_ctx_replace hC.toContext h h'

theorem exprOk_lctx_inner {C : Expr → Expr} (hC : Cstrategy.Leftcontext .RV .RV C)
    {a : Expr} (h : ExprOk P B n (C a)) : ExprOk P B n a :=
  exprOk_ctx_inner hC.toContext h

end Ctx

end LocalStore
end CsemDirect
end SafeCompCert

-- ===== (former module `LocalStore.Inv`) =====


/-!
# Local store: the state invariant

For a C state, the *protected blocks* are the blocks of the promotable locals
(`isPromotable`) of every active frame: the current frame (`protE f e`) and the frames saved
in the `Kcall` continuations (`protK k`).  `Inv ge s` says:

* the memory is well formed and no cell of it holds a pointer into a protected block or
  beyond `nextblock` (`MemOk`);
* the current frame and every saved frame is well formed (`FrameOk f e lo hi`): its function
  has no run-time form in its body (`BodyOk`), its blocks lie in `[lo, hi)`, the block of a
  promotable local belongs to it alone, and its type is promotable; the frames are stacked by
  increasing block ranges and every global symbol lies below the bottom frame (`ContOk`);
* the statements and expressions still to execute in each frame are fragments of its body
  (`StmtSyn`, `ContSyn`), and the run-time expression being reduced and the pending calling
  contexts of the `Kcall` continuations satisfy the expression invariant (`ExprOk`, `CtxOk`):
  no value of the state points into a protected block of its frame or of a frame below;
* the arguments of a call state and the result of a return state are clean.

Hence a protected block is reachable only through the name of its variable, in its own frame
(`Eval.lvalue_cases`).
-/

namespace SafeCompCert
namespace CsemDirect
namespace LocalStore

open CompCert

/-! ## Protected blocks -/

/-- The blocks of the promotable locals of the frame `(f, e)`. -/
def protE (f : Function) (e : CEnv) (b : Block) : Prop :=
  ∃ x ty, isPromotable f x = true ∧ e.get x = some (b, ty)

/-- The blocks of the promotable locals of the frames saved in `k`. -/
def protK : Cont → Block → Prop
  | .Kstop => fun _ => False
  | .Kdo k => protK k
  | .Kseq _ k => protK k
  | .Kifthenelse _ _ k => protK k
  | .Kwhile1 _ _ k => protK k
  | .Kwhile2 _ _ k => protK k
  | .Kdowhile1 _ _ k => protK k
  | .Kdowhile2 _ _ k => protK k
  | .Kfor2 _ _ _ k => protK k
  | .Kfor3 _ _ _ k => protK k
  | .Kfor4 _ _ _ k => protK k
  | .Kswitch1 _ k => protK k
  | .Kswitch2 k => protK k
  | .Kreturn k => protK k
  | .Kcall f e _ _ k => fun b => protE f e b ∨ protK k b

/-- The protected blocks of a state of frame `(f, e)` and continuation `k`. -/
def protS (f : Function) (e : CEnv) (k : Cont) (b : Block) : Prop := protE f e b ∨ protK k b

theorem protK_callCont : ∀ (k : Cont), protK (callCont k) = protK k
  | .Kstop => rfl
  | .Kdo _ => rfl
  | .Kseq _ k | .Kifthenelse _ _ k | .Kwhile1 _ _ k | .Kwhile2 _ _ k | .Kdowhile1 _ _ k
  | .Kdowhile2 _ _ k | .Kfor2 _ _ _ k | .Kfor3 _ _ _ k | .Kfor4 _ _ _ k | .Kswitch1 _ k
  | .Kswitch2 k | .Kreturn k => by simp only [callCont, protK]; exact protK_callCont k
  | .Kcall _ _ _ _ _ => rfl

/-! ## Statement fragments in the continuation -/

/-- The statements and expressions of `k` up to the first `Kcall` are source fragments. -/
def ContSyn (P : Ident → Bool) : Cont → Prop
  | .Kstop => True
  | .Kdo k => ContSyn P k
  | .Kseq s k => StmtSyn P s ∧ ContSyn P k
  | .Kifthenelse s₁ s₂ k => StmtSyn P s₁ ∧ StmtSyn P s₂ ∧ ContSyn P k
  | .Kwhile1 r s k => ExprSyn P r ∧ StmtSyn P s ∧ ContSyn P k
  | .Kwhile2 r s k => ExprSyn P r ∧ StmtSyn P s ∧ ContSyn P k
  | .Kdowhile1 r s k => ExprSyn P r ∧ StmtSyn P s ∧ ContSyn P k
  | .Kdowhile2 r s k => ExprSyn P r ∧ StmtSyn P s ∧ ContSyn P k
  | .Kfor2 r s₃ s k => ExprSyn P r ∧ StmtSyn P s₃ ∧ StmtSyn P s ∧ ContSyn P k
  | .Kfor3 r s₃ s k => ExprSyn P r ∧ StmtSyn P s₃ ∧ StmtSyn P s ∧ ContSyn P k
  | .Kfor4 r s₃ s k => ExprSyn P r ∧ StmtSyn P s₃ ∧ StmtSyn P s ∧ ContSyn P k
  | .Kswitch1 ls k => LabeledSyn P ls ∧ ContSyn P k
  | .Kswitch2 k => ContSyn P k
  | .Kreturn k => ContSyn P k
  | .Kcall _ _ _ _ _ => True

theorem contSyn_callCont (P : Ident → Bool) : ∀ (k : Cont), ContSyn P k → ContSyn P (callCont k)
  | .Kstop, _ => trivial
  | .Kdo _, h => h
  | .Kseq _ k, h => contSyn_callCont P k h.2
  | .Kifthenelse _ _ k, h => contSyn_callCont P k h.2.2
  | .Kwhile1 _ _ k, h | .Kwhile2 _ _ k, h | .Kdowhile1 _ _ k, h | .Kdowhile2 _ _ k, h =>
      contSyn_callCont P k h.2.2
  | .Kfor2 _ _ _ k, h | .Kfor3 _ _ _ k, h | .Kfor4 _ _ _ k, h => contSyn_callCont P k h.2.2.2
  | .Kswitch1 _ k, h => contSyn_callCont P k h.2
  | .Kswitch2 k, h | .Kreturn k, h => contSyn_callCont P k h
  | .Kcall _ _ _ _ _, _ => trivial

/-! ## Frames -/

/-- A well-formed frame whose blocks lie in `[lo, hi)`. -/
structure FrameOk (f : Function) (e : CEnv) (lo hi : Block) : Prop where
  body : BodyOk f
  range : ∀ x b ty, e.get x = some (b, ty) → lo ≤ b ∧ b < hi
  inj : ∀ x y b ty ty', isPromotable f x = true → e.get x = some (b, ty) →
    e.get y = some (b, ty') → y = x
  ty : ∀ x b ty, isPromotable f x = true → e.get x = some (b, ty) → promotableType ty = true

theorem FrameOk.mono {f : Function} {e : CEnv} {lo hi hi' : Block} (h : FrameOk f e lo hi)
    (hh : hi ≤ hi') : FrameOk f e lo hi' where
  body := h.body
  range := fun x b ty hx => ⟨(h.range x b ty hx).1, Nat.lt_of_lt_of_le (h.range x b ty hx).2 hh⟩
  inj := h.inj
  ty := h.ty

theorem FrameOk.prot {f : Function} {e : CEnv} {lo hi : Block} (h : FrameOk f e lo hi)
    {b : Block} (hb : protE f e b) : lo ≤ b ∧ b < hi := by
  obtain ⟨x, ty, _, hx⟩ := hb
  exact h.range x b ty hx

/-- A pending calling context: plugging a clean expression gives a clean expression, at
every later bound. -/
def CtxOk (P : Ident → Bool) (B : Block → Prop) (n : Block) (C : Expr → Expr) : Prop :=
  ∀ n', n ≤ n' → ∀ a, ExprOk P B n' a → ExprOk P B n' (C a)

theorem CtxOk.mono {P : Ident → Bool} {B : Block → Prop} {n n' : Block} {C : Expr → Expr}
    (h : CtxOk P B n C) (hn : n ≤ n') : CtxOk P B n' C :=
  fun n'' hn'' a ha => h n'' (Nat.le_trans hn hn'') a ha

/-- The frames saved in `k` are well formed, their blocks lie below `hi`, and the global
symbols lie below the bottom frame. -/
def ContOk (ge : CGenv) (n : Block) : Block → Cont → Prop
  | hi, .Kstop => ∀ id b, Genv.findSymbol ge.genvGenv id = some b → b < hi
  | hi, .Kdo k => ContOk ge n hi k
  | hi, .Kseq _ k => ContOk ge n hi k
  | hi, .Kifthenelse _ _ k => ContOk ge n hi k
  | hi, .Kwhile1 _ _ k => ContOk ge n hi k
  | hi, .Kwhile2 _ _ k => ContOk ge n hi k
  | hi, .Kdowhile1 _ _ k => ContOk ge n hi k
  | hi, .Kdowhile2 _ _ k => ContOk ge n hi k
  | hi, .Kfor2 _ _ _ k => ContOk ge n hi k
  | hi, .Kfor3 _ _ _ k => ContOk ge n hi k
  | hi, .Kfor4 _ _ _ k => ContOk ge n hi k
  | hi, .Kswitch1 _ k => ContOk ge n hi k
  | hi, .Kswitch2 k => ContOk ge n hi k
  | hi, .Kreturn k => ContOk ge n hi k
  | hi, .Kcall f e C _ k => ∃ lo, lo ≤ hi ∧ FrameOk f e lo hi ∧ ContSyn (isPromotable f) k ∧
      CtxOk (isPromotable f) (protS f e k) n C ∧ ContOk ge n lo k

theorem contOk_mono {ge : CGenv} {n n' : Block} (hn : n ≤ n') :
    ∀ {hi hi' : Block} (k : Cont), hi ≤ hi' → ContOk ge n hi k → ContOk ge n' hi' k
  | _, _, .Kstop, hh, h => fun id b hb => Nat.lt_of_lt_of_le (h id b hb) hh
  | _, _, .Kdo k, hh, h | _, _, .Kseq _ k, hh, h | _, _, .Kifthenelse _ _ k, hh, h
  | _, _, .Kwhile1 _ _ k, hh, h | _, _, .Kwhile2 _ _ k, hh, h | _, _, .Kdowhile1 _ _ k, hh, h
  | _, _, .Kdowhile2 _ _ k, hh, h | _, _, .Kfor2 _ _ _ k, hh, h | _, _, .Kfor3 _ _ _ k, hh, h
  | _, _, .Kfor4 _ _ _ k, hh, h | _, _, .Kswitch1 _ k, hh, h | _, _, .Kswitch2 k, hh, h
  | _, _, .Kreturn k, hh, h => contOk_mono hn k hh h
  | _, _, .Kcall _ _ _ _ k, hh, ⟨lo, hlo, hf, hs, hc, hk⟩ =>
      ⟨lo, Nat.le_trans hlo hh, hf.mono hh, hs, hc.mono hn, contOk_mono hn k (Nat.le_refl _) hk⟩

theorem contOk_callCont {ge : CGenv} {n : Block} :
    ∀ {hi : Block} (k : Cont), ContOk ge n hi (callCont k) ↔ ContOk ge n hi k
  | _, .Kstop => Iff.rfl
  | _, .Kdo _ => Iff.rfl
  | _, .Kseq _ k | _, .Kifthenelse _ _ k | _, .Kwhile1 _ _ k | _, .Kwhile2 _ _ k
  | _, .Kdowhile1 _ _ k | _, .Kdowhile2 _ _ k | _, .Kfor2 _ _ _ k | _, .Kfor3 _ _ _ k
  | _, .Kfor4 _ _ _ k | _, .Kswitch1 _ k | _, .Kswitch2 k | _, .Kreturn k => by
      simp only [callCont, ContOk]; exact contOk_callCont k
  | _, .Kcall _ _ _ _ _ => Iff.rfl

/-- The protected blocks of the saved frames lie below `hi`; the global symbols too, and they
are not protected. -/
theorem contOk_bounds {ge : CGenv} {n : Block} :
    ∀ {hi : Block} (k : Cont), ContOk ge n hi k →
      (∀ b, protK k b → b < hi) ∧
      (∀ id b, Genv.findSymbol ge.genvGenv id = some b → b < hi ∧ ¬ protK k b)
  | _, .Kstop, h => ⟨fun _ hb => hb.elim, fun id b hb => ⟨h id b hb, fun h => h⟩⟩
  | _, .Kdo k, h | _, .Kseq _ k, h | _, .Kifthenelse _ _ k, h | _, .Kwhile1 _ _ k, h
  | _, .Kwhile2 _ _ k, h | _, .Kdowhile1 _ _ k, h | _, .Kdowhile2 _ _ k, h
  | _, .Kfor2 _ _ _ k, h | _, .Kfor3 _ _ _ k, h | _, .Kfor4 _ _ _ k, h | _, .Kswitch1 _ k, h
  | _, .Kswitch2 k, h | _, .Kreturn k, h => contOk_bounds k h
  | _, .Kcall _ _ _ _ k, ⟨lo, hlo, hf, _, _, hk⟩ => by
      obtain ⟨hp, hs⟩ := contOk_bounds k hk
      refine ⟨fun b hb => ?_, fun id b hb => ?_⟩
      · rcases hb with hb | hb
        · exact (hf.prot hb).2
        · exact Nat.lt_of_lt_of_le (hp b hb) hlo
      · obtain ⟨hlt, hnp⟩ := hs id b hb
        refine ⟨Nat.lt_of_lt_of_le hlt hlo, ?_⟩
        rintro (hb' | hb')
        · exact absurd (hf.prot hb').1 (Nat.not_le.mpr hlt)
        · exact hnp hb'

/-! ## The invariant -/

/-- The invariant of a state of frame `(f, e)`, continuation `k`, memory `m`; the blocks of
the frame lie in `[lo, m.nextblock)`. -/
structure FrameInv (ge : CGenv) (f : Function) (e : CEnv) (k : Cont) (m : Mem) (lo : Block) :
    Prop where
  wf : Mem.Wf m
  mem : MemOk (protS f e k) m
  lo_le : lo ≤ m.nextblock
  frame : FrameOk f e lo m.nextblock
  csyn : ContSyn (isPromotable f) k
  cont : ContOk ge m.nextblock lo k

/-- The local-store invariant of a C state. -/
def Inv (ge : CGenv) : CState → Prop
  | .State f s k e m => ∃ lo, FrameInv ge f e k m lo ∧ StmtSyn (isPromotable f) s
  | .ExprState f a k e m =>
      ∃ lo, FrameInv ge f e k m lo ∧ ExprOk (isPromotable f) (protS f e k) m.nextblock a
  | .Callstate fd args k m =>
      Mem.Wf m ∧ MemOk (protK k) m ∧ ValsOk (protK k) m.nextblock args ∧ FunOK fd ∧
        isCallCont k = true ∧ ∃ hi, hi ≤ m.nextblock ∧ ContOk ge m.nextblock hi k
  | .Returnstate v k m =>
      Mem.Wf m ∧ MemOk (protK k) m ∧ ValOk (protK k) m.nextblock v ∧
        ∃ hi, hi ≤ m.nextblock ∧ ContOk ge m.nextblock hi k
  | .Stuckstate => True

/-! ## Consequences of the frame invariant -/

section FrameFacts

variable {ge : CGenv} {f : Function} {e : CEnv} {k : Cont} {m : Mem} {lo : Block}

/-- Every protected block is valid. -/
theorem FrameInv.prot_lt (h : FrameInv ge f e k m lo) {b : Block} (hb : protS f e k b) :
    b < m.nextblock := by
  rcases hb with hb | hb
  · exact (h.frame.prot hb).2
  · exact Nat.lt_of_lt_of_le ((contOk_bounds k h.cont).1 b hb) h.lo_le

/-- Global symbols are valid and not protected. -/
theorem FrameInv.symb (h : FrameInv ge f e k m lo) {id : Ident} {b : Block}
    (hb : Genv.findSymbol ge.genvGenv id = some b) : b < m.nextblock ∧ ¬ protS f e k b := by
  obtain ⟨hlt, hnp⟩ := (contOk_bounds k h.cont).2 id b hb
  refine ⟨Nat.lt_of_lt_of_le hlt h.lo_le, ?_⟩
  rintro (hb' | hb')
  · exact absurd (h.frame.prot hb').1 (Nat.not_le.mpr hlt)
  · exact hnp hb'

/-- A block of the current environment is protected only as the block of a promotable
variable of the frame. -/
theorem FrameInv.local_cases (h : FrameInv ge f e k m lo) {x : Ident} {b : Block} {ty : CType}
    (hx : e.get x = some (b, ty)) :
    b < m.nextblock ∧ (¬ protS f e k b ∨ isPromotable f x = true) := by
  refine ⟨(h.frame.range x b ty hx).2, ?_⟩
  by_cases hp : isPromotable f x = true
  · exact .inr hp
  · left
    rintro (⟨y, ty', hy, hyb⟩ | hb)
    · have := h.frame.inj y x b ty' ty hy hyb hx
      subst this; exact hp hy
    · have := (contOk_bounds k h.cont).1 b hb
      exact absurd (h.frame.range x b ty hx).1 (Nat.not_le.mpr this)

/-- The blocks of the current environment are not protected by the frames below. -/
theorem FrameInv.local_not_protK (h : FrameInv ge f e k m lo) {x : Ident} {b : Block}
    {ty : CType} (hx : e.get x = some (b, ty)) : ¬ protK k b := by
  intro hb
  have := (contOk_bounds k h.cont).1 b hb
  exact absurd (h.frame.range x b ty hx).1 (Nat.not_le.mpr this)

end FrameFacts

end LocalStore
end CsemDirect
end SafeCompCert
