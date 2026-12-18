/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Exec.Step
import SafeCompCert.CsemDirect.WP.Rules

/-!
# `CsemWP`, part 8: simple expressions and redexes found by computation

**Pure expressions** are evaluated in place (`Cstrategy.EvalSimpleRvalue`/`EvalSimpleLvalue`):
`wp_simple` (a whole simple expression, one step).  The lemmas `ev_*` / `lv_*` build the
evaluation derivations from the facts that are exactly Csem's stuck conditions: a variable is
bound (`e.get x`, `Genv.findSymbol`), a load succeeds (`Mem.load`), an operator or a cast is
defined (`semBinaryOperation … = some v`, …).

**Redexes in context.**  The leftmost-innermost non-simple subexpression of an expression and
its left context are computed by the executable `Exec.findRedex` (track `csd-exec`, with its
soundness `Exec.findRedex_sound`).  The rules `wp_*_at` take `Exec.findRedex .RV a = some (C, r)`
(proved by `rfl` on the concrete expression), so that a proof never writes contexts by hand.
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert
open CompCert.Cstrategy
open LocalStore (Inv protS protE protK)

/-! ## Evaluation of simple expressions -/

section Eval

variable {ge : CGenv} {e : CEnv} {m : Mem}

theorem ev_val (v : Val) (ty : CType) : EvalSimpleRvalue ge e m (.Eval v ty) v := .esr_val v ty

/-- A by-value local variable reads its block. -/
theorem ev_local {x : Ident} {ty : CType} {b : Block} {chunk : MemoryChunk} {v : Val}
    (he : e.get x = some (b, ty)) (hacc : accessMode ty = .By_value chunk)
    (hvol : typeIsVolatile ty = false) (hl : Mem.load chunk m b 0 = some v) :
    EvalSimpleRvalue ge e m (.Evalof (.Evar x ty) ty) v :=
  .esr_rvalof b Ptrofs.zero .Full (.Evar x ty) ty v (.esl_var_local x ty b he) rfl hvol
    (.deref_loc_value chunk v hacc hvol hl)

theorem lv_local {x : Ident} {ty : CType} {b : Block} (he : e.get x = some (b, ty)) :
    EvalSimpleLvalue ge e m (.Evar x ty) b Ptrofs.zero .Full :=
  .esl_var_local x ty b he

theorem lv_global {x : Ident} {ty : CType} {b : Block} (he : e.get x = none)
    (hs : Genv.findSymbol ge.genvGenv x = some b) :
    EvalSimpleLvalue ge e m (.Evar x ty) b Ptrofs.zero .Full :=
  .esl_var_global x ty b he hs

theorem lv_deref {r : Expr} {ty : CType} {b : Block} {ofs : Ptrofs}
    (hr : EvalSimpleRvalue ge e m r (.Vptr b ofs)) :
    EvalSimpleLvalue ge e m (.Ederef r ty) b ofs .Full :=
  .esl_deref r ty b ofs hr

theorem lv_field {r : Expr} {fl : Ident} {ty : CType} {b : Block} {ofs : Ptrofs} {id : Ident}
    {co : Composite} {a : Attr} {delta : Int} {bf : Bitfield}
    (hr : EvalSimpleRvalue ge e m r (.Vptr b ofs)) (hty : r.typeof = .Tstruct id a)
    (hco : ge.genvCenv.get id = some co)
    (hoff : fieldOffset ge.genvCenv fl co.coMembers = .OK (delta, bf)) :
    EvalSimpleLvalue ge e m (.Efield r fl ty) b (Ptrofs.add ofs (Ptrofs.repr delta)) bf :=
  .esl_field_struct r fl ty b ofs id co a delta bf hr hty hco hoff

/-- Reading a by-value l-value. -/
theorem ev_load {l : Expr} {ty : CType} {b : Block} {ofs : Ptrofs} {chunk : MemoryChunk} {v : Val}
    (hl : EvalSimpleLvalue ge e m l b ofs .Full) (hty : ty = l.typeof)
    (hacc : accessMode ty = .By_value chunk) (hvol : typeIsVolatile ty = false)
    (hld : Mem.loadv chunk m (.Vptr b ofs) = some v) :
    EvalSimpleRvalue ge e m (.Evalof l ty) v :=
  .esr_rvalof b ofs .Full l ty v hl hty hvol (.deref_loc_value chunk v hacc hvol hld)

/-- Reading an l-value of array type (by reference): its address. -/
theorem ev_ref {l : Expr} {ty : CType} {b : Block} {ofs : Ptrofs}
    (hl : EvalSimpleLvalue ge e m l b ofs .Full) (hty : ty = l.typeof)
    (hacc : accessMode ty = .By_reference) (hvol : typeIsVolatile ty = false) :
    EvalSimpleRvalue ge e m (.Evalof l ty) (.Vptr b ofs) :=
  .esr_rvalof b ofs .Full l ty _ hl hty hvol (.deref_loc_reference hacc)

/-- Reading an l-value of struct type (by copy): its address. -/
theorem ev_copy {l : Expr} {ty : CType} {b : Block} {ofs : Ptrofs}
    (hl : EvalSimpleLvalue ge e m l b ofs .Full) (hty : ty = l.typeof)
    (hacc : accessMode ty = .By_copy) (hvol : typeIsVolatile ty = false) :
    EvalSimpleRvalue ge e m (.Evalof l ty) (.Vptr b ofs) :=
  .esr_rvalof b ofs .Full l ty _ hl hty hvol (.deref_loc_copy hacc)

theorem ev_addrof {l : Expr} {ty : CType} {b : Block} {ofs : Ptrofs}
    (hl : EvalSimpleLvalue ge e m l b ofs .Full) :
    EvalSimpleRvalue ge e m (.Eaddrof l ty) (.Vptr b ofs) :=
  .esr_addrof b ofs l ty hl

theorem ev_unop {op : UnaryOperation} {r : Expr} {ty : CType} {v1 v : Val}
    (hr : EvalSimpleRvalue ge e m r v1) (hop : semUnaryOperation op v1 r.typeof m = some v) :
    EvalSimpleRvalue ge e m (.Eunop op r ty) v :=
  .esr_unop op r ty v1 v hr hop

theorem ev_binop {op : BinaryOperation} {r1 r2 : Expr} {ty : CType} {v1 v2 v : Val}
    (hr1 : EvalSimpleRvalue ge e m r1 v1) (hr2 : EvalSimpleRvalue ge e m r2 v2)
    (hop : semBinaryOperation ge.genvCenv op v1 r1.typeof v2 r2.typeof m = some v) :
    EvalSimpleRvalue ge e m (.Ebinop op r1 r2 ty) v :=
  .esr_binop op r1 r2 ty v1 v2 v hr1 hr2 hop

theorem ev_cast {r : Expr} {ty : CType} {v1 v : Val} (hr : EvalSimpleRvalue ge e m r v1)
    (hc : semCast v1 r.typeof ty m = some v) : EvalSimpleRvalue ge e m (.Ecast r ty) v :=
  .esr_cast ty r v1 v hr hc

theorem evl_nil : EvalSimpleList ge e m .Enil [] [] := .esrl_nil

theorem evl_cons {r : Expr} {rl : Exprlist} {ty : CType} {tyl : List CType} {v v0 : Val}
    {vl : List Val} (hr : EvalSimpleRvalue ge e m r v0) (hc : semCast v0 r.typeof ty m = some v)
    (hrl : EvalSimpleList ge e m rl tyl vl) :
    EvalSimpleList ge e m (.Econs r rl) (ty :: tyl) (v :: vl) :=
  .esrl_cons r rl ty tyl v v0 vl hr hc hrl

end Eval

/-! ## Rules with the redex found by computation -/

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace}
variable {f : Function} {k : Cont} {e : CEnv} {m : Mem}

theorem findRedex_ctx {a : Expr} {C : Expr → Expr} {r : Expr}
    (hf : Exec.findRedex .RV a = some (C, r)) : Leftcontext .RV .RV C ∧ a = C r :=
  Exec.findRedex_sound .RV a hf

/-- **A whole simple expression** is evaluated in one step. -/
theorem wp_simple {r : Expr} {v : Val} (hs : Simple r = true) (hnv : ∀ v ty, r ≠ .Eval v ty)
    (hev : EvalSimpleRvalue c.ge e m r v)
    (hw : Wp c Q n t (.ExprState f (.Eval v r.typeof) k e m)) :
    Wp c Q n t (.ExprState f r k e m) :=
  wp_det (det_expr_simple hs hnv hev) hw

theorem wp_assign_at {a : Expr} {C : Expr → Expr} {l r : Expr} {ty : CType} {b : Block}
    {ofs : Ptrofs} {bf : Bitfield} {v v1 : Val} {m' : Mem} {v' : Val}
    (hf : Exec.findRedex .RV a = some (C, .Eassign l r ty))
    (hl : EvalSimpleLvalue c.ge e m l b ofs bf) (hr : EvalSimpleRvalue c.ge e m r v)
    (hc : semCast v r.typeof l.typeof m = some v1)
    (ha : AssignLoc c.ge l.typeof m b ofs bf v1 E0 m' v') (hvol : typeIsVolatile l.typeof = false)
    (hty : ty = l.typeof) (hw : Wp c Q n t (.ExprState f (C (.Eval v' ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) := by
  obtain ⟨hC, rfl⟩ := findRedex_ctx hf
  exact wp_assign hC hl hr hc ha hvol hty hw

/-- Assignment to a promoted local, with the frame of the other protected blocks. -/
theorem wp_assign_local_at {a : Expr} {C : Expr → Expr} {x : Ident} {r : Expr} {ty tyx : CType}
    {bx : Block} {chunk : MemoryChunk} {v v1 : Val} {m' : Mem}
    (hf : Exec.findRedex .RV a = some (C, .Eassign (.Evar x tyx) r ty))
    (hx : e.get x = some (bx, tyx)) (hm : accessMode tyx = .By_value chunk)
    (hvol : typeIsVolatile tyx = false) (hr : EvalSimpleRvalue c.ge e m r v)
    (hc : semCast v r.typeof tyx m = some v1) (hst : Mem.store chunk m bx 0 v1 = some m')
    (hty : ty = tyx)
    (hw : Mem.UnchangedOn (fun b _ => protS f e k b ∧ b ≠ bx) m m' →
      Wp c Q n t (.ExprState f (C (.Eval v1 ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) := by
  obtain ⟨hC, rfl⟩ := findRedex_ctx hf
  exact wp_assign_local hC hx hm hvol hr hc hst hty hw

/-- Assignment through an l-value that is not a promoted local, with the frame of every
protected block. -/
theorem wp_assign_frame_at {a : Expr} {C : Expr → Expr} {l r : Expr} {ty : CType} {b : Block}
    {ofs : Ptrofs} {bf : Bitfield} {v v1 : Val} {m' : Mem} {v' : Val}
    (hf : Exec.findRedex .RV a = some (C, .Eassign l r ty))
    (hl : EvalSimpleLvalue c.ge e m l b ofs bf) (hr : EvalSimpleRvalue c.ge e m r v)
    (hc : semCast v r.typeof l.typeof m = some v1)
    (ha : AssignLoc c.ge l.typeof m b ofs bf v1 E0 m' v') (hvol : typeIsVolatile l.typeof = false)
    (hty : ty = l.typeof) (hnot : ∀ x ty, l = .Evar x ty → LocalStore.isPromotable f x = false)
    (hw : Mem.UnchangedOn (fun b _ => protS f e k b) m m' →
      Wp c Q n t (.ExprState f (C (.Eval v' ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) := by
  obtain ⟨hC, rfl⟩ := findRedex_ctx hf
  exact wp_assign_frame hC hl hr hc ha hvol hty hnot hw

theorem wp_postincr_at {a : Expr} {C : Expr → Expr} {id : IncrOrDecr} {l : Expr} {ty : CType}
    {b : Block} {ofs : Ptrofs} {bf : Bitfield} {v1 v2 v3 : Val} {m' : Mem} {v' : Val}
    (hf : Exec.findRedex .RV a = some (C, .Epostincr id l ty))
    (hl : EvalSimpleLvalue c.ge e m l b ofs bf) (hd : DerefLoc c.ge ty m b ofs bf E0 v1)
    (hi : semIncrdecr c.ge.genvCenv id v1 ty m = some v2)
    (hc : semCast v2 (incrdecrType ty) ty m = some v3)
    (ha : AssignLoc c.ge ty m b ofs bf v3 E0 m' v') (hvol : typeIsVolatile ty = false)
    (hty : ty = l.typeof) (hw : Wp c Q n t (.ExprState f (C (.Eval v1 ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) := by
  obtain ⟨hC, rfl⟩ := findRedex_ctx hf
  exact wp_det (det_postincr hC hl hd hi hc ha hvol hty) hw

theorem wp_assignop_at {a : Expr} {C : Expr → Expr} {op : BinaryOperation} {l r : Expr}
    {tyres ty : CType} {b : Block} {ofs : Ptrofs} {bf : Bitfield} {v1 v2 v3 v4 : Val}
    {m' : Mem} {v' : Val}
    (hf : Exec.findRedex .RV a = some (C, .Eassignop op l r tyres ty))
    (hl : EvalSimpleLvalue c.ge e m l b ofs bf) (hd : DerefLoc c.ge l.typeof m b ofs bf E0 v1)
    (hr : EvalSimpleRvalue c.ge e m r v2)
    (hop : semBinaryOperation c.ge.genvCenv op v1 l.typeof v2 r.typeof m = some v3)
    (hc : semCast v3 tyres l.typeof m = some v4)
    (ha : AssignLoc c.ge l.typeof m b ofs bf v4 E0 m' v') (hvol : typeIsVolatile l.typeof = false)
    (hty : ty = l.typeof) (hw : Wp c Q n t (.ExprState f (C (.Eval v' ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) := by
  obtain ⟨hC, rfl⟩ := findRedex_ctx hf
  exact wp_det (det_assignop hC hl hd hr hop hc ha hvol hty) hw

theorem wp_comma_at {a : Expr} {C : Expr → Expr} {r1 r2 : Expr} {ty : CType} {v : Val}
    (hf : Exec.findRedex .RV a = some (C, .Ecomma r1 r2 ty))
    (hr : EvalSimpleRvalue c.ge e m r1 v) (hty : ty = r2.typeof)
    (hw : Wp c Q n t (.ExprState f (C r2) k e m)) : Wp c Q n t (.ExprState f a k e m) := by
  obtain ⟨hC, rfl⟩ := findRedex_ctx hf
  exact wp_det (det_comma hC hr hty) hw

theorem wp_paren_at {a : Expr} {C : Expr → Expr} {r : Expr} {tycast ty : CType} {v1 v : Val}
    (hf : Exec.findRedex .RV a = some (C, .Eparen r tycast ty))
    (hr : EvalSimpleRvalue c.ge e m r v1) (hc : semCast v1 r.typeof tycast m = some v)
    (hw : Wp c Q n t (.ExprState f (C (.Eval v ty)) k e m)) : Wp c Q n t (.ExprState f a k e m) := by
  obtain ⟨hC, rfl⟩ := findRedex_ctx hf
  exact wp_det (det_paren hC hr hc) hw

theorem wp_seqand_at {a : Expr} {C : Expr → Expr} {r1 r2 : Expr} {ty : CType} {v : Val}
    {b : Bool} (hf : Exec.findRedex .RV a = some (C, .Eseqand r1 r2 ty))
    (hr : EvalSimpleRvalue c.ge e m r1 v) (hb : boolVal v r1.typeof m = some b)
    (hw : Wp c Q n t (.ExprState f (C (if b then .Eparen r2 typeBool ty else .Eval (.Vint 0) ty))
      k e m)) : Wp c Q n t (.ExprState f a k e m) := by
  obtain ⟨hC, rfl⟩ := findRedex_ctx hf
  cases b
  · exact wp_det (det_seqand_false hC hr hb) hw
  · exact wp_det (det_seqand_true hC hr hb) hw

theorem wp_seqor_at {a : Expr} {C : Expr → Expr} {r1 r2 : Expr} {ty : CType} {v : Val}
    {b : Bool} (hf : Exec.findRedex .RV a = some (C, .Eseqor r1 r2 ty))
    (hr : EvalSimpleRvalue c.ge e m r1 v) (hb : boolVal v r1.typeof m = some b)
    (hw : Wp c Q n t (.ExprState f (C (if b then .Eval (.Vint 1) ty else .Eparen r2 typeBool ty))
      k e m)) : Wp c Q n t (.ExprState f a k e m) := by
  obtain ⟨hC, rfl⟩ := findRedex_ctx hf
  cases b
  · exact wp_det (det_seqor_false hC hr hb) hw
  · exact wp_det (det_seqor_true hC hr hb) hw

theorem wp_condition_at {a : Expr} {C : Expr → Expr} {r1 r2 r3 : Expr} {ty : CType} {v : Val}
    {b : Bool} (hf : Exec.findRedex .RV a = some (C, .Econdition r1 r2 r3 ty))
    (hr : EvalSimpleRvalue c.ge e m r1 v) (hb : boolVal v r1.typeof m = some b)
    (hw : Wp c Q n t (.ExprState f (C (.Eparen (if b then r2 else r3) ty ty)) k e m)) :
    Wp c Q n t (.ExprState f a k e m) := by
  obtain ⟨hC, rfl⟩ := findRedex_ctx hf
  exact wp_det (det_condition hC hr hb) hw

/-- **A call** in an expression: the callee's call state with the caller's frame `Kcall`. -/
theorem wp_call_at {a : Expr} {C : Expr → Expr} {rf : Expr} {rargs : Exprlist} {ty : CType}
    {targs : List CType} {tres : CType} {cconv : CallingConvention} {vf : Val}
    {vargs : List Val} {fd : CFundefC}
    (hf : Exec.findRedex .RV a = some (C, .Ecall rf rargs ty))
    (hcl : classifyFun rf.typeof = .f targs tres cconv)
    (hrf : EvalSimpleRvalue c.ge e m rf vf) (hargs : EvalSimpleList c.ge e m rargs targs vargs)
    (hfd : Genv.findFunct c.ge.genvGenv vf = some fd)
    (hty : typeOfFundef fd = .Tfunction targs tres cconv)
    (hw : Wp c Q n t (.Callstate fd vargs (.Kcall f e C ty k) m)) :
    Wp c Q n t (.ExprState f a k e m) := by
  obtain ⟨hC, rfl⟩ := findRedex_ctx hf
  exact wp_det (det_call hC hcl hrf hargs hfd hty) hw

/-- **The return of a callee** to the caller's context. -/
theorem wp_return_to {v : Val} {C : Expr → Expr} {ty : CType}
    (hw : Wp c Q n t (.ExprState f (C (.Eval v ty)) k e m)) :
    Wp c Q n t (.Returnstate v (.Kcall f e C ty k) m) :=
  wp_det det_returnstate hw

end WP
end CsemDirect
end SafeCompCert
