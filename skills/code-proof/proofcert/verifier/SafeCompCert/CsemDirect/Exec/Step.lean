/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Exec.Basic
import SafeCompCert.CsemDirect.Exec.EvalK

/-!
# Executable Cstrategy, part 2: the deterministic step

Track `csd-exec` (plan `docs/PLAN_CSEM_DIRECT.md`, §2.4, M6).  Written from scratch against the
relations `CompCert.Cstrategy.Estep` and `CompCert.Sstep` of the port.

* `findRedex k a`: the leftmost-innermost non-simple subexpression of `a` in a position of kind
  `k`, with its left reduction context, following `Cstrategy.Leftcontext` (a subexpression
  is skipped exactly when it is simple: it is then evaluated in place by the redex).
  `findRedex_sound`: the context is a `Leftcontext .RV k` and `a` is the context applied to the
  redex.
* `headStep`: the strategy step of one redex (assignment, compound assignment, post-increment,
  `,`, `&&`, `||`, `?:`, cast-paren, call, builtin call), evaluating its simple operands with
  `evalL` / `evalR` / `evalList`.  Volatile accesses are not executed (reads, writes,
  volatile parameters; nor `EF_vload` / `EF_vstore`, which are external calls).
* `exprStep`: a whole simple expression is evaluated in one step (`step_expr`); otherwise the
  redex found by `findRedex .RV` is reduced.
* `valStep`, `stmtStep`, and the call / return cases: the statement steps (`Sstep`).
* `step ge ext : CState → Option (Trace × CState)`.

Main results:

* `step_sound`: `step ge ext s = some (t, s') → Cstrategy.Step S ge s t s'`, for an external-call
  model `ext` sound against `S` (`ExtSound S ext`);
* `step_ne_stuck`: `step` never produces `Stuckstate`;
* `step_plus_csem`: hence (through the port's `Cstrategy.stepSimulationNonstuck`) every step is
  a non-empty sequence of Csem steps, `Plus (CompCert.Step S ge) s t s'`.
* `nextCall_step`: when `nextCall ge s = some (b, ofs)`, the step from `s` is a call of the
  function at block `b` (used to stop a run at the call of a given function).

For the kernel (track compile-perf execkernel), the step functions evaluate the simple expressions with
`evalLM`, `evalRM`, `evalListM`, `derefLocM` and write the memory with `assignLocM`, `allocVarsM`, `bindParamsM`,
`freeListM`, `blocksOfEnvK` (`Exec.EvalK`: recursor-based evaluation, the tree operations of `Exec.KTree`, no well-founded
recursion), each equal to the function of `Exec.Basic` or of the port it replaces.
-/

namespace SafeCompCert.CsemDirect.Exec

open CompCert CompCert.Cstrategy

/-! ## Finding the redex -/

/-- Put the context found in a subexpression under one more constructor. -/
@[inline] def wrapCtx (o : Option ((Expr → Expr) × Expr)) (D : Expr → Expr) :
    Option ((Expr → Expr) × Expr) :=
  match o with
  | some (C, h) => some (fun x => D (C x), h)
  | none => none

/-- Same, for a context found in an argument list. -/
@[inline] def wrapCtxL (o : Option ((Expr → Exprlist) × Expr)) (D : Exprlist → Expr) :
    Option ((Expr → Expr) × Expr) :=
  match o with
  | some (C, h) => some (fun x => D (C x), h)
  | none => none

/-- Same, for a context in the tail or the head of an argument list. -/
@[inline] def wrapCtxLL (o : Option ((Expr → Exprlist) × Expr)) (D : Exprlist → Exprlist) :
    Option ((Expr → Exprlist) × Expr) :=
  match o with
  | some (C, h) => some (fun x => D (C x), h)
  | none => none

@[inline] def wrapCtxH (o : Option ((Expr → Expr) × Expr)) (D : Expr → Exprlist) :
    Option ((Expr → Exprlist) × Expr) :=
  match o with
  | some (C, h) => some (fun x => D (C x), h)
  | none => none

mutual

/-- The leftmost-innermost non-simple subexpression of `a`, at a position of kind `k`, and its
left context.  Redexes are r-values: in an l-value position only `*r` and `r.f` are entered. -/
def findRedex : Kind → Expr → Option ((Expr → Expr) × Expr)
  | .LV, .Ederef r ty => wrapCtx (findRedex .RV r) (fun x => .Ederef x ty)
  | .LV, .Efield r f ty => wrapCtx (findRedex .RV r) (fun x => .Efield x f ty)
  | .LV, _ => none
  | .RV, .Evalof l ty =>
      if Simple l then some (fun x => x, .Evalof l ty)
      else wrapCtx (findRedex .LV l) (fun x => .Evalof x ty)
  | .RV, .Eaddrof l ty => wrapCtx (findRedex .LV l) (fun x => .Eaddrof x ty)
  | .RV, .Eunop op r ty => wrapCtx (findRedex .RV r) (fun x => .Eunop op x ty)
  | .RV, .Ecast r ty => wrapCtx (findRedex .RV r) (fun x => .Ecast x ty)
  | .RV, .Ebinop op r1 r2 ty =>
      if Simple r1 then wrapCtx (findRedex .RV r2) (fun x => .Ebinop op r1 x ty)
      else wrapCtx (findRedex .RV r1) (fun x => .Ebinop op x r2 ty)
  | .RV, .Eseqand r1 r2 ty =>
      if Simple r1 then some (fun x => x, .Eseqand r1 r2 ty)
      else wrapCtx (findRedex .RV r1) (fun x => .Eseqand x r2 ty)
  | .RV, .Eseqor r1 r2 ty =>
      if Simple r1 then some (fun x => x, .Eseqor r1 r2 ty)
      else wrapCtx (findRedex .RV r1) (fun x => .Eseqor x r2 ty)
  | .RV, .Econdition r1 r2 r3 ty =>
      if Simple r1 then some (fun x => x, .Econdition r1 r2 r3 ty)
      else wrapCtx (findRedex .RV r1) (fun x => .Econdition x r2 r3 ty)
  | .RV, .Eassign l r ty =>
      if Simple l then
        if Simple r then some (fun x => x, .Eassign l r ty)
        else wrapCtx (findRedex .RV r) (fun x => .Eassign l x ty)
      else wrapCtx (findRedex .LV l) (fun x => .Eassign x r ty)
  | .RV, .Eassignop op l r tyres ty =>
      if Simple l then
        if Simple r then some (fun x => x, .Eassignop op l r tyres ty)
        else wrapCtx (findRedex .RV r) (fun x => .Eassignop op l x tyres ty)
      else wrapCtx (findRedex .LV l) (fun x => .Eassignop op x r tyres ty)
  | .RV, .Epostincr id l ty =>
      if Simple l then some (fun x => x, .Epostincr id l ty)
      else wrapCtx (findRedex .LV l) (fun x => .Epostincr id x ty)
  | .RV, .Ecomma r1 r2 ty =>
      if Simple r1 then some (fun x => x, .Ecomma r1 r2 ty)
      else wrapCtx (findRedex .RV r1) (fun x => .Ecomma x r2 ty)
  | .RV, .Eparen r tycast ty =>
      if Simple r then some (fun x => x, .Eparen r tycast ty)
      else wrapCtx (findRedex .RV r) (fun x => .Eparen x tycast ty)
  | .RV, .Ecall rf rargs ty =>
      if Simple rf then
        if SimpleList rargs then some (fun x => x, .Ecall rf rargs ty)
        else wrapCtxL (findRedexList rargs) (fun x => .Ecall rf x ty)
      else wrapCtx (findRedex .RV rf) (fun x => .Ecall x rargs ty)
  | .RV, .Ebuiltin ef tyargs rargs ty =>
      if SimpleList rargs then some (fun x => x, .Ebuiltin ef tyargs rargs ty)
      else wrapCtxL (findRedexList rargs) (fun x => .Ebuiltin ef tyargs x ty)
  | .RV, _ => none

/-- The leftmost non-simple argument of a list, and its context. -/
def findRedexList : Exprlist → Option ((Expr → Exprlist) × Expr)
  | .Enil => none
  | .Econs r rl =>
      if Simple r then wrapCtxLL (findRedexList rl) (fun x => .Econs r x)
      else wrapCtxH (findRedex .RV r) (fun x => .Econs x rl)

end

theorem wrapCtx_some {o : Option ((Expr → Expr) × Expr)} {D : Expr → Expr}
    {C : Expr → Expr} {h : Expr} (hw : wrapCtx o D = some (C, h)) :
    ∃ C', o = some (C', h) ∧ C = fun x => D (C' x) := by
  unfold wrapCtx at hw
  split at hw
  · cases hw; exact ⟨_, rfl, rfl⟩
  · cases hw

theorem wrapCtxL_some {o : Option ((Expr → Exprlist) × Expr)} {D : Exprlist → Expr}
    {C : Expr → Expr} {h : Expr} (hw : wrapCtxL o D = some (C, h)) :
    ∃ C', o = some (C', h) ∧ C = fun x => D (C' x) := by
  unfold wrapCtxL at hw
  split at hw
  · cases hw; exact ⟨_, rfl, rfl⟩
  · cases hw

theorem wrapCtxLL_some {o : Option ((Expr → Exprlist) × Expr)} {D : Exprlist → Exprlist}
    {C : Expr → Exprlist} {h : Expr} (hw : wrapCtxLL o D = some (C, h)) :
    ∃ C', o = some (C', h) ∧ C = fun x => D (C' x) := by
  unfold wrapCtxLL at hw
  split at hw
  · cases hw; exact ⟨_, rfl, rfl⟩
  · cases hw

theorem wrapCtxH_some {o : Option ((Expr → Expr) × Expr)} {D : Expr → Exprlist}
    {C : Expr → Exprlist} {h : Expr} (hw : wrapCtxH o D = some (C, h)) :
    ∃ C', o = some (C', h) ∧ C = fun x => D (C' x) := by
  unfold wrapCtxH at hw
  split at hw
  · cases hw; exact ⟨_, rfl, rfl⟩
  · cases hw

set_option maxHeartbeats 1000000 in
mutual

theorem findRedex_sound :
    ∀ (k : Kind) (a : Expr) {C : Expr → Expr} {h : Expr},
      findRedex k a = some (C, h) → Leftcontext .RV k C ∧ a = C h
  | .LV, .Ederef r ty, _, _, hf => by
      simp only [findRedex] at hf
      obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
      obtain ⟨hl, rfl⟩ := findRedex_sound .RV r hC'
      exact ⟨.lctx_deref .RV C' ty hl, rfl⟩
  | .LV, .Efield r f ty, _, _, hf => by
      simp only [findRedex] at hf
      obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
      obtain ⟨hl, rfl⟩ := findRedex_sound .RV r hC'
      exact ⟨.lctx_field .RV C' f ty hl, rfl⟩
  | .LV, .Eval _ _, _, _, hf | .LV, .Evar _ _, _, _, hf | .LV, .Evalof _ _, _, _, hf
  | .LV, .Eaddrof _ _, _, _, hf | .LV, .Eunop _ _ _, _, _, hf | .LV, .Ebinop _ _ _ _, _, _, hf
  | .LV, .Ecast _ _, _, _, hf | .LV, .Eseqand _ _ _, _, _, hf | .LV, .Eseqor _ _ _, _, _, hf
  | .LV, .Econdition _ _ _ _, _, _, hf | .LV, .Esizeof _ _, _, _, hf
  | .LV, .Ealignof _ _, _, _, hf | .LV, .Eassign _ _ _, _, _, hf
  | .LV, .Eassignop _ _ _ _ _, _, _, hf | .LV, .Epostincr _ _ _, _, _, hf
  | .LV, .Ecomma _ _ _, _, _, hf | .LV, .Ecall _ _ _, _, _, hf
  | .LV, .Ebuiltin _ _ _ _, _, _, hf | .LV, .Eloc _ _ _ _, _, _, hf
  | .LV, .Eparen _ _ _, _, _, hf => by simp [findRedex] at hf
  | .RV, .Evalof l ty, _, _, hf => by
      simp only [findRedex] at hf
      split at hf
      · cases hf; exact ⟨.lctx_top .RV, rfl⟩
      · obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
        obtain ⟨hl, rfl⟩ := findRedex_sound .LV l hC'
        exact ⟨.lctx_rvalof .RV C' ty hl, rfl⟩
  | .RV, .Eaddrof l ty, _, _, hf => by
      simp only [findRedex] at hf
      obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
      obtain ⟨hl, rfl⟩ := findRedex_sound .LV l hC'
      exact ⟨.lctx_addrof .RV C' ty hl, rfl⟩
  | .RV, .Eunop op r ty, _, _, hf => by
      simp only [findRedex] at hf
      obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
      obtain ⟨hl, rfl⟩ := findRedex_sound .RV r hC'
      exact ⟨.lctx_unop .RV C' op ty hl, rfl⟩
  | .RV, .Ecast r ty, _, _, hf => by
      simp only [findRedex] at hf
      obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
      obtain ⟨hl, rfl⟩ := findRedex_sound .RV r hC'
      exact ⟨.lctx_cast .RV C' ty hl, rfl⟩
  | .RV, .Ebinop op r1 r2 ty, _, _, hf => by
      simp only [findRedex] at hf
      split at hf
      · rename_i hs
        obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
        obtain ⟨hl, rfl⟩ := findRedex_sound .RV r2 hC'
        exact ⟨.lctx_binop_right .RV C' op r1 ty hs hl, rfl⟩
      · obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
        obtain ⟨hl, rfl⟩ := findRedex_sound .RV r1 hC'
        exact ⟨.lctx_binop_left .RV C' op r2 ty hl, rfl⟩
  | .RV, .Eseqand r1 r2 ty, _, _, hf => by
      simp only [findRedex] at hf
      split at hf
      · cases hf; exact ⟨.lctx_top .RV, rfl⟩
      · obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
        obtain ⟨hl, rfl⟩ := findRedex_sound .RV r1 hC'
        exact ⟨.lctx_seqand .RV C' r2 ty hl, rfl⟩
  | .RV, .Eseqor r1 r2 ty, _, _, hf => by
      simp only [findRedex] at hf
      split at hf
      · cases hf; exact ⟨.lctx_top .RV, rfl⟩
      · obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
        obtain ⟨hl, rfl⟩ := findRedex_sound .RV r1 hC'
        exact ⟨.lctx_seqor .RV C' r2 ty hl, rfl⟩
  | .RV, .Econdition r1 r2 r3 ty, _, _, hf => by
      simp only [findRedex] at hf
      split at hf
      · cases hf; exact ⟨.lctx_top .RV, rfl⟩
      · obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
        obtain ⟨hl, rfl⟩ := findRedex_sound .RV r1 hC'
        exact ⟨.lctx_condition .RV C' r2 r3 ty hl, rfl⟩
  | .RV, .Eassign l r ty, _, _, hf => by
      simp only [findRedex] at hf
      split at hf
      · rename_i hs
        split at hf
        · cases hf; exact ⟨.lctx_top .RV, rfl⟩
        · obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
          obtain ⟨hl, rfl⟩ := findRedex_sound .RV r hC'
          exact ⟨.lctx_assign_right .RV C' l ty hs hl, rfl⟩
      · obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
        obtain ⟨hl, rfl⟩ := findRedex_sound .LV l hC'
        exact ⟨.lctx_assign_left .RV C' r ty hl, rfl⟩
  | .RV, .Eassignop op l r tyres ty, _, _, hf => by
      simp only [findRedex] at hf
      split at hf
      · rename_i hs
        split at hf
        · cases hf; exact ⟨.lctx_top .RV, rfl⟩
        · obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
          obtain ⟨hl, rfl⟩ := findRedex_sound .RV r hC'
          exact ⟨.lctx_assignop_right .RV C' op l tyres ty hs hl, rfl⟩
      · obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
        obtain ⟨hl, rfl⟩ := findRedex_sound .LV l hC'
        exact ⟨.lctx_assignop_left .RV C' op r tyres ty hl, rfl⟩
  | .RV, .Epostincr id l ty, _, _, hf => by
      simp only [findRedex] at hf
      split at hf
      · cases hf; exact ⟨.lctx_top .RV, rfl⟩
      · obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
        obtain ⟨hl, rfl⟩ := findRedex_sound .LV l hC'
        exact ⟨.lctx_postincr .RV C' id ty hl, rfl⟩
  | .RV, .Ecomma r1 r2 ty, _, _, hf => by
      simp only [findRedex] at hf
      split at hf
      · cases hf; exact ⟨.lctx_top .RV, rfl⟩
      · obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
        obtain ⟨hl, rfl⟩ := findRedex_sound .RV r1 hC'
        exact ⟨.lctx_comma .RV C' r2 ty hl, rfl⟩
  | .RV, .Eparen r tycast ty, _, _, hf => by
      simp only [findRedex] at hf
      split at hf
      · cases hf; exact ⟨.lctx_top .RV, rfl⟩
      · obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
        obtain ⟨hl, rfl⟩ := findRedex_sound .RV r hC'
        exact ⟨.lctx_paren .RV C' tycast ty hl, rfl⟩
  | .RV, .Ecall rf rargs ty, _, _, hf => by
      simp only [findRedex] at hf
      split at hf
      · rename_i hs
        split at hf
        · cases hf; exact ⟨.lctx_top .RV, rfl⟩
        · obtain ⟨C', hC', rfl⟩ := wrapCtxL_some hf
          obtain ⟨hl, rfl⟩ := findRedexList_sound rargs hC'
          exact ⟨.lctx_call_right .RV C' rf ty hs hl, rfl⟩
      · obtain ⟨C', hC', rfl⟩ := wrapCtx_some hf
        obtain ⟨hl, rfl⟩ := findRedex_sound .RV rf hC'
        exact ⟨.lctx_call_left .RV C' rargs ty hl, rfl⟩
  | .RV, .Ebuiltin ef tyargs rargs ty, _, _, hf => by
      simp only [findRedex] at hf
      split at hf
      · cases hf; exact ⟨.lctx_top .RV, rfl⟩
      · obtain ⟨C', hC', rfl⟩ := wrapCtxL_some hf
        obtain ⟨hl, rfl⟩ := findRedexList_sound rargs hC'
        exact ⟨.lctx_builtin .RV C' ef tyargs ty hl, rfl⟩
  | .RV, .Eval _ _, _, _, hf | .RV, .Evar _ _, _, _, hf | .RV, .Efield _ _ _, _, _, hf
  | .RV, .Ederef _ _, _, _, hf | .RV, .Esizeof _ _, _, _, hf | .RV, .Ealignof _ _, _, _, hf
  | .RV, .Eloc _ _ _ _, _, _, hf => by simp [findRedex] at hf

theorem findRedexList_sound :
    ∀ (rl : Exprlist) {C : Expr → Exprlist} {h : Expr},
      findRedexList rl = some (C, h) → Leftcontextlist .RV C ∧ rl = C h
  | .Enil, _, _, hf => by simp [findRedexList] at hf
  | .Econs r rl, _, _, hf => by
      simp only [findRedexList] at hf
      split at hf
      · rename_i hs
        obtain ⟨C', hC', rfl⟩ := wrapCtxLL_some hf
        obtain ⟨hl, rfl⟩ := findRedexList_sound rl hC'
        exact ⟨.lctx_list_tail .RV C' r hs hl, rfl⟩
      · obtain ⟨C', hC', rfl⟩ := wrapCtxH_some hf
        obtain ⟨hl, rfl⟩ := findRedex_sound .RV r hC'
        exact ⟨.lctx_list_head .RV C' rl hl, rfl⟩

end

/-! ## The step of one redex -/

/-- The strategy step of the redex `h` found in context `C` of the expression state
`ExprState f (C h) k e m`. -/
def headStep (ge : CGenv) (ext : ExtExec) (f : Function) (C : Expr → Expr) (k : Cont)
    (e : CEnv) (m : Mem) : Expr → Option (Trace × CState)
  | .Eseqand r1 r2 ty =>
      match evalRM ge e m r1 with
      | some v =>
          match boolVal v r1.typeof m with
          | some true => some (E0, .ExprState f (C (.Eparen r2 typeBool ty)) k e m)
          | some false => some (E0, .ExprState f (C (.Eval (.Vint 0) ty)) k e m)
          | none => none
      | none => none
  | .Eseqor r1 r2 ty =>
      match evalRM ge e m r1 with
      | some v =>
          match boolVal v r1.typeof m with
          | some true => some (E0, .ExprState f (C (.Eval (.Vint 1) ty)) k e m)
          | some false => some (E0, .ExprState f (C (.Eparen r2 typeBool ty)) k e m)
          | none => none
      | none => none
  | .Econdition r1 r2 r3 ty =>
      match evalRM ge e m r1 with
      | some v =>
          match boolVal v r1.typeof m with
          | some b => some (E0, .ExprState f (C (.Eparen (if b then r2 else r3) ty ty)) k e m)
          | none => none
      | none => none
  | .Eassign l r ty =>
      if ty == l.typeof then
        match evalLM ge e m l with
        | some (b, ofs, bf) =>
            match evalRM ge e m r with
            | some v =>
                match semCast v r.typeof l.typeof m with
                | some v1 =>
                    match assignLocM ge l.typeof m b ofs v1 bf with
                    | some (m', v') => some (E0, .ExprState f (C (.Eval v' ty)) k e m')
                    | none => none
                | none => none
            | none => none
        | none => none
      else none
  | .Eassignop op l r tyres ty =>
      if ty == l.typeof then
        match evalLM ge e m l with
        | some (b, ofs, bf) =>
            match derefLocM l.typeof m b ofs bf with
            | some v1 =>
                match evalRM ge e m r with
                | some v2 =>
                    match semBinaryOperation ge.genvCenv op v1 l.typeof v2 r.typeof m with
                    | some v3 =>
                        match semCast v3 tyres l.typeof m with
                        | some v4 =>
                            match assignLocM ge l.typeof m b ofs v4 bf with
                            | some (m', v') => some (E0, .ExprState f (C (.Eval v' ty)) k e m')
                            | none => none
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
      else none
  | .Epostincr id l ty =>
      if ty == l.typeof then
        match evalLM ge e m l with
        | some (b, ofs, bf) =>
            match derefLocM ty m b ofs bf with
            | some v1 =>
                match semIncrdecr ge.genvCenv id v1 ty m with
                | some v2 =>
                    match semCast v2 (incrdecrType ty) ty m with
                    | some v3 =>
                        match assignLocM ge ty m b ofs v3 bf with
                        | some (m', _) => some (E0, .ExprState f (C (.Eval v1 ty)) k e m')
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
      else none
  | .Ecomma r1 r2 ty =>
      if ty == r2.typeof then
        match evalRM ge e m r1 with
        | some _ => some (E0, .ExprState f (C r2) k e m)
        | none => none
      else none
  | .Eparen r tycast ty =>
      match evalRM ge e m r with
      | some v1 =>
          match semCast v1 r.typeof tycast m with
          | some v => some (E0, .ExprState f (C (.Eval v ty)) k e m)
          | none => none
      | none => none
  | .Ecall rf rargs ty =>
      match classifyFun rf.typeof with
      | .f targs tres cc =>
          match evalRM ge e m rf with
          | some vf =>
              match evalListM ge e m rargs targs with
              | some vargs =>
                  match Genv.findFunct ge.genvGenv vf with
                  | some fd =>
                      if typeOfFundef fd == .Tfunction targs tres cc then
                        some (E0, .Callstate fd vargs (.Kcall f e C ty k) m)
                      else none
                  | none => none
              | none => none
          | none => none
      | .default => none
  | .Ebuiltin ef tyargs rargs ty =>
      match evalListM ge e m rargs tyargs with
      | some vargs =>
          match ext ef vargs m with
          | some (t, vres, m') => some (t, .ExprState f (C (.Eval vres ty)) k e m')
          | none => none
      | none => none
  | _ => none

theorem headStep_sound {S : ExtSpec} {ge : CGenv} {ext : ExtExec} (hext : ExtSound S ext)
    {f : Function} {C : Expr → Expr} {k : Cont} {e : CEnv} {m : Mem}
    (hC : Leftcontext .RV .RV C) :
    ∀ (h : Expr) {t : Trace} {s' : CState},
      headStep ge ext f C k e m h = some (t, s') →
      Cstrategy.Estep S ge (.ExprState f (C h) k e m) t s'
  | .Eseqand r1 r2 ty, _, _, hs => by
      simp only [headStep] at hs
      split at hs
      · rename_i v hv
        split at hs
        · rename_i hb; cases hs
          exact .step_seqand_true f C r1 r2 ty k e m v hC (evalRM_sound hv) hb
        · rename_i hb; cases hs
          exact .step_seqand_false f C r1 r2 ty k e m v hC (evalRM_sound hv) hb
        · cases hs
      · cases hs
  | .Eseqor r1 r2 ty, _, _, hs => by
      simp only [headStep] at hs
      split at hs
      · rename_i v hv
        split at hs
        · rename_i hb; cases hs
          exact .step_seqor_true f C r1 r2 ty k e m v hC (evalRM_sound hv) hb
        · rename_i hb; cases hs
          exact .step_seqor_false f C r1 r2 ty k e m v hC (evalRM_sound hv) hb
        · cases hs
      · cases hs
  | .Econdition r1 r2 r3 ty, _, _, hs => by
      simp only [headStep] at hs
      split at hs
      · rename_i v hv
        split at hs
        · rename_i b hb; cases hs
          exact .step_condition f C r1 r2 r3 ty k e m v b hC (evalRM_sound hv) hb
        · cases hs
      · cases hs
  | .Eassign l r ty, _, _, hs => by
      simp only [headStep] at hs
      split at hs
      · rename_i hty
        have hty := eq_of_beq hty
        split at hs
        · rename_i b ofs bf hl
          split at hs
          · rename_i v hv
            split at hs
            · rename_i v1 hc
              split at hs
              · rename_i m' v' ha
                cases hs
                exact .step_assign f C l r ty k e m b ofs bf v v1 E0 m' v' hC (evalLM_sound hl)
                  (evalRM_sound hv) hc (assignLocM_sound ha) hty
              · cases hs
            · cases hs
          · cases hs
        · cases hs
      · cases hs
  | .Eassignop op l r tyres ty, _, _, hs => by
      simp only [headStep] at hs
      split at hs
      · rename_i hty
        have hty := eq_of_beq hty
        split at hs
        · rename_i b ofs bf hl
          split at hs
          · rename_i v1 hd
            split at hs
            · rename_i v2 hv
              split at hs
              · rename_i v3 hbin
                split at hs
                · rename_i v4 hc
                  split at hs
                  · rename_i m' v' ha
                    cases hs
                    exact .step_assignop f C op l r tyres ty k e m b ofs bf v1 v2 v3 v4 E0 E0 m'
                      v' E0 hC (evalLM_sound hl) (derefLocM_sound hd) (evalRM_sound hv) hbin
                      hc (assignLocM_sound ha) hty rfl
                  · cases hs
                · cases hs
              · cases hs
            · cases hs
          · cases hs
        · cases hs
      · cases hs
  | .Epostincr id l ty, _, _, hs => by
      simp only [headStep] at hs
      split at hs
      · rename_i hty
        have hty := eq_of_beq hty
        split at hs
        · rename_i b ofs bf hl
          split at hs
          · rename_i v1 hd
            split at hs
            · rename_i v2 hi
              split at hs
              · rename_i v3 hc
                split at hs
                · rename_i m' v' ha
                  cases hs
                  exact .step_postincr f C id l ty k e m b ofs bf v1 v2 v3 E0 E0 m' v' E0 hC
                    (evalLM_sound hl) (derefLocM_sound hd) hi hc (assignLocM_sound ha) hty rfl
                · cases hs
              · cases hs
            · cases hs
          · cases hs
        · cases hs
      · cases hs
  | .Ecomma r1 r2 ty, _, _, hs => by
      simp only [headStep] at hs
      split at hs
      · rename_i hty
        have hty := eq_of_beq hty
        split at hs
        · rename_i v hv
          cases hs
          exact .step_comma f C r1 r2 ty k e m v hC (evalRM_sound hv) hty
        · cases hs
      · cases hs
  | .Eparen r tycast ty, _, _, hs => by
      simp only [headStep] at hs
      split at hs
      · rename_i v1 hv
        split at hs
        · rename_i v hc
          cases hs
          exact .step_paren f C r tycast ty k e m v1 v hC (evalRM_sound hv) hc
        · cases hs
      · cases hs
  | .Ecall rf rargs ty, _, _, hs => by
      simp only [headStep] at hs
      split at hs
      · rename_i targs tres cc hcl
        split at hs
        · rename_i vf hvf
          split at hs
          · rename_i vargs hargs
            split at hs
            · rename_i fd hfd
              split at hs
              · rename_i hty
                cases hs
                exact .step_call f C rf rargs ty k e m targs tres cc vf vargs fd hC hcl
                  (evalRM_sound hvf) (evalListM_sound hargs) hfd (eq_of_beq hty)
              · cases hs
            · cases hs
          · cases hs
        · cases hs
      · cases hs
  | .Ebuiltin ef tyargs rargs ty, _, _, hs => by
      simp only [headStep] at hs
      split at hs
      · rename_i vargs hargs
        split at hs
        · rename_i hx
          cases hs
          exact .step_builtin f C ef tyargs rargs ty k e m vargs _ _ _ hC
            (evalListM_sound hargs) (hext _ _ _ _ _ _ _ hx)
        · cases hs
      · cases hs
  | .Eval _ _, _, _, hs | .Evar _ _, _, _, hs | .Efield _ _ _, _, _, hs
  | .Evalof _ _, _, _, hs | .Ederef _ _, _, _, hs | .Eaddrof _ _, _, _, hs
  | .Eunop _ _ _, _, _, hs | .Ebinop _ _ _ _, _, _, hs | .Ecast _ _, _, _, hs
  | .Esizeof _ _, _, _, hs | .Ealignof _ _, _, _, hs | .Eloc _ _ _ _, _, _, hs => by
      simp [headStep] at hs

/-! ## Expression states -/

/-- A step of an expression state `ExprState f r k e m` whose expression is not a value. -/
def exprStep (ge : CGenv) (ext : ExtExec) (f : Function) (r : Expr) (k : Cont) (e : CEnv)
    (m : Mem) : Option (Trace × CState) :=
  if Simple r then
    match r with
    | .Eval _ _ => none
    | _ =>
        match evalRM ge e m r with
        | some v => some (E0, .ExprState f (.Eval v r.typeof) k e m)
        | none => none
  else
    match findRedex .RV r with
    | some (C, h) => headStep ge ext f C k e m h
    | none => none

theorem exprStep_sound {S : ExtSpec} {ge : CGenv} {ext : ExtExec} (hext : ExtSound S ext)
    {f : Function} {r : Expr} {k : Cont} {e : CEnv} {m : Mem} {t : Trace} {s' : CState}
    (hs : exprStep ge ext f r k e m = some (t, s')) :
    Cstrategy.Estep S ge (.ExprState f r k e m) t s' := by
  unfold exprStep at hs
  split at hs
  · split at hs
    · cases hs
    · rename_i hnv
      split at hs
      · rename_i v hv
        cases hs
        refine .step_expr f r k e m v r.typeof (evalRM_sound hv) ?_ rfl
        cases r <;> simp_all
      · cases hs
  · split at hs
    · rename_i C h hf
      obtain ⟨hC, rfl⟩ := findRedex_sound .RV r hf
      exact headStep_sound hext hC h hs
    · cases hs

/-- The step of an expression state whose expression is the value `v` (statement steps). -/
def valStep (ge : CGenv) (f : Function) (v : Val) (ty : CType) (k : Cont) (e : CEnv)
    (m : Mem) : Option (Trace × CState) :=
  match k with
  | .Kdo k => some (E0, .State f .Sskip k e m)
  | .Kifthenelse s1 s2 k =>
      match boolVal v ty m with
      | some b => some (E0, .State f (if b then s1 else s2) k e m)
      | none => none
  | .Kwhile1 x s k =>
      match boolVal v ty m with
      | some true => some (E0, .State f s (.Kwhile2 x s k) e m)
      | some false => some (E0, .State f .Sskip k e m)
      | none => none
  | .Kdowhile2 x s k =>
      match boolVal v ty m with
      | some true => some (E0, .State f (.Sdowhile x s) k e m)
      | some false => some (E0, .State f .Sskip k e m)
      | none => none
  | .Kfor2 a2 a3 s k =>
      match boolVal v ty m with
      | some true => some (E0, .State f s (.Kfor3 a2 a3 s k) e m)
      | some false => some (E0, .State f .Sskip k e m)
      | none => none
  | .Kreturn k =>
      match semCast v ty f.fnReturn m with
      | some v2 =>
          match freeListM m (blocksOfEnvK ge e) with
          | some m' => some (E0, .Returnstate v2 (callCont k) m')
          | none => none
      | none => none
  | .Kswitch1 sl k =>
      match semSwitchArg v ty with
      | some n => some (E0, .State f (seqOfLabeledStatement (selectSwitch n sl)) (.Kswitch2 k) e m)
      | none => none
  | _ => none

theorem valStep_sound {S : ExtSpec} {ge : CGenv} {f : Function} {v : Val} {ty : CType}
    {k : Cont} {e : CEnv} {m : Mem} {t : Trace} {s' : CState}
    (hs : valStep ge f v ty k e m = some (t, s')) :
    Sstep S ge (.ExprState f (.Eval v ty) k e m) t s' := by
  unfold valStep at hs
  split at hs
  · cases hs; exact .step_do_2 f v ty _ e m
  · split at hs
    · rename_i b hb; cases hs; exact .step_ifthenelse_2 f v ty _ _ _ e m b hb
    · cases hs
  · split at hs
    · rename_i hb; cases hs; exact .step_while_true f v ty _ _ _ e m hb
    · rename_i hb; cases hs; exact .step_while_false f v ty _ _ _ e m hb
    · cases hs
  · split at hs
    · rename_i hb; cases hs; exact .step_dowhile_true f v ty _ _ _ e m hb
    · rename_i hb; cases hs; exact .step_dowhile_false f v ty _ _ _ e m hb
    · cases hs
  · split at hs
    · rename_i hb; cases hs; exact .step_for_true f v ty _ _ _ _ e m hb
    · rename_i hb; cases hs; exact .step_for_false f v ty _ _ _ _ e m hb
    · cases hs
  · split at hs
    · rename_i v2 hc
      split at hs
      · rename_i m' hfree
        rw [freeListM_eq, blocksOfEnvK_eq] at hfree
        cases hs; exact .step_return_2 f v ty _ e m v2 m' hc hfree
      · cases hs
    · cases hs
  · split at hs
    · rename_i n hn; cases hs; exact .step_expr_switch f ty _ _ e m v n hn
    · cases hs
  · cases hs

/-! ## Statement states -/

/-- `s` is `Sskip` (a boolean test, to choose between `step_for` and `step_for_start`). -/
def forInitEmpty : Statement → Bool
  | .Sskip => true
  | _ => false

/-- The test characterises `Sskip`: on every other constructor `forInitEmpty` reduces to `false`
(the steppers use the direction `→`). -/
theorem forInitEmpty_iff {s : Statement} : forInitEmpty s = true ↔ s = .Sskip := by
  constructor
  · cases s
    case Sskip => intro; rfl
    all_goals intro h; exact absurd h Bool.false_ne_true
  · rintro rfl; rfl

theorem forInitEmpty_ne {s : Statement} (h : forInitEmpty s = false) : s ≠ .Sskip := by
  intro hs; subst hs; simp [forInitEmpty] at h

/-- Leaving a function body by falling off its end (`step_skip_call`). -/
@[inline] def skipCall (ge : CGenv) (k : Cont) (e : CEnv) (m : Mem) :
    Option (Trace × CState) :=
  match freeListM m (blocksOfEnvK ge e) with
  | some m' => some (E0, .Returnstate .Vundef k m')
  | none => none

/-- The step of a statement state. -/
def stmtStep (ge : CGenv) (f : Function) (s : Statement) (k : Cont) (e : CEnv) (m : Mem) :
    Option (Trace × CState) :=
  match s, k with
  | .Sskip, .Kseq s k => some (E0, .State f s k e m)
  | .Sskip, .Kwhile2 x s k => some (E0, .State f (.Swhile x s) k e m)
  | .Sskip, .Kdowhile1 x s k => some (E0, .ExprState f x (.Kdowhile2 x s k) e m)
  | .Sskip, .Kfor3 a2 a3 s k => some (E0, .State f a3 (.Kfor4 a2 a3 s k) e m)
  | .Sskip, .Kfor4 a2 a3 s k => some (E0, .State f (.Sfor .Sskip a2 a3 s) k e m)
  | .Sskip, .Kswitch2 k => some (E0, .State f .Sskip k e m)
  | .Sskip, .Kstop => skipCall ge .Kstop e m
  | .Sskip, .Kcall f' e' C ty k => skipCall ge (.Kcall f' e' C ty k) e m
  | .Scontinue, .Kseq _ k => some (E0, .State f .Scontinue k e m)
  | .Scontinue, .Kwhile2 x s k => some (E0, .State f (.Swhile x s) k e m)
  | .Scontinue, .Kdowhile1 x s k => some (E0, .ExprState f x (.Kdowhile2 x s k) e m)
  | .Scontinue, .Kfor3 a2 a3 s k => some (E0, .State f a3 (.Kfor4 a2 a3 s k) e m)
  | .Scontinue, .Kswitch2 k => some (E0, .State f .Scontinue k e m)
  | .Sbreak, .Kseq _ k => some (E0, .State f .Sbreak k e m)
  | .Sbreak, .Kwhile2 _ _ k => some (E0, .State f .Sskip k e m)
  | .Sbreak, .Kdowhile1 _ _ k => some (E0, .State f .Sskip k e m)
  | .Sbreak, .Kfor3 _ _ _ k => some (E0, .State f .Sskip k e m)
  | .Sbreak, .Kswitch2 k => some (E0, .State f .Sskip k e m)
  | .Sdo x, k => some (E0, .ExprState f x (.Kdo k) e m)
  | .Ssequence s1 s2, k => some (E0, .State f s1 (.Kseq s2 k) e m)
  | .Sifthenelse a s1 s2, k => some (E0, .ExprState f a (.Kifthenelse s1 s2 k) e m)
  | .Swhile x s, k => some (E0, .ExprState f x (.Kwhile1 x s k) e m)
  | .Sdowhile a s, k => some (E0, .State f s (.Kdowhile1 a s k) e m)
  | .Sfor a1 a2 a3 s, k =>
      if forInitEmpty a1 then some (E0, .ExprState f a2 (.Kfor2 a2 a3 s k) e m)
      else some (E0, .State f a1 (.Kseq (.Sfor .Sskip a2 a3 s) k) e m)
  | .Sreturn none, k =>
      match freeListM m (blocksOfEnvK ge e) with
      | some m' => some (E0, .Returnstate .Vundef (callCont k) m')
      | none => none
  | .Sreturn (some x), k => some (E0, .ExprState f x (.Kreturn k) e m)
  | .Sswitch x sl, k => some (E0, .ExprState f x (.Kswitch1 sl k) e m)
  | .Slabel _ s, k => some (E0, .State f s k e m)
  | .Sgoto lbl, k =>
      match findLabel lbl f.fnBody (callCont k) with
      | some (s', k') => some (E0, .State f s' k' e m)
      | none => none
  | _, _ => none

theorem skipCall_sound {S : ExtSpec} {ge : CGenv} {f : Function} {k : Cont} {e : CEnv}
    {m : Mem} (hk : isCallCont k = true) {t : Trace} {s' : CState}
    (hs : skipCall ge k e m = some (t, s')) :
    Sstep S ge (.State f .Sskip k e m) t s' := by
  unfold skipCall at hs
  split at hs
  · rename_i m' hfree
    rw [freeListM_eq, blocksOfEnvK_eq] at hfree
    cases hs; exact .step_skip_call f k e m m' hk hfree
  · cases hs

set_option maxHeartbeats 1000000 in
theorem stmtStep_sound {S : ExtSpec} {ge : CGenv} {f : Function} {s : Statement} {k : Cont}
    {e : CEnv} {m : Mem} {t : Trace} {s' : CState}
    (hs : stmtStep ge f s k e m = some (t, s')) :
    Sstep S ge (.State f s k e m) t s' := by
  unfold stmtStep at hs
  split at hs
  · cases hs; exact .step_skip_seq f _ _ e m
  · cases hs; exact .step_skip_or_continue_while f _ _ _ _ e m (.inl rfl)
  · cases hs; exact .step_skip_or_continue_dowhile f _ _ _ _ e m (.inl rfl)
  · cases hs; exact .step_skip_or_continue_for3 f _ _ _ _ _ e m (.inl rfl)
  · cases hs; exact .step_skip_for4 f _ _ _ _ e m
  · cases hs; exact .step_skip_break_switch f _ _ e m (.inl rfl)
  · exact skipCall_sound rfl hs
  · exact skipCall_sound rfl hs
  · cases hs; exact .step_continue_seq f _ _ e m
  · cases hs; exact .step_skip_or_continue_while f _ _ _ _ e m (.inr rfl)
  · cases hs; exact .step_skip_or_continue_dowhile f _ _ _ _ e m (.inr rfl)
  · cases hs; exact .step_skip_or_continue_for3 f _ _ _ _ _ e m (.inr rfl)
  · cases hs; exact .step_continue_switch f _ e m
  · cases hs; exact .step_break_seq f _ _ e m
  · cases hs; exact .step_break_while f _ _ _ e m
  · cases hs; exact .step_break_dowhile f _ _ _ e m
  · cases hs; exact .step_break_for3 f _ _ _ _ e m
  · cases hs; exact .step_skip_break_switch f _ _ e m (.inr rfl)
  · cases hs; exact .step_do_1 f _ _ e m
  · cases hs; exact .step_seq f _ _ _ e m
  · cases hs; exact .step_ifthenelse_1 f _ _ _ _ e m
  · cases hs; exact .step_while f _ _ _ e m
  · cases hs; exact .step_dowhile f _ _ _ e m
  · split at hs
    · rename_i hsk
      cases hs
      rw [forInitEmpty_iff.mp hsk]
      exact .step_for f _ _ _ _ e m
    · rename_i hsk
      cases hs
      exact .step_for_start f _ _ _ _ _ e m (forInitEmpty_ne (by simpa using hsk))
  · split at hs
    · rename_i m' hfree
      rw [freeListM_eq, blocksOfEnvK_eq] at hfree
      cases hs; exact .step_return_0 f _ e m m' hfree
    · cases hs
  · cases hs; exact .step_return_1 f _ _ e m
  · cases hs; exact .step_switch f _ _ _ e m
  · cases hs; exact .step_label f _ _ _ e m
  · split at hs
    · rename_i s'' k' hfl
      cases hs; exact .step_goto f _ _ e m s'' k' hfl
    · cases hs
  · cases hs

/-! ## The step function -/

/-- **The executable Cstrategy step.** -/
def step (ge : CGenv) (ext : ExtExec) : CState → Option (Trace × CState)
  | .State f s k e m => stmtStep ge f s k e m
  | .ExprState f r k e m =>
      match r with
      | .Eval v ty => valStep ge f v ty k e m
      | _ => exprStep ge ext f r k e m
  | .Callstate (.Internal f) vargs k m =>
      if norepet (varNames f.fnParams ++ varNames f.fnVars) then
        match allocVarsM ge emptyEnv m (f.fnParams ++ f.fnVars) with
        | (e, m1) =>
            match bindParamsM ge e m1 f.fnParams vargs with
            | some m2 => some (E0, .State f f.fnBody k e m2)
            | none => none
      else none
  | .Callstate (.External ef _ _ _) vargs k m =>
      match ext ef vargs m with
      | some (t, vres, m') => some (t, .Returnstate vres k m')
      | none => none
  | .Returnstate v (.Kcall f e C ty k) m => some (E0, .ExprState f (C (.Eval v ty)) k e m)
  | _ => none

/-- **Soundness of the executable step**: every step it computes is a step of the port's
deterministic strategy `Cstrategy.Step`. -/
theorem step_sound {S : ExtSpec} {ge : CGenv} {ext : ExtExec} (hext : ExtSound S ext)
    {s : CState} {t : Trace} {s' : CState} (hs : step ge ext s = some (t, s')) :
    Cstrategy.Step S ge s t s' := by
  unfold step at hs
  split at hs
  · exact .inr (stmtStep_sound hs)
  · split at hs
    · exact .inr (valStep_sound hs)
    · exact .inl (exprStep_sound hext hs)
  · split at hs
    · rename_i f vargs k m hnr
      split at hs
      · rename_i e m1 ha
        split at hs
        · rename_i m2 hb
          cases hs
          have hav := allocVars_sound ge emptyEnv m (f.fnParams ++ f.fnVars)
          rw [← allocVarsM_eq, ha] at hav
          exact .inr (.step_internal_function f vargs k m e m1 m2
            (norepet_sound _ hnr) hav (bindParams_sound ge _ _ _ _ (by rwa [bindParamsM_eq] at hb)))
        · cases hs
    · cases hs
  · split at hs
    · rename_i hx
      cases hs
      exact .inr (.step_external_function _ _ _ _ _ _ _ _ _ _ (hext _ _ _ _ _ _ _ hx))
    · cases hs
  · cases hs
    exact .inr (.step_returnstate _ _ _ _ _ _ _)
  · cases hs

theorem headStep_ne_stuck {ge : CGenv} {ext : ExtExec} {f : Function} {C : Expr → Expr}
    {k : Cont} {e : CEnv} {m : Mem} {h : Expr} {t : Trace} {s' : CState}
    (hs : headStep ge ext f C k e m h = some (t, s')) : s' ≠ .Stuckstate := by
  intro hst
  subst hst
  unfold headStep at hs
  repeat (first | (split at hs) | (cases hs))

/-- The executable step never produces `Stuckstate`. -/
theorem step_ne_stuck {ge : CGenv} {ext : ExtExec} {s : CState} {t : Trace} {s' : CState}
    (hs : step ge ext s = some (t, s')) : s' ≠ .Stuckstate := by
  intro hst
  subst hst
  unfold step at hs
  split at hs
  · unfold stmtStep skipCall at hs
    repeat (first | (split at hs) | (cases hs))
  · split at hs
    · unfold valStep at hs
      repeat (first | (split at hs) | (cases hs))
    · unfold exprStep at hs
      split at hs
      · repeat (first | (split at hs) | (cases hs))
      · split at hs
        · exact headStep_ne_stuck hs rfl
        · cases hs
  · repeat (first | (split at hs) | (cases hs))
  · repeat (first | (split at hs) | (cases hs))
  · cases hs
  · cases hs

/-- Every executable step is a non-empty sequence of Csem steps (`Cstrategy` ⊆ `Csem`, the
port's `Cstrategy.stepSimulationNonstuck`). -/
theorem step_plus_csem {S : ExtSpec} {ge : CGenv} {ext : ExtExec} (hext : ExtSound S ext)
    {s : CState} {t : Trace} {s' : CState} (hs : step ge ext s = some (t, s')) :
    Smallstep.Plus (CompCert.Step S ge) s t s' :=
  Cstrategy.stepSimulationNonstuck (step_sound hext hs) (step_ne_stuck hs)

/-! ## Calls -/

/-- If `s` is an expression state whose next step is a call (`step_call`), the block and offset
of the called function pointer. -/
def nextCall (ge : CGenv) : CState → Option (Block × Ptrofs)
  | .ExprState _ r _ e m =>
      if Simple r then none
      else
        match findRedex .RV r with
        | some (_, .Ecall rf _ _) =>
            match evalRM ge e m rf with
            | some (.Vptr b ofs) => some (b, ofs)
            | _ => none
        | _ => none
  | _ => none

/-- When `nextCall ge s = some (b, ofs)`, a step from `s` enters the function at block `b`,
from a caller continuation that is a call continuation, with the empty trace. -/
theorem nextCall_step {ge : CGenv} {ext : ExtExec} {s : CState} {b : Block} {ofs : Ptrofs}
    (hn : nextCall ge s = some (b, ofs)) {t : Trace} {s' : CState}
    (hs : step ge ext s = some (t, s')) :
    t = E0 ∧ ∃ fd args k m, s' = .Callstate fd args k m ∧
      Genv.findFunctPtr ge.genvGenv b = some fd ∧ isCallCont k = true := by
  cases s with
  | ExprState f r k e m =>
      simp only [nextCall] at hn
      split at hn
      · cases hn
      · rename_i hsimp
        split at hn
        · rename_i C rf rargs ty hf
          split at hn
          · rename_i b' ofs' hrf
            simp only [Option.some.injEq, Prod.mk.injEq] at hn
            obtain ⟨rfl, rfl⟩ := hn
            have hstep : step ge ext (.ExprState f r k e m) = exprStep ge ext f r k e m := by
              cases r <;> first | rfl | simp [Simple] at hsimp
            rw [hstep] at hs
            unfold exprStep at hs
            rw [if_neg hsimp, hf] at hs
            simp only [headStep, hrf] at hs
            split at hs
            · split at hs
              · split at hs
                · rename_i fd hfd
                  split at hs
                  · cases hs
                    refine ⟨rfl, fd, _, _, _, rfl, ?_, rfl⟩
                    simp only [Genv.findFunct] at hfd
                    split at hfd
                    · exact hfd
                    · cases hfd
                  · cases hs
                · cases hs
              · cases hs
            · cases hs
          · cases hn
        · cases hn
  | _ => simp [nextCall] at hn

end SafeCompCert.CsemDirect.Exec
