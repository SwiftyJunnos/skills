/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.Cstrategy

/-!
# Executable Cstrategy, part 1: locations, simple expressions, function entry

Track `csd-exec` (plan `docs/PLAN_CSEM_DIRECT.md`, §2.4, milestone M6).  Written from scratch
against the relational definitions of the port (`CsemRel`, `Cstrategy`); no interpreter code
was consulted.

Executable counterparts, each with a soundness theorem against the relation of the port:

* `ExtExec`: an executable model of external calls; `ExtSound S ext`: every result it computes
  is a transition of `externalCall S` (for every symbol environment).
* `derefLoc` / `assignLoc` (non-volatile accesses only) ⊆ `DerefLoc` / `AssignLoc` with the
  empty trace (`derefLoc_sound`, `assignLoc_sound`).
* `evalL` / `evalR` / `evalList` ⊆ `Cstrategy.EvalSimpleLvalue` / `EvalSimpleRvalue` /
  `EvalSimpleList` (`evalL_sound`, `evalR_sound`, `evalList_sound`).
* `allocVars`, `bindParams`, `norepet` ⊆ `AllocVariables`, `BindParameters`, `ListNorepet`.

Every definition of this module is structurally recursive (none uses well-founded recursion),
so that the kernel can evaluate it (`decide`, `rfl`); some port functions they call are
well-founded (`PTree.set`, `Mem.rangePerm` under `Mem.store`/`free`/`loadbytes`/`storebytes`,
`Genv.storeZeros` under `Genv.initMem`; see the journal for their kernel cost).  The functions are partial: `none` means "not handled"
(volatile accesses, ill-formed expressions, undefined operations); soundness is the only
property claimed.
-/

namespace SafeCompCert.CsemDirect.Exec

open CompCert CompCert.Cstrategy

/-! ## External calls -/

/-- An executable model of external calls: result trace, value and memory, or `none`. -/
abbrev ExtExec := ExternalFunction → List Val → Mem → Option (Trace × Val × Mem)

/-- `ext` computes only transitions of `externalCall S`, for every symbol environment. -/
def ExtSound (S : ExtSpec) (ext : ExtExec) : Prop :=
  ∀ (ge : Senv) (ef : ExternalFunction) (vargs : List Val) (m : Mem) (t : Trace) (v : Val)
    (m' : Mem), ext ef vargs m = some (t, v, m') → externalCall S ef ge vargs m t v m'

/-- No external call is executed. -/
def noExt : ExtExec := fun _ _ _ => none

theorem noExt_sound (S : ExtSpec) : ExtSound S noExt := by
  intro _ _ _ _ _ _ _ h
  cases h

/-! ## Bitfields -/

/-- Executable `LoadBitfield`. -/
def loadBitfield (ty : CType) (sz : Intsize) (sg : Signedness) (pos width : Int) (m : Mem)
    (addr : Val) : Option Val :=
  match ty with
  | .Tint sz' sg1 _ =>
      if sz' = sz ∧ 0 ≤ pos ∧ 0 < width ∧ width ≤ bitsizeIntsize sz ∧
          pos + width ≤ bitsizeCarrier sz ∧
          sg1 = (if width < bitsizeIntsize sz then Signedness.Signed else sg) then
        match Mem.loadv (chunkForCarrier sz) m addr with
        | some (.Vint c) => some (.Vint (bitfieldExtract sz sg pos width c))
        | _ => none
      else none
  | _ => none

theorem loadBitfield_sound {ty : CType} {sz : Intsize} {sg : Signedness} {pos width : Int}
    {m : Mem} {addr v : Val} (h : loadBitfield ty sz sg pos width m addr = some v) :
    LoadBitfield ty sz sg pos width m addr v := by
  unfold loadBitfield at h
  split at h
  · rename_i sz' sg1 attr
    by_cases hc : sz' = sz ∧ 0 ≤ pos ∧ 0 < width ∧ width ≤ bitsizeIntsize sz ∧
        pos + width ≤ bitsizeCarrier sz ∧
        sg1 = (if width < bitsizeIntsize sz then Signedness.Signed else sg)
    · rw [if_pos hc] at h
      obtain ⟨hsz, h1, h2, h3, h4, h5⟩ := hc
      subst hsz
      cases hl : Mem.loadv (chunkForCarrier sz') m addr with
      | none => simp [hl] at h
      | some w =>
          simp only [hl] at h
          cases w <;> try cases h
          rename_i c
          exact .load_bitfield_intro sz' sg1 attr sg pos width m addr c h1 h2 h3 h4 h5 hl
    · rw [if_neg hc] at h; cases h
  · cases h

/-- Executable `StoreBitfield`: the new memory and the value of the assignment. -/
def storeBitfield (ty : CType) (sz : Intsize) (sg : Signedness) (pos width : Int) (m : Mem)
    (addr v : Val) : Option (Mem × Val) :=
  match ty, v with
  | .Tint sz' sg1 _, .Vint n =>
      if sz' = sz ∧ 0 ≤ pos ∧ 0 < width ∧ width ≤ bitsizeIntsize sz ∧
          pos + width ≤ bitsizeCarrier sz ∧
          sg1 = (if width < bitsizeIntsize sz then Signedness.Signed else sg) then
        match Mem.loadv (chunkForCarrier sz) m addr with
        | some (.Vint c) =>
            match Mem.storev (chunkForCarrier sz) m addr
                (.Vint (Wrd.bitfieldInsert (firstBit sz pos width) width c n)) with
            | some m' => some (m', .Vint (bitfieldNormalize sz sg width n))
            | none => none
        | _ => none
      else none
  | _, _ => none

theorem storeBitfield_sound {ty : CType} {sz : Intsize} {sg : Signedness} {pos width : Int}
    {m : Mem} {addr v : Val} {m' : Mem} {v' : Val}
    (h : storeBitfield ty sz sg pos width m addr v = some (m', v')) :
    StoreBitfield ty sz sg pos width m addr v m' v' := by
  unfold storeBitfield at h
  split at h
  · rename_i sz' sg1 attr n
    by_cases hc : sz' = sz ∧ 0 ≤ pos ∧ 0 < width ∧ width ≤ bitsizeIntsize sz ∧
        pos + width ≤ bitsizeCarrier sz ∧
        sg1 = (if width < bitsizeIntsize sz then Signedness.Signed else sg)
    · rw [if_pos hc] at h
      obtain ⟨hsz, h1, h2, h3, h4, h5⟩ := hc
      subst hsz
      cases hl : Mem.loadv (chunkForCarrier sz') m addr with
      | none => simp [hl] at h
      | some w =>
          simp only [hl] at h
          cases w <;> try cases h
          rename_i c
          simp only at h
          cases hs : Mem.storev (chunkForCarrier sz') m addr
              (.Vint (Wrd.bitfieldInsert (firstBit sz' pos width) width c n)) with
          | none => simp [hs] at h
          | some m'' =>
              simp only [hs] at h
              cases h
              exact .store_bitfield_intro sz' sg1 attr sg pos width m addr c n _ h1 h2 h3 h4
                h5 hl hs
    · rw [if_neg hc] at h; cases h
  · cases h

/-! ## Reading and writing a location -/

/-- Executable `DerefLoc` for non-volatile accesses (empty trace). -/
def derefLoc (ty : CType) (m : Mem) (b : Block) (ofs : Ptrofs) : Bitfield → Option Val
  | .Full =>
      match accessMode ty with
      | .By_value chunk => if typeIsVolatile ty then none else Mem.loadv chunk m (.Vptr b ofs)
      | .By_reference => some (.Vptr b ofs)
      | .By_copy => some (.Vptr b ofs)
      | .By_nothing => none
  | .Bits sz sg pos width => loadBitfield ty sz sg pos width m (.Vptr b ofs)

theorem derefLoc_sound {ge : CGenv} {ty : CType} {m : Mem} {b : Block} {ofs : Ptrofs}
    {bf : Bitfield} {v : Val} (h : derefLoc ty m b ofs bf = some v) :
    DerefLoc ge ty m b ofs bf E0 v := by
  cases bf with
  | Full =>
      simp only [derefLoc] at h
      split at h
      · rename_i chunk hacc
        cases hv : typeIsVolatile ty
        · simp only [hv] at h
          exact .deref_loc_value chunk v hacc hv h
        · rw [hv] at h; cases h
      · rename_i hacc; cases h; exact .deref_loc_reference hacc
      · rename_i hacc; cases h; exact .deref_loc_copy hacc
      · cases h
  | Bits sz sg pos width =>
      exact .deref_loc_bitfield sz sg pos width v (loadBitfield_sound h)

/-- Executable `AssignLoc` for non-volatile accesses (empty trace): the new memory and the
value of the assignment. -/
def assignLoc (ge : CGenv) (ty : CType) (m : Mem) (b : Block) (ofs : Ptrofs) (v : Val) :
    Bitfield → Option (Mem × Val)
  | .Full =>
      match accessMode ty with
      | .By_value chunk =>
          if typeIsVolatile ty then none
          else match Mem.storev chunk m (.Vptr b ofs) v with
            | some m' => some (m', v)
            | none => none
      | .By_copy =>
          match v with
          | .Vptr b' ofs' =>
              if zdivides (alignofBlockcopy ge.genvCenv ty) (Ptrofs.unsigned ofs') = true ∧
                  zdivides (alignofBlockcopy ge.genvCenv ty) (Ptrofs.unsigned ofs) = true ∧
                  (b' ≠ b ∨ Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs
                    ∨ Ptrofs.unsigned ofs' + sizeof ge.genvCenv ty ≤ Ptrofs.unsigned ofs
                    ∨ Ptrofs.unsigned ofs + sizeof ge.genvCenv ty ≤ Ptrofs.unsigned ofs') then
                match Mem.loadbytes m b' (Ptrofs.unsigned ofs') (sizeof ge.genvCenv ty) with
                | some bytes =>
                    match Mem.storebytes m b (Ptrofs.unsigned ofs) bytes with
                    | some m' => some (m', v)
                    | none => none
                | none => none
              else none
          | _ => none
      | _ => none
  | .Bits sz sg pos width => storeBitfield ty sz sg pos width m (.Vptr b ofs) v

theorem assignLoc_sound {ge : CGenv} {ty : CType} {m : Mem} {b : Block} {ofs : Ptrofs}
    {bf : Bitfield} {v : Val} {m' : Mem} {v' : Val}
    (h : assignLoc ge ty m b ofs v bf = some (m', v')) :
    AssignLoc ge ty m b ofs bf v E0 m' v' := by
  cases bf with
  | Full =>
      simp only [assignLoc] at h
      split at h
      · rename_i chunk hacc
        cases hv : typeIsVolatile ty
        · simp only [hv] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hs : Mem.storev chunk m (.Vptr b ofs) v with
          | none => simp [hs] at h
          | some m'' =>
              simp only [hs] at h
              cases h
              exact .assign_loc_value v chunk _ hacc hv hs
        · rw [hv] at h; cases h
      · rename_i hacc
        split at h
        · rename_i b' ofs'
          by_cases hc : zdivides (alignofBlockcopy ge.genvCenv ty) (Ptrofs.unsigned ofs') = true ∧
              zdivides (alignofBlockcopy ge.genvCenv ty) (Ptrofs.unsigned ofs) = true ∧
              (b' ≠ b ∨ Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs
                ∨ Ptrofs.unsigned ofs' + sizeof ge.genvCenv ty ≤ Ptrofs.unsigned ofs
                ∨ Ptrofs.unsigned ofs + sizeof ge.genvCenv ty ≤ Ptrofs.unsigned ofs')
          · rw [if_pos hc] at h
            obtain ⟨h1, h2, h3⟩ := hc
            cases hl : Mem.loadbytes m b' (Ptrofs.unsigned ofs') (sizeof ge.genvCenv ty) with
            | none => simp [hl] at h
            | some bytes =>
                simp only [hl] at h
                cases hs : Mem.storebytes m b (Ptrofs.unsigned ofs) bytes with
                | none => simp [hs] at h
                | some m'' =>
                    simp only [hs] at h
                    cases h
                    exact .assign_loc_copy b' ofs' bytes _ hacc h1 h2 h3 hl hs
          · rw [if_neg hc] at h; cases h
        · cases h
      · cases h
  | Bits sz sg pos width =>
      exact .assign_loc_bitfield sz sg pos width v m' v' (storeBitfield_sound h)

/-! ## Simple expressions -/

mutual

/-- Executable `EvalSimpleLvalue`. -/
def evalL (ge : CGenv) (e : CEnv) (m : Mem) : Expr → Option (Block × Ptrofs × Bitfield)
  | .Eloc b ofs bf _ => some (b, ofs, bf)
  | .Evar x ty =>
      match e.get x with
      | some (b, ty') => if ty' == ty then some (b, Ptrofs.zero, .Full) else none
      | none =>
          match Genv.findSymbol ge.genvGenv x with
          | some b => some (b, Ptrofs.zero, .Full)
          | none => none
  | .Ederef r _ =>
      match evalR ge e m r with
      | some (.Vptr b ofs) => some (b, ofs, .Full)
      | _ => none
  | .Efield r f _ =>
      match evalR ge e m r with
      | some (.Vptr b ofs) =>
          match r.typeof with
          | .Tstruct id _ =>
              match ge.genvCenv.get id with
              | some co =>
                  match fieldOffset ge.genvCenv f co.coMembers with
                  | .OK (delta, bf) => some (b, Ptrofs.add ofs (Ptrofs.repr delta), bf)
                  | .Error _ => none
              | none => none
          | .Tunion id _ =>
              match ge.genvCenv.get id with
              | some co =>
                  match unionFieldOffset ge.genvCenv f co.coMembers with
                  | .OK (delta, bf) => some (b, Ptrofs.add ofs (Ptrofs.repr delta), bf)
                  | .Error _ => none
              | none => none
          | _ => none
      | _ => none
  | _ => none

/-- Executable `EvalSimpleRvalue`. -/
def evalR (ge : CGenv) (e : CEnv) (m : Mem) : Expr → Option Val
  | .Eval v _ => some v
  | .Evalof l ty =>
      if ty == l.typeof && !typeIsVolatile ty then
        match evalL ge e m l with
        | some (b, ofs, bf) => derefLoc ty m b ofs bf
        | none => none
      else none
  | .Eaddrof l _ =>
      match evalL ge e m l with
      | some (b, ofs, .Full) => some (.Vptr b ofs)
      | _ => none
  | .Eunop op r _ =>
      match evalR ge e m r with
      | some v1 => semUnaryOperation op v1 r.typeof m
      | none => none
  | .Ebinop op r1 r2 _ =>
      match evalR ge e m r1 with
      | some v1 =>
          match evalR ge e m r2 with
          | some v2 => semBinaryOperation ge.genvCenv op v1 r1.typeof v2 r2.typeof m
          | none => none
      | none => none
  | .Ecast r ty =>
      match evalR ge e m r with
      | some v1 => semCast v1 r.typeof ty m
      | none => none
  | .Esizeof ty1 _ => some (.Vptrofs (Ptrofs.repr (sizeof ge.genvCenv ty1)))
  | .Ealignof ty1 _ => some (.Vptrofs (Ptrofs.repr (alignof ge.genvCenv ty1)))
  | _ => none

end

mutual

theorem evalL_sound {ge : CGenv} {e : CEnv} {m : Mem} :
    ∀ (a : Expr) {b : Block} {ofs : Ptrofs} {bf : Bitfield},
      evalL ge e m a = some (b, ofs, bf) → EvalSimpleLvalue ge e m a b ofs bf
  | .Eloc b ofs bf ty, _, _, _, h => by
      simp only [evalL, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .esl_loc b ofs ty bf
  | .Evar x ty, _, _, _, h => by
      simp only [evalL] at h
      split at h
      · rename_i b' ty' hget
        split at h
        · rename_i hty
          have := eq_of_beq hty
          subst this
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .esl_var_local x ty' b' hget
        · cases h
      · rename_i hget
        split at h
        · rename_i b' hfind
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .esl_var_global x ty b' hget hfind
        · cases h
  | .Ederef r ty, _, _, _, h => by
      simp only [evalL] at h
      split at h
      · rename_i b' ofs' hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .esl_deref r ty b' ofs' (evalR_sound r hr)
      · cases h
  | .Efield r f ty, _, _, _, h => by
      simp only [evalL] at h
      split at h
      · rename_i b' ofs' hr
        split at h
        · rename_i id a hty
          split at h
          · rename_i co hco
            split at h
            · rename_i delta bf' hoff
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact .esl_field_struct r f ty b' ofs' id co a delta bf' (evalR_sound r hr) hty
                hco hoff
            · cases h
          · cases h
        · rename_i id a hty
          split at h
          · rename_i co hco
            split at h
            · rename_i delta bf' hoff
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact .esl_field_union r f ty b' ofs' id co a delta bf' (evalR_sound r hr) hty
                hoff hco
            · cases h
          · cases h
        · cases h
      · cases h
  | .Eval _ _, _, _, _, h => by simp [evalL] at h
  | .Evalof _ _, _, _, _, h => by simp [evalL] at h
  | .Eaddrof _ _, _, _, _, h => by simp [evalL] at h
  | .Eunop _ _ _, _, _, _, h => by simp [evalL] at h
  | .Ebinop _ _ _ _, _, _, _, h => by simp [evalL] at h
  | .Ecast _ _, _, _, _, h => by simp [evalL] at h
  | .Eseqand _ _ _, _, _, _, h => by simp [evalL] at h
  | .Eseqor _ _ _, _, _, _, h => by simp [evalL] at h
  | .Econdition _ _ _ _, _, _, _, h => by simp [evalL] at h
  | .Esizeof _ _, _, _, _, h => by simp [evalL] at h
  | .Ealignof _ _, _, _, _, h => by simp [evalL] at h
  | .Eassign _ _ _, _, _, _, h => by simp [evalL] at h
  | .Eassignop _ _ _ _ _, _, _, _, h => by simp [evalL] at h
  | .Epostincr _ _ _, _, _, _, h => by simp [evalL] at h
  | .Ecomma _ _ _, _, _, _, h => by simp [evalL] at h
  | .Ecall _ _ _, _, _, _, h => by simp [evalL] at h
  | .Ebuiltin _ _ _ _, _, _, _, h => by simp [evalL] at h
  | .Eparen _ _ _, _, _, _, h => by simp [evalL] at h

theorem evalR_sound {ge : CGenv} {e : CEnv} {m : Mem} :
    ∀ (a : Expr) {v : Val}, evalR ge e m a = some v → EvalSimpleRvalue ge e m a v
  | .Eval v ty, _, h => by
      simp only [evalR, Option.some.injEq] at h
      subst h
      exact .esr_val v ty
  | .Evalof l ty, _, h => by
      simp only [evalR] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
        obtain ⟨hty, hvol⟩ := hc
        have hty := eq_of_beq hty
        split at h
        · rename_i b ofs bf hl
          exact .esr_rvalof b ofs bf l ty _ (evalL_sound l hl) hty hvol (derefLoc_sound h)
        · cases h
      · cases h
  | .Eaddrof l ty, _, h => by
      simp only [evalR] at h
      split at h
      · rename_i b ofs hl
        simp only [Option.some.injEq] at h
        subst h
        exact .esr_addrof b ofs l ty (evalL_sound l hl)
      · cases h
  | .Eunop op r ty, _, h => by
      simp only [evalR] at h
      split at h
      · rename_i v1 hr
        exact .esr_unop op r ty v1 _ (evalR_sound r hr) h
      · cases h
  | .Ebinop op r1 r2 ty, _, h => by
      simp only [evalR] at h
      split at h
      · rename_i v1 hr1
        split at h
        · rename_i v2 hr2
          exact .esr_binop op r1 r2 ty v1 v2 _ (evalR_sound r1 hr1) (evalR_sound r2 hr2) h
        · cases h
      · cases h
  | .Ecast r ty, _, h => by
      simp only [evalR] at h
      split at h
      · rename_i v1 hr
        exact .esr_cast ty r v1 _ (evalR_sound r hr) h
      · cases h
  | .Esizeof ty1 ty, _, h => by
      simp only [evalR, Option.some.injEq] at h
      subst h
      exact .esr_sizeof ty1 ty
  | .Ealignof ty1 ty, _, h => by
      simp only [evalR, Option.some.injEq] at h
      subst h
      exact .esr_alignof ty1 ty
  | .Evar _ _, _, h => by simp [evalR] at h
  | .Efield _ _ _, _, h => by simp [evalR] at h
  | .Ederef _ _, _, h => by simp [evalR] at h
  | .Eseqand _ _ _, _, h => by simp [evalR] at h
  | .Eseqor _ _ _, _, h => by simp [evalR] at h
  | .Econdition _ _ _ _, _, h => by simp [evalR] at h
  | .Eassign _ _ _, _, h => by simp [evalR] at h
  | .Eassignop _ _ _ _ _, _, h => by simp [evalR] at h
  | .Epostincr _ _ _, _, h => by simp [evalR] at h
  | .Ecomma _ _ _, _, h => by simp [evalR] at h
  | .Ecall _ _ _, _, h => by simp [evalR] at h
  | .Ebuiltin _ _ _ _, _, h => by simp [evalR] at h
  | .Eloc _ _ _ _, _, h => by simp [evalR] at h
  | .Eparen _ _ _, _, h => by simp [evalR] at h

end

/-- Executable `EvalSimpleList`: evaluate and convert the arguments to the parameter types. -/
def evalList (ge : CGenv) (e : CEnv) (m : Mem) : Exprlist → List CType → Option (List Val)
  | .Enil, [] => some []
  | .Econs r rl, ty :: tyl =>
      match evalR ge e m r with
      | some v0 =>
          match semCast v0 r.typeof ty m with
          | some v =>
              match evalList ge e m rl tyl with
              | some vl => some (v :: vl)
              | none => none
          | none => none
      | none => none
  | _, _ => none

theorem evalList_sound {ge : CGenv} {e : CEnv} {m : Mem} :
    ∀ (rl : Exprlist) (tys : List CType) {vs : List Val},
      evalList ge e m rl tys = some vs → EvalSimpleList ge e m rl tys vs
  | .Enil, [], _, h => by
      simp only [evalList, Option.some.injEq] at h
      subst h
      exact .esrl_nil
  | .Econs r rl, ty :: tyl, _, h => by
      simp only [evalList] at h
      split at h
      · rename_i v0 hr
        split at h
        · rename_i v hc
          split at h
          · rename_i vl hl
            simp only [Option.some.injEq] at h
            subst h
            exact .esrl_cons r rl ty tyl v v0 vl (evalR_sound r hr) hc (evalList_sound rl tyl hl)
          · cases h
        · cases h
      · cases h
  | .Enil, _ :: _, _, h => by simp [evalList] at h
  | .Econs _ _, [], _, h => by simp [evalList] at h

/-! ## Function entry -/

/-- Executable `AllocVariables` (total: allocation never fails). -/
def allocVars (ge : CGenv) : CEnv → Mem → List (Ident × CType) → CEnv × Mem
  | e, m, [] => (e, m)
  | e, m, (id, ty) :: vars =>
      let r := Mem.alloc m 0 (sizeof ge.genvCenv ty)
      allocVars ge (e.set id (r.2, ty)) r.1 vars

theorem allocVars_sound (ge : CGenv) :
    ∀ (e : CEnv) (m : Mem) (vars : List (Ident × CType)),
      AllocVariables ge e m vars (allocVars ge e m vars).1 (allocVars ge e m vars).2
  | e, m, [] => .alloc_variables_nil e m
  | e, m, (id, ty) :: vars =>
      .alloc_variables_cons e m id ty vars _ _ _ _ rfl
        (allocVars_sound ge (e.set id ((Mem.alloc m 0 (sizeof ge.genvCenv ty)).2, ty)) _ vars)

/-- Executable `BindParameters`. -/
def bindParams (ge : CGenv) (e : CEnv) : Mem → List (Ident × CType) → List Val → Option Mem
  | m, [], [] => some m
  | m, (id, ty) :: params, v1 :: vl =>
      match e.get id with
      | some (b, ty') =>
          if ty' == ty then
            match assignLoc ge ty m b Ptrofs.zero v1 .Full with
            | some (m1, _) => bindParams ge e m1 params vl
            | none => none
          else none
      | none => none
  | _, _, _ => none

theorem bindParams_sound (ge : CGenv) (e : CEnv) :
    ∀ (m : Mem) (params : List (Ident × CType)) (vl : List Val) {m' : Mem},
      bindParams ge e m params vl = some m' → BindParameters ge e m params vl m'
  | m, [], [], _, h => by
      simp only [bindParams, Option.some.injEq] at h
      subst h
      exact .bind_parameters_nil m
  | m, (id, ty) :: params, v1 :: vl, _, h => by
      simp only [bindParams] at h
      split at h
      · rename_i b ty' hget
        split at h
        · rename_i hty
          have := eq_of_beq hty
          subst this
          split at h
          · rename_i m1 v1' ha
            exact .bind_parameters_cons m id ty' params v1 vl v1' b m1 _ hget
              (assignLoc_sound ha) (bindParams_sound ge e m1 params vl h)
          · cases h
        · cases h
      · cases h
  | _, [], _ :: _, _, h => by simp [bindParams] at h
  | _, _ :: _, [], _, h => by simp [bindParams] at h

/-- Executable `ListNorepet` on identifiers. -/
def norepet : List Ident → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && norepet xs

theorem norepet_sound : ∀ (l : List Ident), norepet l = true → ListNorepet l
  | [], _ => .list_norepet_nil
  | x :: xs, h => by
      simp only [norepet, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      refine .list_norepet_cons x xs ?_ (norepet_sound xs h.2)
      intro hm
      have : xs.elem x = true := List.elem_iff.mpr hm
      rw [h.1] at this
      cases this

end SafeCompCert.CsemDirect.Exec
