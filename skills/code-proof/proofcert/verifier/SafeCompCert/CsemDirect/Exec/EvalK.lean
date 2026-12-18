/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Exec.Basic
import SafeCompCert.CsemDirect.Exec.InitMem
import SafeCompCert.CsemDirect.Exec.KTree

/-!
# Simple expressions evaluated for the kernel (`evalLRG`, `evalLM`, `evalRM`, `loadM`)

Track compile-perf, sub-track execkernel (notes `docs/agents/compile-perf/execkernel.md`).

`Exec.evalL` / `Exec.evalR` (mutual structural recursion on `Expr`) are the reference: each level of their kernel
evaluation unfolds the functional of `Expr.brecOn`, a sparse case analysis on the 22 constructors of `Expr`
(about 450 nodes instantiated at each call) and the matchers, and every load goes through the port's
`Mem.load` (`Mem.rangePerm` by well-founded recursion, `PMap.get`/`ZMap.get` with their `if` chains).

* `evalLRG ge e m ld a`: the pair `(evalL ge e m a, evalR ge e m a)` computed by one `Expr.rec` (both results of a
  node from those of its subexpressions, evaluated lazily by the kernel), with the tree lookups of `Exec.KTree` and
  the loads done by the function `ld`; `evalLRG_eq`: when `ld` is `Mem.load` on `m`, it is that pair.
* `loadM`: `Mem.load` with the structural permission check and the lookups of `Exec.KTree` (`loadM_eq`).
* `evalLM`, `evalRM`, `evalListM`, `derefLocM`: the instance `ld = loadM` (equal to `evalL`, `evalR`, `evalList`,
  `derefLoc`: `evalLM_eq`, …, and their soundness against the relations of the port, `evalRM_sound`, …).

The definitions built on recursors are `noncomputable` (the code generator does not compile recursors) and carry a
`@[csimp]` equation to a compiled reference, so that compiled code (elaborators computing checkpoints) runs the
reference functions.
-/

namespace SafeCompCert.CsemDirect.Exec

open CompCert CompCert.Cstrategy

/-! ## Reading the memory -/

/-- `Mem.getN` with `Nat.rec` and `zmGetK` (`getNK_eq`). -/
noncomputable def getNK (n : Nat) (p : Int) (c : ZMap Memval) : List Memval :=
  Nat.rec (motive := fun _ => Int → List Memval) (fun _ => [])
    (fun _ ih q => zmGetK q c :: ih (q + 1)) n p

theorem getNK_eq_getN : ∀ (n : Nat) (p : Int) (c : ZMap Memval), getNK n p c = Mem.getN n p c
  | 0, _, _ => rfl
  | n + 1, p, c => by
      show zmGetK p c :: getNK n (p + 1) c = _
      rw [zmGetK_eq_get, getNK_eq_getN n (p + 1) c]
      rfl

@[csimp] theorem getNK_eq : @getNK = @Mem.getN := by
  funext n p c
  exact getNK_eq_getN n p c

/-- `Mem.perm` through `pmGetK`. -/
noncomputable def permK (m : Mem) (b : Block) (ofs : Int) (k : PermKind) (p : Permission) : Bool :=
  Option.rec (motive := fun _ => Bool) false (fun p' => Permission.order p' p)
    (pmGetK b m.memAccess ofs k)

theorem permK_eq (m : Mem) (b : Block) (ofs : Int) (k : PermKind) (p : Permission) :
    permK m b ofs k p = Mem.perm m b ofs k p := by
  unfold permK Mem.perm permOrder'
  rw [pmGetK_eq_get]
  cases PMap.get b m.memAccess ofs k <;> rfl

/-- `rangePermN` with `Nat.rec` and `permK` (`rangePermK_eq`). -/
noncomputable def rangePermK (m : Mem) (b : Block) (lo : Int) (k : PermKind) (p : Permission) (n : Nat) :
    Bool :=
  Nat.rec (motive := fun _ => Int → Bool) (fun _ => true)
    (fun _ ih q => Bool.rec (motive := fun _ => Bool) false (ih (q + 1)) (permK m b q k p)) n lo

theorem rangePermK_eq (m : Mem) (b : Block) (k : PermKind) (p : Permission) :
    ∀ (n : Nat) (lo : Int), rangePermK m b lo k p n = rangePermN m b lo k p n
  | 0, _ => rfl
  | n + 1, lo => by
      show Bool.rec (motive := fun _ => Bool) false (rangePermK m b (lo + 1) k p n) (permK m b lo k p) = _
      rw [rangePermK_eq m b k p n (lo + 1), permK_eq]
      simp only [rangePermN]
      cases Mem.perm m b lo k p <;> rfl

/-- `Mem.load` with the structural permission check and the lookups of `Exec.KTree` (`loadM_eq`). -/
noncomputable def loadM (chunk : MemoryChunk) (m : Mem) (b : Block) (ofs : Int) : Option Val :=
  Bool.rec (motive := fun _ => Option Val) none
    (some (decodeVal chunk (getNK (sizeChunkNat chunk) ofs (pmGetK b m.memContents))))
    (Bool.rec (motive := fun _ => Bool) false (zdivides chunk.align ofs)
      (rangePermK m b ofs .Cur .Readable chunk.size.toNat))

theorem loadM_eq_load (chunk : MemoryChunk) (m : Mem) (b : Block) (ofs : Int) :
    loadM chunk m b ofs = Mem.load chunk m b ofs := by
  unfold loadM Mem.load
  rw [← validAccessN_eq, getNK_eq_getN, pmGetK_eq_get, rangePermK_eq]
  unfold validAccessN
  cases rangePermN m b ofs .Cur .Readable chunk.size.toNat <;>
    cases zdivides chunk.align ofs <;> rfl

@[csimp] theorem loadM_eq : @loadM = @Mem.load := by
  funext chunk m b ofs
  exact loadM_eq_load chunk m b ofs

/-! ## Casts -/

/-- `semCast` with the three common cases decided at once (an integer to an integer type, a pointer to a pointer
type, a `long` to `long`), the port's `semCast` otherwise (`semCastK_eq`). The port's `classifyCast` is a case
analysis on the pair of types (about 400 nodes instantiated at each cast in a kernel evaluation). -/
noncomputable def semCastK (v : Val) (t1 t2 : CType) (m : Mem) : Option Val :=
  @CType.casesOn (fun _ => Option Val) t2
    (semCast v t1 t2 m)
    (fun sz2 si2 _ => @CType.casesOn (fun _ => Option Val) t1
      (semCast v t1 t2 m)
      (fun _ _ _ => @Val.casesOn (fun _ => Option Val) v (semCast v t1 t2 m)
        (fun i => some (.Vint (castIntInt sz2 si2 i)))
        (fun _ => semCast v t1 t2 m) (fun _ => semCast v t1 t2 m) (fun _ => semCast v t1 t2 m)
        (fun _ _ => semCast v t1 t2 m))
      (fun _ _ => semCast v t1 t2 m) (fun _ _ => semCast v t1 t2 m) (fun _ _ => semCast v t1 t2 m)
      (fun _ _ _ => semCast v t1 t2 m) (fun _ _ _ => semCast v t1 t2 m) (fun _ _ => semCast v t1 t2 m)
      (fun _ _ => semCast v t1 t2 m))
    (fun _ _ => @CType.casesOn (fun _ => Option Val) t1
      (semCast v t1 t2 m) (fun _ _ _ => semCast v t1 t2 m)
      (fun _ _ => @Val.casesOn (fun _ => Option Val) v (semCast v t1 t2 m)
        (fun _ => semCast v t1 t2 m) (fun _ => some v) (fun _ => semCast v t1 t2 m)
        (fun _ => semCast v t1 t2 m) (fun _ _ => semCast v t1 t2 m))
      (fun _ _ => semCast v t1 t2 m) (fun _ _ => semCast v t1 t2 m) (fun _ _ _ => semCast v t1 t2 m)
      (fun _ _ _ => semCast v t1 t2 m) (fun _ _ => semCast v t1 t2 m) (fun _ _ => semCast v t1 t2 m))
    (fun _ _ => semCast v t1 t2 m)
    (fun _ _ => @CType.casesOn (fun _ => Option Val) t1
      (semCast v t1 t2 m) (fun _ _ _ => semCast v t1 t2 m) (fun _ _ => semCast v t1 t2 m)
      (fun _ _ => semCast v t1 t2 m)
      (fun _ _ => @Val.casesOn (fun _ => Option Val) v (semCast v t1 t2 m)
        (fun _ => semCast v t1 t2 m) (fun _ => semCast v t1 t2 m) (fun _ => semCast v t1 t2 m)
        (fun _ => semCast v t1 t2 m) (fun _ _ => some v))
      (fun _ _ _ => @Val.casesOn (fun _ => Option Val) v (semCast v t1 t2 m)
        (fun _ => semCast v t1 t2 m) (fun _ => semCast v t1 t2 m) (fun _ => semCast v t1 t2 m)
        (fun _ => semCast v t1 t2 m) (fun _ _ => some v))
      (fun _ _ _ => @Val.casesOn (fun _ => Option Val) v (semCast v t1 t2 m)
        (fun _ => semCast v t1 t2 m) (fun _ => semCast v t1 t2 m) (fun _ => semCast v t1 t2 m)
        (fun _ => semCast v t1 t2 m) (fun _ _ => some v))
      (fun _ _ => semCast v t1 t2 m) (fun _ _ => semCast v t1 t2 m))
    (fun _ _ _ => semCast v t1 t2 m)
    (fun _ _ _ => semCast v t1 t2 m)
    (fun _ _ => semCast v t1 t2 m)
    (fun _ _ => semCast v t1 t2 m)

theorem semCastK_eq (v : Val) (t1 t2 : CType) (m : Mem) : semCastK v t1 t2 m = semCast v t1 t2 m := by
  cases t2 with
  | Tint sz2 si2 a2 => cases t1 <;> cases v <;> first | rfl | (cases sz2 <;> rfl)
  | _ => cases t1 <;> cases v <;> rfl

@[csimp] theorem semCastK_csimp : @semCastK = @semCast := by
  funext v t1 t2 m
  exact semCastK_eq v t1 t2 m


/-! ## Simple expressions, generic in the loads -/

/-- `derefLoc` with the loads done by `ld`. -/
def derefLocG (ty : CType) (m : Mem) (ld : MemoryChunk → Block → Int → Option Val) (b : Block)
    (ofs : Ptrofs) : Bitfield → Option Val
  | .Full =>
      match accessMode ty with
      | .By_value chunk => if typeIsVolatile ty then none else ld chunk b (Ptrofs.unsigned ofs)
      | .By_reference => some (.Vptr b ofs)
      | .By_copy => some (.Vptr b ofs)
      | .By_nothing => none
  | .Bits sz sg pos width => loadBitfield ty sz sg pos width m (.Vptr b ofs)

theorem derefLocG_eq {ty : CType} {m : Mem} {ld : MemoryChunk → Block → Int → Option Val}
    (hld : ∀ chunk b ofs, ld chunk b ofs = Mem.load chunk m b ofs) (b : Block) (ofs : Ptrofs)
    (bf : Bitfield) : derefLocG ty m ld b ofs bf = derefLoc ty m b ofs bf := by
  cases bf with
  | Full =>
      simp only [derefLocG, derefLoc]
      cases accessMode ty with
      | By_value chunk => simp only [hld, Mem.loadv]
      | _ => rfl
  | Bits => rfl

/-- The l-value and the r-value results of a simple expression. -/
abbrev LRVal := Option (Block × Ptrofs × Bitfield) × Option Val

/-- **`(evalL ge e m a, evalR ge e m a)` by one `Expr.rec`**, the loads done by `ld` (`evalLRG_eq`). -/
noncomputable def evalLRG (ge : CGenv) (e : CEnv) (m : Mem)
    (ld : MemoryChunk → Block → Int → Option Val) (a : Expr) : LRVal :=
  @Expr.rec (fun _ => LRVal) (fun _ => Unit)
    -- Eval
    (fun v _ => (none, some v))
    -- Evar
    (fun x ty => (match ptGetK x e with
      | some (b, ty') => if ty' == ty then some (b, Ptrofs.zero, .Full) else none
      | none =>
          match ptGetK x ge.genvGenv.genvSymb with
          | some b => some (b, Ptrofs.zero, .Full)
          | none => none, none))
    -- Efield
    (fun r f _ ih => (match ih.2 with
      | some (.Vptr b ofs) =>
          match r.typeof with
          | .Tstruct id _ =>
              match ptGetK id ge.genvCenv with
              | some co =>
                  match fieldOffset ge.genvCenv f co.coMembers with
                  | .OK (delta, bf) => some (b, Ptrofs.add ofs (Ptrofs.repr delta), bf)
                  | .Error _ => none
              | none => none
          | .Tunion id _ =>
              match ptGetK id ge.genvCenv with
              | some co =>
                  match unionFieldOffset ge.genvCenv f co.coMembers with
                  | .OK (delta, bf) => some (b, Ptrofs.add ofs (Ptrofs.repr delta), bf)
                  | .Error _ => none
              | none => none
          | _ => none
      | _ => none, none))
    -- Evalof
    (fun l ty ih => (none, if ty == l.typeof && !typeIsVolatile ty then
        match ih.1 with
        | some (b, ofs, bf) => derefLocG ty m ld b ofs bf
        | none => none
      else none))
    -- Ederef
    (fun _ _ ih => (match ih.2 with
      | some (.Vptr b ofs) => some (b, ofs, .Full)
      | _ => none, none))
    -- Eaddrof
    (fun _ _ ih => (none, match ih.1 with
      | some (b, ofs, .Full) => some (.Vptr b ofs)
      | _ => none))
    -- Eunop
    (fun op r _ ih => (none, match ih.2 with
      | some v1 => semUnaryOperation op v1 r.typeof m
      | none => none))
    -- Ebinop
    (fun op r1 r2 _ ih1 ih2 => (none, match ih1.2 with
      | some v1 =>
          match ih2.2 with
          | some v2 => semBinaryOperation ge.genvCenv op v1 r1.typeof v2 r2.typeof m
          | none => none
      | none => none))
    -- Ecast
    (fun r ty ih => (none, match ih.2 with
      | some v1 => semCastK v1 r.typeof ty m
      | none => none))
    -- Eseqand, Eseqor, Econdition
    (fun _ _ _ _ _ => (none, none))
    (fun _ _ _ _ _ => (none, none))
    (fun _ _ _ _ _ _ _ => (none, none))
    -- Esizeof, Ealignof
    (fun ty1 _ => (none, some (.Vptrofs (Ptrofs.repr (sizeof ge.genvCenv ty1)))))
    (fun ty1 _ => (none, some (.Vptrofs (Ptrofs.repr (alignof ge.genvCenv ty1)))))
    -- Eassign, Eassignop, Epostincr, Ecomma, Ecall, Ebuiltin
    (fun _ _ _ _ _ => (none, none))
    (fun _ _ _ _ _ _ _ => (none, none))
    (fun _ _ _ _ => (none, none))
    (fun _ _ _ _ _ => (none, none))
    (fun _ _ _ _ _ => (none, none))
    (fun _ _ _ _ _ => (none, none))
    -- Eloc
    (fun b ofs bf _ => (some (b, ofs, bf), none))
    -- Eparen
    (fun _ _ _ _ => (none, none))
    -- Exprlist (unused)
    ()
    (fun _ _ _ _ => ())
    a

section
variable {ge : CGenv} {e : CEnv} {m : Mem} {ld : MemoryChunk → Block → Int → Option Val}

theorem evalLRG_eq (hld : ∀ chunk b ofs, ld chunk b ofs = Mem.load chunk m b ofs) :
    ∀ (a : Expr), evalLRG ge e m ld a = (evalL ge e m a, evalR ge e m a)
  | .Eval v ty => rfl
  | .Evar x ty => by
      show (_, none) = _
      simp only [evalL, evalR, ptGetK_eq_get, Genv.findSymbol]
      rfl
  | .Efield r f ty => by
      show (match (evalLRG ge e m ld r).2 with
        | some (.Vptr b ofs) =>
            match r.typeof with
            | .Tstruct id _ =>
                match ptGetK id ge.genvCenv with
                | some co =>
                    match fieldOffset ge.genvCenv f co.coMembers with
                    | .OK (delta, bf) => some (b, Ptrofs.add ofs (Ptrofs.repr delta), bf)
                    | .Error _ => none
                | none => none
            | .Tunion id _ =>
                match ptGetK id ge.genvCenv with
                | some co =>
                    match unionFieldOffset ge.genvCenv f co.coMembers with
                    | .OK (delta, bf) => some (b, Ptrofs.add ofs (Ptrofs.repr delta), bf)
                    | .Error _ => none
                | none => none
            | _ => none
        | _ => none, none) = _
      rw [evalLRG_eq hld r]
      simp only [evalL, evalR, ptGetK_eq_get]
      rfl
  | .Evalof l ty => by
      show (none, if ty == l.typeof && !typeIsVolatile ty then
          match (evalLRG ge e m ld l).1 with
          | some (b, ofs, bf) => derefLocG ty m ld b ofs bf
          | none => none
        else none) = _
      rw [evalLRG_eq hld l]
      simp only [evalL, evalR, derefLocG_eq hld]
      rfl
  | .Ederef r ty => by
      show (match (evalLRG ge e m ld r).2 with
        | some (.Vptr b ofs) => some (b, ofs, Bitfield.Full)
        | _ => none, (none : Option Val)) = _
      rw [evalLRG_eq hld r]
      simp only [evalL, evalR]
      rfl
  | .Eaddrof l ty => by
      show ((none : Option (Block × Ptrofs × Bitfield)), match (evalLRG ge e m ld l).1 with
        | some (b, ofs, .Full) => some (Val.Vptr b ofs)
        | _ => none) = _
      rw [evalLRG_eq hld l]
      simp only [evalL, evalR]
      rfl
  | .Eunop op r ty => by
      show (none, match (evalLRG ge e m ld r).2 with
        | some v1 => semUnaryOperation op v1 r.typeof m
        | none => none) = _
      rw [evalLRG_eq hld r]
      simp only [evalL, evalR]
      rfl
  | .Ebinop op r1 r2 ty => by
      show (none, match (evalLRG ge e m ld r1).2 with
        | some v1 =>
            match (evalLRG ge e m ld r2).2 with
            | some v2 => semBinaryOperation ge.genvCenv op v1 r1.typeof v2 r2.typeof m
            | none => none
        | none => none) = _
      rw [evalLRG_eq hld r1, evalLRG_eq hld r2]
      simp only [evalL, evalR]
      rfl
  | .Ecast r ty => by
      show (none, match (evalLRG ge e m ld r).2 with
        | some v1 => semCastK v1 r.typeof ty m
        | none => none) = _
      rw [evalLRG_eq hld r]
      simp only [evalL, evalR, semCastK_eq]
      rfl
  | .Eseqand _ _ _ => rfl
  | .Eseqor _ _ _ => rfl
  | .Econdition _ _ _ _ => rfl
  | .Esizeof _ _ => rfl
  | .Ealignof _ _ => rfl
  | .Eassign _ _ _ => rfl
  | .Eassignop _ _ _ _ _ => rfl
  | .Epostincr _ _ _ => rfl
  | .Ecomma _ _ _ => rfl
  | .Ecall _ _ _ => rfl
  | .Ebuiltin _ _ _ _ => rfl
  | .Eloc _ _ _ _ => rfl
  | .Eparen _ _ _ => rfl

end

/-! ## The instance with `loadM` (the interpreter on `Mem`, `Exec.Step`) -/

/-- The reference of `evalLRM` for compiled code. -/
def evalLRMRef (ge : CGenv) (e : CEnv) (m : Mem) (a : Expr) : LRVal := (evalL ge e m a, evalR ge e m a)

/-- `(evalL ge e m a, evalR ge e m a)` for the kernel (`evalLRM_eq`). -/
noncomputable def evalLRM (ge : CGenv) (e : CEnv) (m : Mem) (a : Expr) : LRVal :=
  evalLRG ge e m (fun chunk b ofs => loadM chunk m b ofs) a

@[csimp] theorem evalLRM_eq : @evalLRM = @evalLRMRef := by
  funext ge e m a
  exact evalLRG_eq (fun chunk b ofs => loadM_eq_load chunk m b ofs) a

/-- `evalL` for the kernel. -/
def evalLM (ge : CGenv) (e : CEnv) (m : Mem) (a : Expr) : Option (Block × Ptrofs × Bitfield) :=
  (evalLRM ge e m a).1

/-- `evalR` for the kernel. -/
def evalRM (ge : CGenv) (e : CEnv) (m : Mem) (a : Expr) : Option Val := (evalLRM ge e m a).2

theorem evalLM_eq (ge : CGenv) (e : CEnv) (m : Mem) (a : Expr) : evalLM ge e m a = evalL ge e m a := by
  simp only [evalLM, evalLRM_eq, evalLRMRef]

theorem evalRM_eq (ge : CGenv) (e : CEnv) (m : Mem) (a : Expr) : evalRM ge e m a = evalR ge e m a := by
  simp only [evalRM, evalLRM_eq, evalLRMRef]

/-- `derefLoc` for the kernel. -/
def derefLocM (ty : CType) (m : Mem) (b : Block) (ofs : Ptrofs) (bf : Bitfield) : Option Val :=
  derefLocG ty m (fun chunk b ofs => loadM chunk m b ofs) b ofs bf

theorem derefLocM_eq (ty : CType) (m : Mem) (b : Block) (ofs : Ptrofs) (bf : Bitfield) :
    derefLocM ty m b ofs bf = derefLoc ty m b ofs bf :=
  derefLocG_eq (fun chunk b ofs => loadM_eq_load chunk m b ofs) b ofs bf

/-- `evalList` through `evalRM`. -/
def evalListM (ge : CGenv) (e : CEnv) (m : Mem) : Exprlist → List CType → Option (List Val)
  | .Enil, [] => some []
  | .Econs r rl, ty :: tyl =>
      match evalRM ge e m r with
      | some v0 =>
          match semCastK v0 r.typeof ty m with
          | some v =>
              match evalListM ge e m rl tyl with
              | some vl => some (v :: vl)
              | none => none
          | none => none
      | none => none
  | _, _ => none

theorem evalListM_eq (ge : CGenv) (e : CEnv) (m : Mem) :
    ∀ (rl : Exprlist) (tys : List CType), evalListM ge e m rl tys = evalList ge e m rl tys
  | .Enil, [] => rfl
  | .Econs r rl, ty :: tyl => by
      simp only [evalListM, evalList, evalRM_eq, semCastK_eq, evalListM_eq ge e m rl tyl]
      rfl
  | .Enil, _ :: _ => rfl
  | .Econs _ _, [] => rfl

theorem evalLM_sound {ge : CGenv} {e : CEnv} {m : Mem} {a : Expr} {b : Block} {ofs : Ptrofs}
    {bf : Bitfield} (h : evalLM ge e m a = some (b, ofs, bf)) : EvalSimpleLvalue ge e m a b ofs bf :=
  evalL_sound a (by rwa [evalLM_eq] at h)

theorem evalRM_sound {ge : CGenv} {e : CEnv} {m : Mem} {a : Expr} {v : Val}
    (h : evalRM ge e m a = some v) : EvalSimpleRvalue ge e m a v :=
  evalR_sound a (by rwa [evalRM_eq] at h)

theorem evalListM_sound {ge : CGenv} {e : CEnv} {m : Mem} {rl : Exprlist} {tys : List CType}
    {vs : List Val} (h : evalListM ge e m rl tys = some vs) : EvalSimpleList ge e m rl tys vs :=
  evalList_sound rl tys (by rwa [evalListM_eq] at h)

/-! ## Writing the memory (the interpreter on `Mem`)

The port's writes `Mem.store`, `Mem.storebytes`, `Mem.alloc`, `Mem.free` go through `PTree.set` and
`Mem.rangePerm`, both well-founded recursion. The versions here use `Exec.KTree` and `rangePermK`; each is equal
to the port's function and carries it as its `@[csimp]` reference. -/

/-- `Mem.setN` through `pmSetK` and `zIndexK`. -/
noncomputable def setNK (vl : List Memval) (p : Int) (c : ZMap Memval) : ZMap Memval :=
  List.rec (motive := fun _ => Int → ZMap Memval → ZMap Memval) (fun _ c => c)
    (fun v _ ih q c => ih (q + 1) (pmSetK (zIndexK q) v c)) vl p c

theorem setNK_eq_setN : ∀ (vl : List Memval) (p : Int) (c : ZMap Memval), setNK vl p c = Mem.setN vl p c
  | [], _, _ => rfl
  | v :: vl, p, c => by
      show setNK vl (p + 1) (pmSetK (zIndexK p) v c) = _
      rw [setNK_eq_setN vl, pmSetK_eq_set, zIndexK_eq_zIndex]
      rfl

@[csimp] theorem setNK_eq : @setNK = @Mem.setN := by
  funext vl p c
  exact setNK_eq_setN vl p c

/-- `Mem.validAccess` through `rangePermK`. -/
noncomputable def validAccessK (m : Mem) (chunk : MemoryChunk) (b : Block) (ofs : Int) (p : Permission) :
    Bool :=
  Bool.rec (motive := fun _ => Bool) false (zdivides chunk.align ofs)
    (rangePermK m b ofs .Cur p chunk.size.toNat)

theorem validAccessK_eq (m : Mem) (chunk : MemoryChunk) (b : Block) (ofs : Int) (p : Permission) :
    validAccessK m chunk b ofs p = Mem.validAccess m chunk b ofs p := by
  unfold validAccessK
  rw [← validAccessN_eq, rangePermK_eq]
  unfold validAccessN
  cases rangePermN m b ofs .Cur p chunk.size.toNat <;> rfl

/-- `Mem.store` for the kernel. -/
noncomputable def storeM (chunk : MemoryChunk) (m : Mem) (b : Block) (ofs : Int) (v : Val) : Option Mem :=
  Bool.rec (motive := fun _ => Option Mem) none
    (some { m with
      memContents := pmSetK b (setNK (encodeVal chunk v) ofs (pmGetK b m.memContents)) m.memContents })
    (validAccessK m chunk b ofs .Writable)

theorem storeM_eq_store (chunk : MemoryChunk) (m : Mem) (b : Block) (ofs : Int) (v : Val) :
    storeM chunk m b ofs v = Mem.store chunk m b ofs v := by
  unfold storeM Mem.store
  rw [validAccessK_eq, pmSetK_eq_set, setNK_eq_setN, pmGetK_eq_get]
  cases Mem.validAccess m chunk b ofs .Writable <;> rfl

@[csimp] theorem storeM_eq : @storeM = @Mem.store := by
  funext chunk m b ofs v
  exact storeM_eq_store chunk m b ofs v

/-- `Mem.storev` for the kernel. -/
noncomputable def storevM (chunk : MemoryChunk) (m : Mem) (addr v : Val) : Option Mem :=
  match addr with
  | .Vptr b ofs => storeM chunk m b (Ptrofs.unsigned ofs) v
  | _ => none

theorem storevM_eq_storev (chunk : MemoryChunk) (m : Mem) (addr v : Val) :
    storevM chunk m addr v = Mem.storev chunk m addr v := by
  cases addr <;> simp only [storevM, Mem.storev, storeM_eq_store]

@[csimp] theorem storevM_eq : @storevM = @Mem.storev := by
  funext chunk m addr v
  exact storevM_eq_storev chunk m addr v

/-- `Mem.storebytes` for the kernel. -/
noncomputable def storebytesM (m : Mem) (b : Block) (ofs : Int) (bytes : List Memval) : Option Mem :=
  Bool.rec (motive := fun _ => Option Mem) none
    (some { m with memContents := pmSetK b (setNK bytes ofs (pmGetK b m.memContents)) m.memContents })
    (rangePermK m b ofs .Cur .Writable bytes.length)

theorem storebytesM_eq_storebytes (m : Mem) (b : Block) (ofs : Int) (bytes : List Memval) :
    storebytesM m b ofs bytes = Mem.storebytes m b ofs bytes := by
  unfold storebytesM Mem.storebytes
  rw [rangePermK_eq, rangePerm_eq, pmSetK_eq_set, setNK_eq_setN, pmGetK_eq_get,
    show (ofs + (bytes.length : Int) - ofs).toNat = bytes.length by omega]
  cases rangePermN m b ofs .Cur .Writable bytes.length <;> rfl

@[csimp] theorem storebytesM_eq : @storebytesM = @Mem.storebytes := by
  funext m b ofs bytes
  exact storebytesM_eq_storebytes m b ofs bytes

/-- `Mem.alloc` for the kernel. -/
noncomputable def allocM (m : Mem) (lo hi : Int) : Mem × Block :=
  ({ memContents := pmSetK m.nextblock (ZMap.init .Undef) m.memContents
     memAccess := pmSetK m.nextblock
        (fun ofs _ => if lo ≤ ofs && ofs < hi then some .Freeable else none) m.memAccess
     nextblock := m.nextblock + 1 }, m.nextblock)

theorem allocM_eq_alloc (m : Mem) (lo hi : Int) : allocM m lo hi = Mem.alloc m lo hi := by
  unfold allocM Mem.alloc
  rw [pmSetK_eq_set, pmSetK_eq_set]

@[csimp] theorem allocM_eq : @allocM = @Mem.alloc := by
  funext m lo hi
  exact allocM_eq_alloc m lo hi

/-- `Mem.free` for the kernel. -/
noncomputable def freeM (m : Mem) (b : Block) (lo hi : Int) : Option Mem :=
  Bool.rec (motive := fun _ => Option Mem) none
    (some { m with
      memAccess :=
        pmSetK b (fun ofs k => if lo ≤ ofs && ofs < hi then none else pmGetK b m.memAccess ofs k)
          m.memAccess })
    (rangePermK m b lo .Cur .Freeable (hi - lo).toNat)

theorem freeM_eq_free (m : Mem) (b : Block) (lo hi : Int) : freeM m b lo hi = Mem.free m b lo hi := by
  unfold freeM Mem.free Mem.uncheckedFree
  rw [rangePermK_eq, rangePerm_eq, pmSetK_eq_set, pmGetK_eq_get]
  cases rangePermN m b lo .Cur .Freeable (hi - lo).toNat <;> rfl

@[csimp] theorem freeM_eq : @freeM = @Mem.free := by
  funext m b lo hi
  exact freeM_eq_free m b lo hi

/-- `Mem.freeList` through `freeM`. -/
def freeListM (m : Mem) : List (Block × Int × Int) → Option Mem
  | [] => some m
  | (b, lo, hi) :: l =>
      match freeM m b lo hi with
      | none => none
      | some m' => freeListM m' l

theorem freeListM_eq : ∀ (m : Mem) (l : List (Block × Int × Int)), freeListM m l = Mem.freeList m l
  | _, [] => rfl
  | m, (b, lo, hi) :: l => by
      simp only [freeListM, Mem.freeList, freeM_eq_free]
      cases Mem.free m b lo hi with
      | none => rfl
      | some m' => exact freeListM_eq m' l

/-! ## Writing a location, function entry (the interpreter on `Mem`) -/

/-- `storeBitfield` with `storevM`. -/
def storeBitfieldM (ty : CType) (sz : Intsize) (sg : Signedness) (pos width : Int) (m : Mem)
    (addr v : Val) : Option (Mem × Val) :=
  match ty, v with
  | .Tint sz' sg1 _, .Vint n =>
      if sz' = sz ∧ 0 ≤ pos ∧ 0 < width ∧ width ≤ bitsizeIntsize sz ∧
          pos + width ≤ bitsizeCarrier sz ∧
          sg1 = (if width < bitsizeIntsize sz then Signedness.Signed else sg) then
        match Mem.loadv (chunkForCarrier sz) m addr with
        | some (.Vint c) =>
            match storevM (chunkForCarrier sz) m addr
                (.Vint (Wrd.bitfieldInsert (firstBit sz pos width) width c n)) with
            | some m' => some (m', .Vint (bitfieldNormalize sz sg width n))
            | none => none
        | _ => none
      else none
  | _, _ => none

theorem storeBitfieldM_eq (ty : CType) (sz : Intsize) (sg : Signedness) (pos width : Int) (m : Mem)
    (addr v : Val) :
    storeBitfieldM ty sz sg pos width m addr v = storeBitfield ty sz sg pos width m addr v := by
  simp only [storeBitfieldM, storeBitfield, storevM_eq_storev]
  rfl

/-- `assignLoc` with the writes of this section. -/
def assignLocM (ge : CGenv) (ty : CType) (m : Mem) (b : Block) (ofs : Ptrofs) (v : Val) :
    Bitfield → Option (Mem × Val)
  | .Full =>
      match accessMode ty with
      | .By_value chunk =>
          if typeIsVolatile ty then none
          else match storevM chunk m (.Vptr b ofs) v with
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
                    match storebytesM m b (Ptrofs.unsigned ofs) bytes with
                    | some m' => some (m', v)
                    | none => none
                | none => none
              else none
          | _ => none
      | _ => none
  | .Bits sz sg pos width => storeBitfieldM ty sz sg pos width m (.Vptr b ofs) v

theorem assignLocM_eq (ge : CGenv) (ty : CType) (m : Mem) (b : Block) (ofs : Ptrofs) (v : Val)
    (bf : Bitfield) : assignLocM ge ty m b ofs v bf = assignLoc ge ty m b ofs v bf := by
  cases bf with
  | Full =>
      simp only [assignLocM, assignLoc, storevM_eq_storev, storebytesM_eq_storebytes]
      rfl
  | Bits => exact storeBitfieldM_eq ..

/-- `allocVars` with `allocM` and `ptSetK`. -/
def allocVarsM (ge : CGenv) : CEnv → Mem → List (Ident × CType) → CEnv × Mem
  | e, m, [] => (e, m)
  | e, m, (id, ty) :: vars =>
      let r := allocM m 0 (sizeof ge.genvCenv ty)
      allocVarsM ge (ptSetK id (r.2, ty) e) r.1 vars

theorem allocVarsM_eq (ge : CGenv) :
    ∀ (e : CEnv) (m : Mem) (vars : List (Ident × CType)), allocVarsM ge e m vars = allocVars ge e m vars
  | _, _, [] => rfl
  | e, m, (id, ty) :: vars => by
      simp only [allocVarsM, allocVars, allocM_eq_alloc, ptSetK_eq_set]
      exact allocVarsM_eq ge _ _ vars

/-- `bindParams` with `assignLocM` and `ptGetK`. -/
def bindParamsM (ge : CGenv) (e : CEnv) : Mem → List (Ident × CType) → List Val → Option Mem
  | m, [], [] => some m
  | m, (id, ty) :: params, v1 :: vl =>
      match ptGetK id e with
      | some (b, ty') =>
          if ty' == ty then
            match assignLocM ge ty m b Ptrofs.zero v1 .Full with
            | some (m1, _) => bindParamsM ge e m1 params vl
            | none => none
          else none
      | none => none
  | _, _, _ => none

theorem bindParamsM_eq (ge : CGenv) (e : CEnv) :
    ∀ (m : Mem) (params : List (Ident × CType)) (vl : List Val),
      bindParamsM ge e m params vl = bindParams ge e m params vl
  | _, [], [] => rfl
  | m, (id, ty) :: params, v1 :: vl => by
      simp only [bindParamsM, bindParams, ptGetK_eq_get, assignLocM_eq]
      cases PTree.get id e with
      | none => rfl
      | some bt =>
          obtain ⟨b, ty'⟩ := bt
          by_cases hty : (ty' == ty) = true
          · simp only [if_pos hty]
            cases assignLoc ge ty m b Ptrofs.zero v1 .Full with
            | none => rfl
            | some r => exact bindParamsM_eq ge e r.1 params vl
          · simp only [if_neg hty]
  | _, [], _ :: _ => rfl
  | _, _ :: _, [] => rfl

theorem derefLocM_sound {ge : CGenv} {ty : CType} {m : Mem} {b : Block} {ofs : Ptrofs} {bf : Bitfield}
    {v : Val} (h : derefLocM ty m b ofs bf = some v) : DerefLoc ge ty m b ofs bf E0 v :=
  derefLoc_sound (by rwa [derefLocM_eq] at h)

theorem assignLocM_sound {ge : CGenv} {ty : CType} {m : Mem} {b : Block} {ofs : Ptrofs} {bf : Bitfield}
    {v : Val} {m' : Mem} {v' : Val} (h : assignLocM ge ty m b ofs v bf = some (m', v')) :
    AssignLoc ge ty m b ofs bf v E0 m' v' :=
  assignLoc_sound (by rwa [assignLocM_eq] at h)

/-! ## The blocks of a local environment -/

/-- The bindings of the radix tree `t`, in the order of `PTree.elements`, as the blocks freed at a return,
before `acc` (`bindsK_eq`). -/
noncomputable def bindsK (ge : CGenv) (t : CEnv) (acc : List (Block × Int × Int)) : List (Block × Int × Int) :=
  PTree.rec (motive := fun _ => List (Block × Int × Int) → List (Block × Int × Int)) (fun acc => acc)
    (fun _ o _ ihl ihr acc => ihl (@Option.rec _ (fun _ => List (Block × Int × Int)) (ihr acc)
        (fun x => (x.1, 0, sizeof ge.genvCenv x.2) :: ihr acc) o)) t acc

theorem bindsK_eq (ge : CGenv) : ∀ (t : CEnv) (mask acc : Nat) (k : List (Positive × (Block × CType))),
    (PTree.xelements t mask acc k).map (blockOfBinding ge) = bindsK ge t (k.map (blockOfBinding ge))
  | .Leaf, _, _, _ => rfl
  | .Node l o r, mask, acc, k => by
      simp only [PTree.xelements]
      rw [bindsK_eq ge l]
      show _ = bindsK ge l (@Option.rec _ (fun _ => List (Block × Int × Int))
        (bindsK ge r (k.map (blockOfBinding ge)))
        (fun x => (x.1, 0, sizeof ge.genvCenv x.2) :: bindsK ge r (k.map (blockOfBinding ge))) o)
      rw [← bindsK_eq ge r]
      cases o with
      | none => rfl
      | some x => obtain ⟨b, ty⟩ := x; rfl

/-- `blocksOfEnv` for the kernel (`blocksOfEnvK_eq`). -/
noncomputable def blocksOfEnvK (ge : CGenv) (e : CEnv) : List (Block × Int × Int) := bindsK ge e []

theorem blocksOfEnvK_eq (ge : CGenv) (e : CEnv) : blocksOfEnvK ge e = blocksOfEnv ge e := by
  unfold blocksOfEnvK blocksOfEnv PTree.elements
  rw [bindsK_eq ge e 1 0 []]
  rfl

@[csimp] theorem blocksOfEnvK_csimp : @blocksOfEnvK = @blocksOfEnv := by
  funext ge e
  exact blocksOfEnvK_eq ge e

end SafeCompCert.CsemDirect.Exec
