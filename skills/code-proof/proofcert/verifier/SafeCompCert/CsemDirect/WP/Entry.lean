/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.WP.Mem
import SafeCompCert.CsemDirect.Exec.Basic
import CompCert.Lib.MapsElementsProof
import SafeCompCert.CsemDirect.WP.Rules

/-!
# `CsemWP`, part 7: entry of an internal function

`Csem` allocates one block per parameter and local (`alloc_variables`, in declaration order,
blocks `nb, nb + 1, ...` where `nb` is the `nextblock` of the entry memory), then stores the
arguments into the blocks of the parameters (`bind_parameters`).  `Entry ge f m args e m₂`
packages what a proof needs about the resulting environment `e` and memory `m₂`:

* `env`: the `i`-th declaration is bound to block `nb + i`;
* `next`, `fr`, `wf`: `m₂` extends `m` by the new blocks and leaves `m` unchanged;
* `blocks`: every new block is a local block (`LBlock`, freeable on its whole size);
* `params`: the block of the `i`-th parameter holds the `i`-th argument.

`wp_entry_auto`: the entry step exists and the judgement holds if it holds for every such
`e`, `m₂`, provided the declarations have distinct positive names and the parameters are
non-volatile scalars (checked by `decide` on the function).  The executable `allocVars` /
`bindParams` of `Exec.Basic` give the existence.
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert

/-! ## Allocation -/

theorem allocVars_next (ge : CGenv) :
    ∀ (e : CEnv) (m : Mem) (vars : List (Ident × CType)),
      (Exec.allocVars ge e m vars).2.nextblock = m.nextblock + vars.length
  | _, _, [] => rfl
  | e, m, (id, ty) :: vars => by
      simp only [Exec.allocVars]
      rw [allocVars_next ge _ _ vars]
      simp only [Mem.alloc, List.length_cons]; bomega

theorem allocVars_wf (ge : CGenv) :
    ∀ (e : CEnv) (m : Mem) (vars : List (Ident × CType)), Mem.Wf m →
      Mem.Wf (Exec.allocVars ge e m vars).2
  | _, _, [], h => h
  | e, m, (id, ty) :: vars, h => by
      simp only [Exec.allocVars]
      exact allocVars_wf ge _ _ vars (Mem.wf_alloc m h _ _)

theorem allocVars_fr (ge : CGenv) :
    ∀ (e : CEnv) (m : Mem) (vars : List (Ident × CType)), Fr m (Exec.allocVars ge e m vars).2
  | _, m, [] => fr_refl m
  | e, m, (id, ty) :: vars => by
      simp only [Exec.allocVars]
      have h₁ : Fr m (Mem.alloc m 0 (sizeof ge.genvCenv ty)).1 :=
        fr_alloc (fr_refl m) (Nat.le_refl _) _ _
      have h₂ := allocVars_fr ge (e.set id ((Mem.alloc m 0 (sizeof ge.genvCenv ty)).2, ty))
        (Mem.alloc m 0 (sizeof ge.genvCenv ty)).1 vars
      exact fr_trans h₁ (Mem.unchangedOn_mono h₂ (fun b _ hb _ => by simp only [Mem.alloc]; bomega))

/-- A local block is kept by the later allocations. -/
theorem allocVars_lblock (ge : CGenv) :
    ∀ (e : CEnv) (m : Mem) (vars : List (Ident × CType)) {b : Block} {sz : Int},
      LBlock m b sz → b < m.nextblock → LBlock (Exec.allocVars ge e m vars).2 b sz
  | _, _, [], _, _, h, _ => h
  | e, m, (id, ty) :: vars, b, sz, h, hb => by
      simp only [Exec.allocVars]
      exact allocVars_lblock ge _ _ vars (lblock_alloc_other h (by bomega))
        (by simp [Mem.alloc]; bomega)

theorem allocVars_blocks (ge : CGenv) :
    ∀ (e : CEnv) (m : Mem) (vars : List (Ident × CType)), Mem.Wf m →
      ∀ i (h : i < vars.length),
        LBlock (Exec.allocVars ge e m vars).2 (m.nextblock + i) (sizeof ge.genvCenv vars[i].2)
  | _, _, [], _, i, h => absurd h (Nat.not_lt_zero _)
  | e, m, (id, ty) :: vars, hwf, i, h => by
      simp only [Exec.allocVars]
      cases i with
      | zero =>
          exact allocVars_lblock ge _ _ vars (lblock_alloc_same m hwf _) (by simp [Mem.alloc])
      | succ j =>
          have := allocVars_blocks ge (e.set id ((Mem.alloc m 0 (sizeof ge.genvCenv ty)).2, ty))
            (Mem.alloc m 0 (sizeof ge.genvCenv ty)).1 vars (Mem.wf_alloc m hwf _ _) j
            (by simpa using h)
          simpa [Mem.alloc, Nat.add_assoc, Nat.add_comm 1 j] using this

/-- The blocks of the declarations are uninitialised after the allocation. -/
theorem allocVars_undef (ge : CGenv) :
    ∀ (e : CEnv) (m : Mem) (vars : List (Ident × CType)), Mem.Wf m →
      ∀ i (h : i < vars.length),
        UndefAt (Exec.allocVars ge e m vars).2 (m.nextblock + i) (sizeof ge.genvCenv vars[i].2)
  | _, _, [], _, i, h => absurd h (Nat.not_lt_zero _)
  | e, m, (id, ty) :: vars, hwf, i, h => by
      simp only [Exec.allocVars]
      cases i with
      | zero =>
          exact allocVars_undef_keep ge _ _ vars (undefAt_alloc_same m hwf _) (by simp [Mem.alloc, Mem.validBlock])
      | succ j =>
          have := allocVars_undef ge (e.set id ((Mem.alloc m 0 (sizeof ge.genvCenv ty)).2, ty))
            (Mem.alloc m 0 (sizeof ge.genvCenv ty)).1 vars (Mem.wf_alloc m hwf _ _) j
            (by simpa using h)
          simpa [Mem.alloc, Nat.add_assoc, Nat.add_comm 1 j] using this
where
  allocVars_undef_keep (ge : CGenv) :
      ∀ (e : CEnv) (m : Mem) (vars : List (Ident × CType)) {b : Block} {sz : Int},
        UndefAt m b sz → Mem.validBlock m b = true → UndefAt (Exec.allocVars ge e m vars).2 b sz
    | _, _, [], _, _, h, _ => h
    | e, m, (id, ty) :: vars, b, sz, h, hb => by
        simp only [Exec.allocVars]
        exact allocVars_undef_keep ge _ _ vars (undefAt_alloc_other h hb _ _)
          (Mem.validBlock_alloc_old m _ _ hb)

/-- Names not declared keep their binding. -/
theorem allocVars_get_other (ge : CGenv) :
    ∀ (e : CEnv) (m : Mem) (vars : List (Ident × CType)) (x : Ident),
      x ∉ vars.map Prod.fst → (Exec.allocVars ge e m vars).1.get x = e.get x
  | _, _, [], _, _ => rfl
  | e, m, (id, ty) :: vars, x, hx => by
      simp only [Exec.allocVars]
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [allocVars_get_other ge _ _ vars x hx.2, PTree.get_set_ne hx.1]

theorem allocVars_get (ge : CGenv) :
    ∀ (e : CEnv) (m : Mem) (vars : List (Ident × CType)), (vars.map Prod.fst).Nodup →
      (∀ d ∈ vars, 1 ≤ d.1) →
      ∀ i (h : i < vars.length),
        (Exec.allocVars ge e m vars).1.get vars[i].1 = some (m.nextblock + i, vars[i].2)
  | _, _, [], _, _, i, h => absurd h (Nat.not_lt_zero _)
  | e, m, (id, ty) :: vars, hnd, hpos, i, h => by
      simp only [Exec.allocVars]
      simp only [List.map_cons, List.nodup_cons] at hnd
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero]
          rw [allocVars_get_other ge _ _ vars id hnd.1,
            PTree.get_set_same (hpos _ List.mem_cons_self)]
          rfl
      | succ j =>
          have := allocVars_get ge (e.set id ((Mem.alloc m 0 (sizeof ge.genvCenv ty)).2, ty))
            (Mem.alloc m 0 (sizeof ge.genvCenv ty)).1 vars hnd.2
            (fun d hd => hpos d (List.mem_cons_of_mem _ hd)) j (by simpa using h)
          simpa [Mem.alloc, Nat.add_assoc, Nat.add_comm 1 j] using this

/-- Every binding of the environment computed from the empty one is a declaration. -/
theorem allocVars_get_inv (ge : CGenv) :
    ∀ (e : CEnv) (m : Mem) (vars : List (Ident × CType)) (x : Ident) (b : Block) (ty : CType),
      (Exec.allocVars ge e m vars).1.get x = some (b, ty) →
      e.get x = some (b, ty) ∨
        ∃ i, ∃ h : i < vars.length, x = vars[i].1 ∧ b = m.nextblock + i ∧ ty = vars[i].2
  | _, _, [], _, _, _, h => .inl h
  | e, m, (id, ty₀) :: vars, x, b, ty, h => by
      simp only [Exec.allocVars] at h
      rcases allocVars_get_inv ge _ _ vars x b ty h with h' | ⟨i, hi, hx, hb, hty⟩
      · by_cases hx : x = id
        · subst hx
          rw [PTree.get_set_same (PTree.get_pos h')] at h'
          cases h'
          exact .inr ⟨0, by simp, rfl, rfl, rfl⟩
        · rw [PTree.get_set_ne hx] at h'
          exact .inl h'
      · refine .inr ⟨i + 1, by simpa using hi, by simpa using hx, ?_, by simpa using hty⟩
        rw [hb]; simp [Mem.alloc]; bomega

/-! ## Binding of the parameters -/

/-- A parameter type of the binding lemma: non-volatile, by value, block of the chunk's size. -/
def ScalarParam (ce : CompositeEnv) (ty : CType) : Prop :=
  ∃ chunk, accessMode ty = .By_value chunk ∧ typeIsVolatile ty = false ∧ sizeof ce ty = chunk.size

theorem bindParams_ok (ge : CGenv) (e : CEnv) :
    ∀ (params : List (Ident × CType)) (bs : List Block) (args : List Val) (m : Mem),
      Mem.Wf m → bs.Nodup → params.length = bs.length → args.length = params.length →
      (∀ i (h : i < params.length) (h' : i < bs.length),
        e.get params[i].1 = some (bs[i], params[i].2) ∧ ScalarParam ge.genvCenv params[i].2 ∧
        LBlock m bs[i] (sizeof ge.genvCenv params[i].2)) →
      ∃ m₂, Exec.bindParams ge e m params args = some m₂ ∧ Mem.Wf m₂ ∧
        m₂.nextblock = m.nextblock ∧
        Mem.UnchangedOn (fun b _ => b ∉ bs) m m₂ ∧
        (∀ b sz, LBlock m b sz → LBlock m₂ b sz) ∧
        ∀ i (h : i < params.length) (h' : i < bs.length) (h'' : i < args.length) chunk,
          accessMode params[i].2 = .By_value chunk →
          Mem.load chunk m₂ bs[i] 0 = some (Val.loadResult chunk args[i])
  | [], [], [], m, hwf, _, _, _, _ =>
      ⟨m, rfl, hwf, rfl, Mem.unchangedOn_refl _ _, fun _ _ h => h, fun i h => absurd h (by simp)⟩
  | (id, ty) :: params, b :: bs, v :: args, m, hwf, hnd, hl, ha, h => by
      obtain ⟨hget, ⟨chunk, hacc, hvol, hsz⟩, hlb⟩ := h 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at hget hacc hvol hsz hlb
      rw [hsz] at hlb
      obtain ⟨m₁, hs⟩ := lblock_store_exists hlb v
      simp only [List.nodup_cons] at hnd
      have hwf₁ := Mem.wf_store hwf hlb.pos hs
      obtain ⟨m₂, hb, hwf₂, hn₂, hu, hlbs, hloads⟩ := bindParams_ok ge e params bs args m₁ hwf₁ hnd.2
        (by simpa using hl) (by simpa using ha) (fun i hi hi' => by
          obtain ⟨g, sc, lb⟩ := h (i + 1) (by simpa using hi) (by simpa using hi')
          exact ⟨by simpa using g, by simpa using sc, lblock_store hs (by simpa using lb)⟩)
      refine ⟨m₂, ?_, hwf₂, by rw [hn₂, Mem.nextblock_store hs], ?_, ?_, ?_⟩
      · have h0 : Ptrofs.unsigned Ptrofs.zero = 0 := rfl
        simp only [Exec.bindParams, hget, beq_self_eq_true, if_true, Exec.assignLoc, hacc, hvol,
          Bool.false_eq_true, if_false, Mem.storev, h0, hs]
        exact hb
      · exact Mem.unchangedOn_trans
          (LocalStore.store_unchanged hs (P := fun b' => b' ∉ b :: bs) (by simp))
          (Mem.unchangedOn_mono hu (fun b' _ hb' _ he => hb' (List.mem_cons_of_mem _ he)))
      · exact fun b' sz h' => hlbs b' sz (lblock_store hs h')
      · intro i hi hi' hi'' chunk' hacc'
        cases i with
        | zero =>
            simp only [List.getElem_cons_zero] at hacc' ⊢
            rw [hacc] at hacc'; cases hacc'
            have hl₁ := lblock_load_store hlb hs
            exact Mem.load_unchangedOn hu (Mem.validBlock_store hs ▸ valid_of_load hwf₁ hl₁) (fun _ _ _ => hnd.1) hl₁
        | succ j =>
            simpa using hloads j (by simpa using hi) (by simpa using hi') (by simpa using hi'')
              chunk' (by simpa using hacc')
  | [], _ :: _, _, _, _, _, hl, _, _ => absurd hl (by simp)
  | _ :: _, [], _, _, _, _, hl, _, _ => absurd hl (by simp)
  | [], [], _ :: _, _, _, _, _, ha, _ => absurd ha (by simp)
  | _ :: _, _ :: _, [], _, _, _, _, ha, _ => absurd ha (by simp)

/-! ## The entry rule -/

/-- What a proof knows after the entry of `f` from memory `m` with arguments `args`. -/
structure Entry (ge : CGenv) (f : Function) (m : Mem) (args : List Val) (e : CEnv) (m₂ : Mem) :
    Prop where
  /-- the `i`-th declaration is bound to the block `m.nextblock + i` -/
  env : ∀ i (h : i < (f.fnParams ++ f.fnVars).length),
    e.get (f.fnParams ++ f.fnVars)[i].1 = some (m.nextblock + i, (f.fnParams ++ f.fnVars)[i].2)
  /-- one new block per declaration -/
  next : m₂.nextblock = m.nextblock + (f.fnParams ++ f.fnVars).length
  /-- the caller's memory is unchanged -/
  fr : Fr m m₂
  /-- the memory is well formed -/
  wf : Mem.Wf m₂
  /-- the new blocks are local blocks of the size of their types -/
  blocks : ∀ i (h : i < (f.fnParams ++ f.fnVars).length),
    LBlock m₂ (m.nextblock + i) (sizeof ge.genvCenv (f.fnParams ++ f.fnVars)[i].2)
  /-- the parameters hold the arguments -/
  params : ∀ i (h : i < f.fnParams.length) (h' : i < args.length) chunk,
    accessMode f.fnParams[i].2 = .By_value chunk →
    Mem.load chunk m₂ (m.nextblock + i) 0 = some (Val.loadResult chunk args[i])
  /-- the environment is the one computed by `Exec.allocVars` -/
  envEq : e = (Exec.allocVars ge emptyEnv m (f.fnParams ++ f.fnVars)).1
  /-- every binding is a declaration -/
  env_inv : ∀ x b ty, e.get x = some (b, ty) → ∃ i, ∃ h : i < (f.fnParams ++ f.fnVars).length,
    x = (f.fnParams ++ f.fnVars)[i].1 ∧ b = m.nextblock + i ∧ ty = (f.fnParams ++ f.fnVars)[i].2

/-- The boolean check of `ScalarParam`. -/
def scalarParamB (ce : CompositeEnv) (ty : CType) : Bool :=
  match accessMode ty with
  | .By_value chunk => !typeIsVolatile ty && sizeof ce ty == chunk.size
  | _ => false

theorem scalarParam_of {ce : CompositeEnv} {ty : CType} (h : scalarParamB ce ty = true) :
    ScalarParam ce ty := by
  unfold scalarParamB at h
  split at h
  · rename_i chunk hacc
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at h
    exact ⟨chunk, hacc, h.1, h.2⟩
  · cases h

/-- The syntactic conditions of the entry rule on a function (checked by `decide`). -/
def entryCheck (ce : CompositeEnv) (f : Function) : Bool :=
  ((f.fnParams ++ f.fnVars).map Prod.fst).Nodup &&
    (f.fnParams ++ f.fnVars).all (fun d => decide (1 ≤ d.1)) &&
    f.fnParams.all (fun p => scalarParamB ce p.2)

theorem listNorepet_of_nodup {l : List Ident} (h : l.Nodup) : ListNorepet l := by
  induction l with
  | nil => exact .list_norepet_nil
  | cons x xs ih =>
      simp only [List.nodup_cons] at h
      exact .list_norepet_cons x xs h.1 (ih h.2)

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace}

/-- **The entry step** (with the uninitialised variables) of an internal function whose declarations pass `entryCheck`, for
arguments of the right number, from a well-formed memory: deterministic, to the body with the
facts `Entry`. -/
theorem entry_det_undef {f : Function} {args : List Val} {k : Cont} {m : Mem}
    (hchk : entryCheck c.ge.genvCenv f = true) (hlen : args.length = f.fnParams.length)
    (hwf : Mem.Wf m) :
    ∃ e m₂, Entry c.ge f m args e m₂ ∧
      DetStep c.S c.ge (.Callstate (.Internal f) args k m) E0 (.State f f.fnBody k e m₂) ∧
      ∀ i (h : i < (f.fnParams ++ f.fnVars).length), f.fnParams.length ≤ i →
        UndefAt m₂ (m.nextblock + i) (sizeof c.ge.genvCenv (f.fnParams ++ f.fnVars)[i].2) := by
  simp only [entryCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hnd, hpos⟩, hsc⟩ := hchk
  let decls := f.fnParams ++ f.fnVars
  let r := Exec.allocVars c.ge emptyEnv m decls
  have hlt : ∀ i, i < f.fnParams.length → i < decls.length := fun i hi => by
    simp only [decls, List.length_append]; omega
  let bs : List Block := (List.range f.fnParams.length).map (m.nextblock + ·)
  have hbs_len : bs.length = f.fnParams.length := by simp [bs]
  have hbs_get : ∀ i (h : i < bs.length), bs[i] = m.nextblock + i := by simp [bs]
  obtain ⟨m₂, hb, hwf₂, hn₂, hu, hlbs, hloads⟩ := bindParams_ok c.ge r.1 f.fnParams bs args r.2
    (allocVars_wf c.ge _ _ _ hwf)
    (by simp only [bs]; exact List.Pairwise.map _ (fun a b h => by bomega) List.nodup_range)
    hbs_len.symm hlen (fun i hi hi' => by
      have hd : decls[i]'(hlt i hi) = f.fnParams[i] := List.getElem_append_left hi
      refine ⟨?_, scalarParam_of (hsc _ (List.getElem_mem hi)), ?_⟩
      · rw [hbs_get i hi', ← hd]
        exact allocVars_get c.ge emptyEnv m decls hnd hpos i (hlt i hi)
      · rw [hbs_get i hi', ← hd]
        exact allocVars_blocks c.ge emptyEnv m decls hwf i (hlt i hi))
  have hdet := det_internal (S := c.S) (ge := c.ge) (vargs := args) (k := k)
    (listNorepet_of_nodup (by simpa [varNames] using hnd))
    (Exec.allocVars_sound c.ge emptyEnv m decls) (Exec.bindParams_sound c.ge r.1 r.2 _ _ hb)
    (fun p hp => by
      obtain ⟨_, _, hv, _⟩ := scalarParam_of (hsc p hp)
      exact hv)
  have hnext₀ : r.2.nextblock = m.nextblock + decls.length := allocVars_next c.ge _ _ _
  refine ⟨r.1, m₂, ?_, hdet, fun i h hi => undefAt_unchanged hu
    (allocVars_undef c.ge emptyEnv m decls hwf i h)
    (by
      have : decls.length = (f.fnParams ++ f.fnVars).length := rfl
      simp only [Mem.validBlock, decide_eq_true_eq]; rw [hnext₀]; bomega) fun o _ _ hmem => by
      simp only [bs, List.mem_map, List.mem_range] at hmem
      obtain ⟨j, hj, hj'⟩ := hmem
      bomega⟩
  have hnext : r.2.nextblock = m.nextblock + decls.length := allocVars_next c.ge _ _ _
  refine ⟨fun i h => allocVars_get c.ge emptyEnv m decls hnd hpos i h, by rw [hn₂, hnext],
    fr_trans (allocVars_fr c.ge _ _ _) (Mem.unchangedOn_mono hu fun b _ hb' _ hmem => ?_), hwf₂,
    fun i h => hlbs _ _ (allocVars_blocks c.ge emptyEnv m decls hwf i h), ?_, rfl,
    fun x b ty hx => (allocVars_get_inv c.ge emptyEnv m decls x b ty hx).resolve_left
      (by simp [emptyEnv, PTree.empty, PTree.get])⟩
  · simp only [bs, List.mem_map, List.mem_range] at hmem
    obtain ⟨j, _, rfl⟩ := hmem
    bomega
  · intro i hi hi' chunk hacc
    have := hloads i hi (by rw [hbs_len]; exact hi) hi' chunk hacc
    rwa [hbs_get] at this

/-- **The entry step** of an internal function whose declarations pass `entryCheck`, for
arguments of the right number, from a well-formed memory: deterministic, to the body with the
facts `Entry`. -/
theorem entry_det {f : Function} {args : List Val} {k : Cont} {m : Mem}
    (hchk : entryCheck c.ge.genvCenv f = true) (hlen : args.length = f.fnParams.length)
    (hwf : Mem.Wf m) :
    ∃ e m₂, Entry c.ge f m args e m₂ ∧
      DetStep c.S c.ge (.Callstate (.Internal f) args k m) E0 (.State f f.fnBody k e m₂) :=
  let ⟨e, m₂, h1, h2, _⟩ := entry_det_undef (c := c) (k := k) hchk hlen hwf
  ⟨e, m₂, h1, h2⟩

/-- **Entry rule**: the entry of an internal function whose declarations pass `entryCheck`, for
arguments of the right number. -/
theorem wp_entry_auto {f : Function} {args : List Val} {k : Cont} {m : Mem}
    (hchk : entryCheck c.ge.genvCenv f = true) (hlen : args.length = f.fnParams.length)
    (hw : ∀ e m₂, Entry c.ge f m args e m₂ → Wp c Q n t (.State f f.fnBody k e m₂)) :
    Wp c Q n t (.Callstate (.Internal f) args k m) := by
  intro hE hI
  obtain ⟨e, m₂, hent, hdet⟩ := entry_det (c := c) (k := k) hchk hlen hI.1
  exact wp_det hdet (hw e m₂ hent) hE hI

/-! ## Freeing the frame at return -/

theorem mem_blocksOfEnv {ge : CGenv} {e : CEnv} {x : Block × Int × Int}
    (hx : x ∈ blocksOfEnv ge e) : ∃ id ty, e.get id = some (x.1, ty) ∧ x.2.1 = 0 ∧
      x.2.2 = sizeof ge.genvCenv ty := by
  simp only [blocksOfEnv, List.mem_map] at hx
  obtain ⟨⟨id, b, ty⟩, hm, rfl⟩ := hx
  exact ⟨id, ty, (PTree.mem_elements_iff e id (b, ty)).1 hm, rfl, rfl⟩

theorem blocksOfEnv_nodup {ge : CGenv} {e : CEnv}
    (hinj : ∀ x y b ty ty', e.get x = some (b, ty) → e.get y = some (b, ty') → x = y) :
    ((blocksOfEnv ge e).map Prod.fst).Nodup := by
  have hk := PTree.elementsKeysNodup e
  simp only [blocksOfEnv, List.map_map]
  have : ∀ l : List (Ident × Block × CType), (∀ p ∈ l, e.get p.1 = some p.2) →
      (l.map Prod.fst).Nodup → (l.map (Prod.fst ∘ blockOfBinding ge)).Nodup := by
    intro l hl hnd
    induction l with
    | nil => simp
    | cons q l ih =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd ⊢
        refine ⟨?_, ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) hnd.2⟩
        rintro ⟨q', hq', heq⟩
        obtain ⟨id, b, ty⟩ := q
        obtain ⟨id', b', ty'⟩ := q'
        simp only [Function.comp, blockOfBinding] at heq
        subst heq
        have h1 := hl _ List.mem_cons_self
        have h2 := hl _ (List.mem_cons_of_mem _ hq')
        have := hinj id' id b' ty' ty h2 h1
        subst this
        exact hnd.1 ⟨_, hq', rfl⟩
  exact this _ (fun p hp => (PTree.mem_elements_iff e p.1 p.2).1 hp) hk

/-- **The frame can be freed at return** if its blocks are still local blocks: `free_list`
succeeds and leaves the caller's memory unchanged. -/
theorem Entry.free {ge : CGenv} {f : Function} {m : Mem} {args : List Val} {e : CEnv}
    {m₂ : Mem} (hent : Entry ge f m args e m₂) {m' : Mem}
    (hlb : ∀ i (h : i < (f.fnParams ++ f.fnVars).length),
      LBlock m' (m.nextblock + i) (sizeof ge.genvCenv (f.fnParams ++ f.fnVars)[i].2)) :
    ∃ m'', Mem.freeList m' (blocksOfEnv ge e) = some m'' ∧
      Mem.UnchangedOn (fun b _ => b < m.nextblock) m' m'' := by
  have hinj : ∀ x y b ty ty', e.get x = some (b, ty) → e.get y = some (b, ty') → x = y := by
    intro x y b ty ty' hx hy
    obtain ⟨i, hi, rfl, rfl, rfl⟩ := hent.env_inv x _ _ hx
    obtain ⟨j, hj, rfl, hij, rfl⟩ := hent.env_inv y _ _ hy
    have : i = j := by bomega
    subst this
    rfl
  have hmem : ∀ x ∈ blocksOfEnv ge e, x.2.1 = 0 ∧ LBlock m' x.1 x.2.2 ∧ m.nextblock ≤ x.1 := by
    intro x hx
    obtain ⟨id, ty, hg, h0, hsz⟩ := mem_blocksOfEnv hx
    obtain ⟨i, hi, -, hb, rfl⟩ := hent.env_inv id _ _ hg
    refine ⟨h0, ?_, by rw [hb]; bomega⟩
    rw [hsz, hb]; exact hlb i hi
  obtain ⟨m'', hf⟩ := freeList_exists _ (fun x hx => ⟨(hmem x hx).1, (hmem x hx).2.1⟩)
    (blocksOfEnv_nodup hinj)
  exact ⟨m'', hf, LocalStore.freeList_unchanged hf fun x hx => by
    have := (hmem x hx).2.2; bomega⟩

end WP
end CsemDirect
end SafeCompCert
