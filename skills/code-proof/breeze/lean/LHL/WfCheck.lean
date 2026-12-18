-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

/-
  The effective well-formedness checker: an untrusted layer over
  `LHL.Core`, verified against the relational static semantics there.

  `checkProgram prog = true ↔ WfProgram prog`, so well-formedness of a
  concrete program is discharged by `decide`; this module also carries
  `TotalExpr.eval_ok`.  The checker is quasi-linear: the declaration lists are
  indexed once into balanced trees (`Std.TreeSet` of names,
  `Std.TreeMap` for the procedure table), every syntax node is then
  visited once with a logarithmic lookup per identifier occurrence or
  call, and the index is shared by all procedures, never rebuilt.
-/

import LHL.Wf
import Std

namespace LHL

/-! ## Indexed declaration environments -/

/-- Names of one sort of identifier, indexed for logarithmic lookup. -/
abbrev NameSet := Std.TreeSet String compare

abbrev ProcMap := Std.TreeMap String Proc compare

def varSet (l : List Var) : NameSet :=
  Std.TreeSet.ofList (l.map Var.name)

def gvarSet (l : List GVar) : NameSet :=
  Std.TreeSet.ofList (l.map GVar.name)

def gavarSet (l : List GAVar) : NameSet :=
  Std.TreeSet.ofList (l.map GAVar.name)

/-- The procedure table indexed by name; inserting the head over the
    tail's map makes the first declaration win, like `findProc`. -/
def procMap : List (PName × Proc) → ProcMap
  | [] => ∅
  | (p, proc) :: t => (procMap t).insert p.name proc

theorem PName.eq_of_name {p q : PName} (h : p.name = q.name) :
    p = q := by
  cases p with
  | mk a =>
      cases q with
      | mk b =>
          simp only [PName.mk.injEq]
          exact h

theorem procMap_lookup :
    ∀ (procs : List (PName × Proc)) (p : PName),
      (procMap procs)[p.name]? = findProc procs p := by
  intro procs
  induction procs with
  | nil =>
      intro p
      exact Std.TreeMap.getElem?_emptyc
  | cons head t ih =>
      obtain ⟨p₀, proc⟩ := head
      intro p
      by_cases hpp : p₀ = p
      · subst hpp
        show ((procMap t).insert p₀.name proc)[p₀.name]? = _
        rw [Std.TreeMap.getElem?_insert,
          ite_eq_left (Std.compare_eq_iff_eq.mpr rfl)]
        simp [findProc]
      · have hname : p.name ≠ p₀.name :=
          fun hn => hpp (PName.eq_of_name hn.symm)
        have hcmp : ¬ compare p₀.name p.name = Ordering.eq :=
          fun hc => hname (Std.compare_eq_iff_eq.mp hc).symm
        show ((procMap t).insert p₀.name proc)[p.name]? = _
        rw [Std.TreeMap.getElem?_insert, ite_eq_right hcmp]
        simp only [findProc, ite_eq_right hpp]
        exact ih p

theorem mem_varSet (LV : List Var) (x : Var) :
    (varSet LV).contains x.name = true ↔ x ∈ LV := by
  simp only [varSet, Std.TreeSet.contains_iff_mem,
    Std.TreeSet.mem_ofList, List.contains_iff_mem, List.mem_map]
  constructor
  · intro h
    obtain ⟨y, hy, hname⟩ := h
    cases y with
    | mk yn =>
        cases x with
        | mk xn =>
            subst hname
            exact hy
  · intro h
    exact ⟨x, h, rfl⟩

theorem mem_gvarSet (GV : List GVar) (gx : GVar) :
    (gvarSet GV).contains gx.name = true ↔ gx ∈ GV := by
  simp only [gvarSet, Std.TreeSet.contains_iff_mem,
    Std.TreeSet.mem_ofList, List.contains_iff_mem, List.mem_map]
  constructor
  · intro h
    obtain ⟨y, hy, hname⟩ := h
    cases y with
    | mk yn =>
        cases gx with
        | mk xn =>
            subst hname
            exact hy
  · intro h
    exact ⟨gx, h, rfl⟩

theorem mem_gavarSet (GA : List GAVar) (ga : GAVar) :
    (gavarSet GA).contains ga.name = true ↔ ga ∈ GA := by
  simp only [gavarSet, Std.TreeSet.contains_iff_mem,
    Std.TreeSet.mem_ofList, List.contains_iff_mem, List.mem_map]
  constructor
  · intro h
    obtain ⟨y, hy, hname⟩ := h
    cases y with
    | mk yn =>
        cases ga with
        | mk xn =>
            subst hname
            exact hy
  · intro h
    exact ⟨ga, h, rfl⟩

/-! ## The checker over indexed environments -/

def wfExprB (LV GV GA : NameSet) : Expr → Bool
  | .lit _ => true
  | .lvar x => LV.contains x.name
  | .gvar gx => GV.contains gx.name
  | .aread ga idx => GA.contains ga.name && wfExprB LV GV GA idx
  | .intBinop _ e₁ e₂ => wfExprB LV GV GA e₁ && wfExprB LV GV GA e₂
  | .intUnop _ e => wfExprB LV GV GA e
  | .bvLit _ _ => true
  | .bvCast _ e => wfExprB LV GV GA e
  | .bvSCast _ e => wfExprB LV GV GA e
  | .bvUnop _ _ e => wfExprB LV GV GA e
  | .bvBinop _ _ e₁ e₂ => wfExprB LV GV GA e₁ && wfExprB LV GV GA e₂

def wfBExprB (LV GV GA : NameSet) : BExpr → Bool
  | .tt => true
  | .ff => true
  | .intCmp _ e₁ e₂ => wfExprB LV GV GA e₁ && wfExprB LV GV GA e₂
  | .bvCmp _ _ e₁ e₂ => wfExprB LV GV GA e₁ && wfExprB LV GV GA e₂
  | .not b => wfBExprB LV GV GA b
  | .and b₁ b₂ => wfBExprB LV GV GA b₁ && wfBExprB LV GV GA b₂
  | .or b₁ b₂ => wfBExprB LV GV GA b₁ && wfBExprB LV GV GA b₂

def totalExprB : Expr → Bool
  | .lit _ => true
  | .gvar _ => true
  | .intBinop .add e₁ e₂ => totalExprB e₁ && totalExprB e₂
  | .intBinop .sub e₁ e₂ => totalExprB e₁ && totalExprB e₂
  | .intBinop .mul e₁ e₂ => totalExprB e₁ && totalExprB e₂
  | .intBinop .div e (.lit n) => totalExprB e && decide (n ≠ 0)
  | .intBinop .div _ _ => false
  | .intBinop .mod e (.lit n) => totalExprB e && decide (n ≠ 0)
  | .intBinop .mod _ _ => false
  | .intUnop _ e => totalExprB e
  | .bvLit _ _ => true
  | .bvCast _ e => totalExprB e
  | .bvSCast _ e => totalExprB e
  | .bvUnop _ _ e => totalExprB e
  | .bvBinop _ op e₁ e₂ => op.total && totalExprB e₁ && totalExprB e₂
  | _ => false

def wfCmdB (GV GA : NameSet) (PM : ProcMap) (LV : NameSet) :
    Cmd → Bool
  | .skip => true
  | .lassign x e => LV.contains x.name && wfExprB LV GV GA e
  | .gassign gx e => GV.contains gx.name && wfExprB LV GV GA e
  | .store ga idx val =>
      GA.contains ga.name && wfExprB LV GV GA idx &&
        wfExprB LV GV GA val
  | .havocL x => LV.contains x.name
  | .havocG gx => GV.contains gx.name
  | .assert b => wfBExprB LV GV GA b
  | .assume b => wfBExprB LV GV GA b
  | .ret => true
  | .retv e => wfExprB LV GV GA e
  | .call p args =>
      match PM[p.name]? with
      | some proc =>
          decide (args.length = proc.params.length) &&
            args.all (wfExprB LV GV GA)
      | none => false
  | .lcall x p args =>
      LV.contains x.name &&
        match PM[p.name]? with
        | some proc =>
            decide (args.length = proc.params.length) &&
              args.all (wfExprB LV GV GA)
        | none => false
  | .seq c₁ c₂ => wfCmdB GV GA PM LV c₁ && wfCmdB GV GA PM LV c₂
  | .ite b c₁ c₂ =>
      wfBExprB LV GV GA b && wfCmdB GV GA PM LV c₁ &&
        wfCmdB GV GA PM LV c₂
  | .whileDo b c => wfBExprB LV GV GA b && wfCmdB GV GA PM LV c

/-- Duplicate-freedom of a name list, checked against a growing
    indexed set: one logarithmic lookup and insertion per name. -/
def nodupB : List String → NameSet → Bool
  | [], _ => true
  | x :: xs, s => if s.contains x then false else nodupB xs (s.insert x)

theorem nodupB_correct (l : List String) (s : NameSet) :
    nodupB l s = true ↔ l.Nodup ∧ ∀ x ∈ l, s.contains x = false := by
  induction l generalizing s with
  | nil => simp [nodupB]
  | cons x xs ih =>
      by_cases hc : s.contains x = true
      · have hfalse : nodupB (x :: xs) s = false := by
          simp [nodupB, hc]
        rw [hfalse]
        constructor
        · intro h
          simp at h
        · intro h
          have hcon := h.2 x List.mem_cons_self
          rw [hc] at hcon
          simp at hcon
      · have hcf : s.contains x = false := by
          cases h2 : s.contains x with
          | true => exact absurd h2 hc
          | false => rfl
        have hrec : nodupB (x :: xs) s = nodupB xs (s.insert x) := by
          simp [nodupB, hcf]
        rw [hrec, ih]
        constructor
        · intro h
          obtain ⟨hnd, hdisj⟩ := h
          refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
          · intro hx
            have hcon := hdisj x hx
            rw [Std.TreeSet.contains_insert_self] at hcon
            simp at hcon
          · intro y hy
            cases List.mem_cons.mp hy with
            | inl hyx =>
                subst hyx
                exact hcf
            | inr hyxs =>
                have hcon := hdisj y hyxs
                rw [Std.TreeSet.contains_insert] at hcon
                exact (Bool.or_eq_false_iff.mp hcon).2
        · intro h
          obtain ⟨hnd, hdisj⟩ := h
          have hxnd : x ∉ xs := (List.nodup_cons.mp hnd).1
          refine ⟨(List.nodup_cons.mp hnd).2, ?_⟩
          intro y hy
          rw [Std.TreeSet.contains_insert]
          apply Bool.or_eq_false_iff.mpr
          refine ⟨?_, hdisj y (List.mem_cons_of_mem x hy)⟩
          by_cases hyx : y = x
          · subst hyx
            exact absurd hy hxnd
          · have hne : ¬ compare x y = Ordering.eq :=
              fun hc2 => hyx (Std.compare_eq_iff_eq.mp hc2).symm
            simp [hne]

theorem List.Nodup.of_map_name {α : Type} {name : α → String}
    {l : List α} :
    (l.map name).Nodup → l.Nodup := by
  induction l with
  | nil =>
      intro _
      exact List.nodup_nil
  | cons a l ih =>
      intro h
      rw [List.map_cons, List.nodup_cons] at h
      rw [List.nodup_cons]
      refine ⟨fun ha => h.1 ?_, ih h.2⟩
      rw [List.mem_map]
      exact ⟨a, ha, rfl⟩


theorem List.Nodup.map_name {α : Type} {name : α → String}
    (hinj : Function.Injective name) {l : List α} (h : l.Nodup) :
    (l.map name).Nodup := by
  induction l with
  | nil =>
      exact List.nodup_nil
  | cons a l ih =>
      rw [List.map_cons, List.nodup_cons]
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
      refine ⟨fun hm => ?_, ih hl⟩
      rw [List.mem_map] at hm
      obtain ⟨b, hb, hname⟩ := hm
      have hba : b = a := hinj hname
      subst hba
      exact ha hb

/-- Duplicate-freedom of an identifier list, via its names. -/
theorem nodup_names {α : Type} {name : α → String}
    (hinj : Function.Injective name) (l : List α) :
    nodupB (l.map name) ∅ = true ↔ l.Nodup := by
  rw [nodupB_correct]
  constructor
  · intro h
    exact List.Nodup.of_map_name h.1
  · intro h
    refine ⟨?_, ?_⟩
    · exact List.Nodup.map_name hinj h
    · intro x _
      exact Std.TreeSet.contains_emptyc

theorem Var.name_injective : Function.Injective Var.name := by
  intro a b h
  cases a
  cases b
  exact congrArg Var.mk h

theorem GVar.name_injective : Function.Injective GVar.name := by
  intro a b h
  cases a
  cases b
  exact congrArg GVar.mk h

theorem GAVar.name_injective : Function.Injective GAVar.name := by
  intro a b h
  cases a
  cases b
  exact congrArg GAVar.mk h

theorem PName.name_injective : Function.Injective PName.name :=
  fun _ _ h => PName.eq_of_name h

def wfProcB (GV GA : NameSet) (PM : ProcMap) (proc : Proc) : Bool :=
  nodupB ((proc.params ++ proc.locals).map Var.name) ∅ &&
  wfCmdB GV GA PM (varSet (proc.params ++ proc.locals)) proc.body

/-- The checker against a shared, pre-built index: array sizes total
    and in scope, every procedure body in scope, `main` present with
    no parameters. -/
def checkWith (GV GA : NameSet) (PM : ProcMap) (prog : Program) :
    Bool :=
  nodupB (prog.ints.map GVar.name) ∅ &&
  nodupB ((arrNames prog).map GAVar.name) ∅ &&
  nodupB ((prog.procs.map Prod.fst).map PName.name) ∅ &&
  prog.arrays.all
    (fun p => wfExprB (varSet []) GV (gavarSet []) p.2 &&
      totalExprB p.2) &&
  prog.procs.all (fun p => wfProcB GV GA PM p.2) &&
  (match PM[prog.main.name]? with
   | some proc => decide (proc.params = [])
   | none => false)

/-- The effective checker: build the index once, then check. -/
def checkProgram (prog : Program) : Bool :=
  checkWith (gvarSet prog.ints) (gavarSet (arrNames prog))
    (procMap prog.procs) prog

/-! ## The checker is verified against the relational semantics -/

theorem wfExprB_correct (LV : List Var) (GV : List GVar)
    (GA : List GAVar) (e : Expr) :
    wfExprB (varSet LV) (gvarSet GV) (gavarSet GA) e = true ↔
      WfExpr LV GV GA e := by
  induction e with
  | lit n =>
      simp only [wfExprB]
      constructor
      · intro _
        exact WfExpr.lit n
      · intro _
        trivial
  | lvar x =>
      simp only [wfExprB, mem_varSet]
      constructor
      · intro h
        exact WfExpr.lvar h
      · intro h
        cases h with
        | lvar hm => exact hm
  | gvar gx =>
      simp only [wfExprB, mem_gvarSet]
      constructor
      · intro h
        exact WfExpr.gvar h
      · intro h
        cases h with
        | gvar hm => exact hm
  | aread ga idx ih =>
      simp only [wfExprB, Bool.and_eq_true, mem_gavarSet, ih]
      constructor
      · intro h
        exact WfExpr.aread h.1 h.2
      · intro h
        cases h with
        | aread hm hw => exact ⟨hm, hw⟩
  | intBinop op e₁ e₂ ih₁ ih₂ =>
      simp only [wfExprB, Bool.and_eq_true, ih₁, ih₂]
      constructor
      · intro h
        exact WfExpr.intBinop h.1 h.2
      · intro h
        cases h with
        | intBinop h₁ h₂ => exact ⟨h₁, h₂⟩
  | intUnop op e ih =>
      simp only [wfExprB, ih]
      constructor
      · intro h
        exact WfExpr.intUnop h
      · intro h
        cases h with
        | intUnop hw => exact hw
  | bvLit w n =>
      simp only [wfExprB]
      constructor
      · intro _
        exact WfExpr.bvLit w n
      · intro _
        trivial
  | bvCast w e ih =>
      simp only [wfExprB, ih]
      constructor
      · intro h
        exact WfExpr.bvCast h
      · intro h
        cases h with
        | bvCast hw => exact hw
  | bvSCast w e ih =>
      simp only [wfExprB, ih]
      constructor
      · intro h
        exact WfExpr.bvSCast h
      · intro h
        cases h with
        | bvSCast hw => exact hw
  | bvUnop w op e ih =>
      simp only [wfExprB, ih]
      constructor
      · intro h
        exact WfExpr.bvUnop h
      · intro h
        cases h with
        | bvUnop hw => exact hw
  | bvBinop w op e₁ e₂ ih₁ ih₂ =>
      simp only [wfExprB, Bool.and_eq_true, ih₁, ih₂]
      constructor
      · intro h
        exact WfExpr.bvBinop h.1 h.2
      · intro h
        cases h with
        | bvBinop h₁ h₂ => exact ⟨h₁, h₂⟩

theorem wfBExprB_correct (LV : List Var) (GV : List GVar)
    (GA : List GAVar) (b : BExpr) :
    wfBExprB (varSet LV) (gvarSet GV) (gavarSet GA) b = true ↔
      WfBExpr LV GV GA b := by
  induction b with
  | tt =>
      simp only [wfBExprB]
      constructor
      · intro _
        exact WfBExpr.tt
      · intro _
        trivial
  | ff =>
      simp only [wfBExprB]
      constructor
      · intro _
        exact WfBExpr.ff
      · intro _
        trivial
  | intCmp op e₁ e₂ =>
      simp only [wfBExprB, Bool.and_eq_true, wfExprB_correct]
      constructor
      · intro h
        exact WfBExpr.intCmp h.1 h.2
      · intro h
        cases h with
        | intCmp h₁ h₂ => exact ⟨h₁, h₂⟩
  | bvCmp w op e₁ e₂ =>
      simp only [wfBExprB, Bool.and_eq_true, wfExprB_correct]
      constructor
      · intro h
        exact WfBExpr.bvCmp h.1 h.2
      · intro h
        cases h with
        | bvCmp h₁ h₂ => exact ⟨h₁, h₂⟩
  | not b ih =>
      simp only [wfBExprB, ih]
      constructor
      · intro h
        exact WfBExpr.not h
      · intro h
        cases h with
        | not hw => exact hw
  | and b₁ b₂ ih₁ ih₂ =>
      simp only [wfBExprB, Bool.and_eq_true, ih₁, ih₂]
      constructor
      · intro h
        exact WfBExpr.and h.1 h.2
      · intro h
        cases h with
        | and h₁ h₂ => exact ⟨h₁, h₂⟩
  | or b₁ b₂ ih₁ ih₂ =>
      simp only [wfBExprB, Bool.and_eq_true, ih₁, ih₂]
      constructor
      · intro h
        exact WfBExpr.or h.1 h.2
      · intro h
        cases h with
        | or h₁ h₂ => exact ⟨h₁, h₂⟩

theorem totalExprB_correct (e : Expr) :
    totalExprB e = true ↔ TotalExpr e := by
  induction e with
  | lit n =>
      simp only [totalExprB]
      constructor
      · intro _
        exact TotalExpr.lit n
      · intro _
        trivial
  | lvar x =>
      simp only [totalExprB]
      constructor
      · intro h
        simp at h
      · intro h
        cases h
  | gvar gx =>
      simp only [totalExprB]
      constructor
      · intro _
        exact TotalExpr.gvar gx
      · intro _
        trivial
  | aread ga idx ih =>
      simp only [totalExprB]
      constructor
      · intro h
        simp at h
      · intro h
        cases h
  | intBinop op e₁ e₂ ih₁ ih₂ =>
      cases op with
      | add =>
          simp only [totalExprB, Bool.and_eq_true, ih₁, ih₂]
          constructor
          · intro h
            exact TotalExpr.intBinop_nodiv (Or.inl rfl) h.1 h.2
          · intro h
            cases h with
            | intBinop_nodiv _ h₁ h₂ => exact ⟨h₁, h₂⟩
      | sub =>
          simp only [totalExprB, Bool.and_eq_true, ih₁, ih₂]
          constructor
          · intro h
            exact TotalExpr.intBinop_nodiv
              (Or.inr (Or.inl rfl)) h.1 h.2
          · intro h
            cases h with
            | intBinop_nodiv _ h₁ h₂ => exact ⟨h₁, h₂⟩
      | mul =>
          simp only [totalExprB, Bool.and_eq_true, ih₁, ih₂]
          constructor
          · intro h
            exact TotalExpr.intBinop_nodiv
              (Or.inr (Or.inr rfl)) h.1 h.2
          · intro h
            cases h with
            | intBinop_nodiv _ h₁ h₂ => exact ⟨h₁, h₂⟩
      | div =>
          cases e₂ with
          | lit n =>
              simp only [totalExprB, Bool.and_eq_true, ih₁,
                decide_eq_true_eq]
              constructor
              · intro h
                exact TotalExpr.intBinop_div h.1 h.2
              · intro h
                cases h with
                | intBinop_div hT hn => exact ⟨hT, hn⟩
                | intBinop_nodiv hop _ _ =>
                    rcases hop with r | r | r <;> simp at r
          | _ =>
              simp only [totalExprB]
              constructor
              · intro h
                simp at h
              · intro h
                cases h with
                | intBinop_nodiv hop _ _ =>
                    rcases hop with r | r | r <;> simp at r
      | mod =>
          cases e₂ with
          | lit n =>
              simp only [totalExprB, Bool.and_eq_true, ih₁,
                decide_eq_true_eq]
              constructor
              · intro h
                exact TotalExpr.intBinop_mod h.1 h.2
              · intro h
                cases h with
                | intBinop_mod hT hn => exact ⟨hT, hn⟩
                | intBinop_nodiv hop _ _ =>
                    rcases hop with r | r | r <;> simp at r
          | _ =>
              simp only [totalExprB]
              constructor
              · intro h
                simp at h
              · intro h
                cases h with
                | intBinop_nodiv hop _ _ =>
                    rcases hop with r | r | r <;> simp at r
  | intUnop op e ih =>
      simp only [totalExprB, ih]
      constructor
      · intro h
        exact TotalExpr.intUnop h
      · intro h
        cases h with
        | intUnop hw => exact hw
  | bvLit w n =>
      simp only [totalExprB]
      constructor
      · intro _
        exact TotalExpr.bvLit w n
      · intro _
        trivial
  | bvCast w e ih =>
      simp only [totalExprB, ih]
      constructor
      · intro h
        exact TotalExpr.bvCast h
      · intro h
        cases h with
        | bvCast hw => exact hw
  | bvSCast w e ih =>
      simp only [totalExprB, ih]
      constructor
      · intro h
        exact TotalExpr.bvSCast h
      · intro h
        cases h with
        | bvSCast hw => exact hw
  | bvUnop w op e ih =>
      simp only [totalExprB, ih]
      constructor
      · intro h
        exact TotalExpr.bvUnop h
      · intro h
        cases h with
        | bvUnop hw => exact hw
  | bvBinop w op e₁ e₂ ih₁ ih₂ =>
      simp only [totalExprB, Bool.and_eq_true, ih₁, ih₂]
      constructor
      · intro h
        exact TotalExpr.bvBinop h.1.1 h.1.2 h.2
      · intro h
        cases h with
        | bvBinop hop h₁ h₂ => exact ⟨⟨hop, h₁⟩, h₂⟩

theorem wfCmdB_correct (prog : Program) (LV : List Var) :
    ∀ c, wfCmdB (gvarSet prog.ints) (gavarSet (arrNames prog))
        (procMap prog.procs) (varSet LV) c = true ↔
      WfCmd prog LV c := by
  intro c
  induction c with
  | skip =>
      simp only [wfCmdB]
      constructor
      · intro _
        exact WfCmd.skip
      · intro _
        trivial
  | lassign x e =>
      simp only [wfCmdB, Bool.and_eq_true, mem_varSet, wfExprB_correct]
      constructor
      · intro h
        exact WfCmd.lassign h.1 h.2
      · intro h
        cases h with
        | lassign hx he => exact ⟨hx, he⟩
  | gassign gx e =>
      simp only [wfCmdB, Bool.and_eq_true, mem_gvarSet, wfExprB_correct]
      constructor
      · intro h
        exact WfCmd.gassign h.1 h.2
      · intro h
        cases h with
        | gassign hx he => exact ⟨hx, he⟩
  | store ga idx val =>
      simp only [wfCmdB, Bool.and_eq_true, mem_gavarSet,
        wfExprB_correct]
      constructor
      · intro h
        exact WfCmd.store h.1.1 h.1.2 h.2
      · intro h
        cases h with
        | store hm hi hv => exact ⟨⟨hm, hi⟩, hv⟩
  | havocL x =>
      simp only [wfCmdB, mem_varSet]
      constructor
      · intro h
        exact WfCmd.havocL h
      · intro h
        cases h with
        | havocL hm => exact hm
  | havocG gx =>
      simp only [wfCmdB, mem_gvarSet]
      constructor
      · intro h
        exact WfCmd.havocG h
      · intro h
        cases h with
        | havocG hm => exact hm
  | assert b =>
      simp only [wfCmdB, wfBExprB_correct]
      constructor
      · intro h
        exact WfCmd.assert h
      · intro h
        cases h with
        | assert hw => exact hw
  | assume b =>
      simp only [wfCmdB, wfBExprB_correct]
      constructor
      · intro h
        exact WfCmd.assume h
      · intro h
        cases h with
        | assume hw => exact hw
  | ret =>
      simp only [wfCmdB]
      constructor
      · intro _
        exact WfCmd.ret
      · intro _
        trivial
  | retv e =>
      simp only [wfCmdB, wfExprB_correct]
      constructor
      · intro h
        exact WfCmd.retv h
      · intro h
        cases h with
        | retv hw => exact hw
  | call p args =>
      cases hf : (procMap prog.procs)[p.name]? with
      | none =>
          simp only [wfCmdB, hf]
          constructor
          · intro h
            simp at h
          · intro h
            cases h with
            | call hf' _ _ =>
                have hb := procMap_lookup prog.procs p
                rw [hf] at hb
                rw [← hb] at hf'
                simp at hf'
      | some proc =>
          have key : (args.all
              (wfExprB (varSet LV) (gvarSet prog.ints)
                (gavarSet (arrNames prog))) = true) ↔
              ∀ e ∈ args, WfExpr LV prog.ints (arrNames prog) e := by
            rw [List.all_eq_true]
            constructor
            · intro h e he
              exact (wfExprB_correct _ _ _ e).mp (h e he)
            · intro h e he
              exact (wfExprB_correct _ _ _ e).mpr (h e he)
          simp only [wfCmdB, hf, Bool.and_eq_true, decide_eq_true_eq, key]
          constructor
          · intro h
            exact WfCmd.call
              ((procMap_lookup prog.procs p).symm.trans hf) h.1 h.2
          · intro h
            cases h with
            | call hf' hlen hall =>
                have hb := procMap_lookup prog.procs p
                rw [hf, hf'] at hb
                simp only [Option.some.injEq] at hb
                subst hb
                exact ⟨hlen, hall⟩
  | lcall x p args =>
      cases hf : (procMap prog.procs)[p.name]? with
      | none =>
          simp only [wfCmdB, hf]
          constructor
          · intro h
            simp at h
          · intro h
            cases h with
            | lcall _ hf' _ _ =>
                have hb := procMap_lookup prog.procs p
                rw [hf] at hb
                rw [← hb] at hf'
                simp at hf'
      | some proc =>
          have key : (args.all
              (wfExprB (varSet LV) (gvarSet prog.ints)
                (gavarSet (arrNames prog))) = true) ↔
              ∀ e ∈ args, WfExpr LV prog.ints (arrNames prog) e := by
            rw [List.all_eq_true]
            constructor
            · intro h e he
              exact (wfExprB_correct _ _ _ e).mp (h e he)
            · intro h e he
              exact (wfExprB_correct _ _ _ e).mpr (h e he)
          simp only [wfCmdB, hf, Bool.and_eq_true, decide_eq_true_eq,
            mem_varSet, key]
          constructor
          · intro h
            exact WfCmd.lcall h.1
              ((procMap_lookup prog.procs p).symm.trans hf) h.2.1 h.2.2
          · intro h
            cases h with
            | lcall hx hf' hlen hall =>
                have hb := procMap_lookup prog.procs p
                rw [hf, hf'] at hb
                simp only [Option.some.injEq] at hb
                subst hb
                exact ⟨hx, hlen, hall⟩
  | seq c₁ c₂ ih₁ ih₂ =>
      simp only [wfCmdB, Bool.and_eq_true, ih₁, ih₂]
      constructor
      · intro h
        exact WfCmd.seq h.1 h.2
      · intro h
        cases h with
        | seq h₁ h₂ => exact ⟨h₁, h₂⟩
  | ite b c₁ c₂ ih₁ ih₂ =>
      simp only [wfCmdB, Bool.and_eq_true, wfBExprB_correct, ih₁, ih₂]
      constructor
      · intro h
        exact WfCmd.ite h.1.1 h.1.2 h.2
      · intro h
        cases h with
        | ite hb h₁ h₂ => exact ⟨⟨hb, h₁⟩, h₂⟩
  | whileDo b c ih =>
      simp only [wfCmdB, Bool.and_eq_true, wfBExprB_correct, ih]
      constructor
      · intro h
        exact WfCmd.whileDo h.1 h.2
      · intro h
        cases h with
        | whileDo hb hw => exact ⟨hb, hw⟩

theorem checkProgram_correct (prog : Program) :
    checkProgram prog = true ↔ WfProgram prog := by
  have hSizes :
      (prog.arrays.all
        (fun p => wfExprB (varSet []) (gvarSet prog.ints)
          (gavarSet []) p.2 && totalExprB p.2) = true) ↔
        ∀ ga e, (ga, e) ∈ prog.arrays →
          WfExpr [] prog.ints [] e ∧ TotalExpr e := by
    rw [List.all_eq_true]
    constructor
    · intro h ga e hmem
      have hp := h (ga, e) hmem
      simp only [Bool.and_eq_true] at hp
      exact ⟨(wfExprB_correct _ _ _ e).mp hp.1,
        (totalExprB_correct e).mp hp.2⟩
    · intro h x hx
      cases x with
      | mk ga e =>
          simp only [Bool.and_eq_true]
          obtain ⟨hw, ht⟩ := h ga e hx
          exact ⟨(wfExprB_correct _ _ _ e).mpr hw,
            (totalExprB_correct e).mpr ht⟩
  have hProcs :
      (prog.procs.all
        (fun p => wfProcB (gvarSet prog.ints)
          (gavarSet (arrNames prog)) (procMap prog.procs) p.2) =
        true) ↔
        ∀ p proc, (p, proc) ∈ prog.procs → WfProc prog proc := by
    rw [List.all_eq_true]
    constructor
    · intro h p proc hmem
      have hp := h (p, proc) hmem
      simp only [wfProcB, Bool.and_eq_true] at hp
      exact ⟨(nodup_names Var.name_injective _).mp hp.1,
        (wfCmdB_correct prog _ _).mp hp.2⟩
    · intro h x hx
      cases x with
      | mk p proc =>
          have hw := h p proc hx
          simp only [wfProcB, Bool.and_eq_true]
          exact ⟨(nodup_names Var.name_injective _).mpr hw.1,
            (wfCmdB_correct prog _ _).mpr hw.2⟩
  have hMain :
      (match (procMap prog.procs)[prog.main.name]? with
       | some proc => decide (proc.params = [])
       | none => false) = true ↔
        ∃ proc, findProc prog.procs prog.main = some proc ∧
          proc.params = [] := by
    cases hf : (procMap prog.procs)[prog.main.name]? with
    | none =>
        constructor
        · intro h
          simp at h
        · intro h
          obtain ⟨proc, hf', -⟩ := h
          have hb := procMap_lookup prog.procs prog.main
          rw [hf] at hb
          rw [← hb] at hf'
          simp at hf'
    | some proc =>
        simp only [decide_eq_true_eq]
        constructor
        · intro h
          exact ⟨proc,
            (procMap_lookup prog.procs prog.main).symm.trans hf, h⟩
        · intro h
          obtain ⟨proc', hf', hpar⟩ := h
          have hb := procMap_lookup prog.procs prog.main
          rw [hf, hf'] at hb
          simp only [Option.some.injEq] at hb
          subst hb
          exact hpar
  have hProcsNodup :
      (nodupB ((prog.procs.map Prod.fst).map PName.name) ∅ = true) ↔
        (prog.procs.map Prod.fst).Nodup :=
    nodup_names PName.name_injective (prog.procs.map Prod.fst)
  show checkWith (gvarSet prog.ints) (gavarSet (arrNames prog))
    (procMap prog.procs) prog = true ↔ WfProgram prog
  simp only [checkWith, Bool.and_eq_true, hSizes, hProcs, hMain,
    nodup_names GVar.name_injective prog.ints,
    nodup_names GAVar.name_injective (arrNames prog), hProcsNodup]
  constructor
  · intro h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨⟨⟨⟨h.ints_nodup, h.arrays_nodup⟩, h.procs_nodup⟩,
      h.sizes⟩, h.procs⟩, h.main⟩

/-- Discharge well-formedness from a Boolean checker result, e.g.
    `wf_of_check (by decide)`. -/
theorem wf_of_check {prog : Program} (h : checkProgram prog = true) :
    WfProgram prog :=
  (checkProgram_correct prog).mp h

/-- Well-formedness is decidable, through the verified checker:
    `WfProgram prog` for a concrete `prog` is proved by `decide`. -/
instance (prog : Program) : Decidable (WfProgram prog) :=
  decidable_of_decidable_of_iff (checkProgram_correct prog)

/-! ## Total expressions really are total -/

/-- A total expression evaluates without fault, in any state.  This
    justifies reading `TotalExpr` as totality for array sizes. -/
theorem TotalExpr.eval_ok {e : Expr} (hT : TotalExpr e) (σ : State) :
    ∃ v, evalExpr e σ = .ok v := by
  induction hT with
  | lit n => exact ⟨n, rfl⟩
  | gvar gx => exact ⟨σ.glob.vars gx, rfl⟩
  | intBinop_nodiv hop _ _ ih₁ ih₂ =>
      obtain ⟨v₁, hv₁⟩ := ih₁
      obtain ⟨v₂, hv₂⟩ := ih₂
      rcases hop with h | h | h <;> subst h
      · exact ⟨v₁ + v₂, by simp [evalExpr, hv₁, hv₂, IntBinOp.apply]⟩
      · exact ⟨v₁ - v₂, by simp [evalExpr, hv₁, hv₂, IntBinOp.apply]⟩
      · exact ⟨v₁ * v₂, by simp [evalExpr, hv₁, hv₂, IntBinOp.apply]⟩
  | @intBinop_div _ n _ hn ih =>
      obtain ⟨v₁, hv₁⟩ := ih
      exact ⟨v₁ / n, by simp [evalExpr, hv₁, IntBinOp.apply, hn]⟩
  | @intBinop_mod _ n _ hn ih =>
      obtain ⟨v₁, hv₁⟩ := ih
      exact ⟨v₁ % n, by simp [evalExpr, hv₁, IntBinOp.apply, hn]⟩
  | @intUnop op _ _ ih =>
      obtain ⟨v, hv⟩ := ih
      exact ⟨op.apply v, by simp [evalExpr, hv]⟩
  | bvLit w n => exact ⟨_, rfl⟩
  | @bvCast w _ _ ih =>
      obtain ⟨v, hv⟩ := ih
      simp only [evalExpr, hv]
      exact ⟨_, rfl⟩
  | @bvSCast w _ _ ih =>
      obtain ⟨v, hv⟩ := ih
      simp only [evalExpr, hv]
      exact ⟨_, rfl⟩
  | @bvUnop w op _ _ ih =>
      obtain ⟨v, hv⟩ := ih
      simp only [evalExpr, hv]
      exact ⟨_, rfl⟩
  | @bvBinop w op _ _ hop _ _ ih₁ ih₂ =>
      obtain ⟨v₁, hv₁⟩ := ih₁
      obtain ⟨v₂, hv₂⟩ := ih₂
      simp only [evalExpr, hv₁, hv₂]
      cases op <;> simp [BvBinOp.total] at hop <;> exact ⟨_, rfl⟩

end LHL
