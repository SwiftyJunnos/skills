/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.LocalStore.Step
import CompCert.Common.GlobalenvsProof
import CompCert.Cfrontend.MemorySemanticsWf

/-!
# Local store: the initial state

* `genvOk_of_check`: if `checkProgram p` holds, every function of the global environment of
  `p` passes the check (`GenvOk`);
* `initMem_facts`: the initial memory holds no pointer beyond its `nextblock` (the pointers of
  the initializers are symbol addresses), and its `nextblock` is the `genvNext` of the global
  environment, above every symbol;
* `inv_initial`: the invariant holds at the initial state of an accepted program (no frame:
  nothing is protected yet), hence, by `star_inv`, at every **Cstrategy**-reachable state
  (`inv_reachable`).

Scope (M4/M5 boundary): the trusted statements quantify over **Csem**-reachable states and
per-call judgements start at arbitrary `Callstate fd args Kstop m`.  `Inv` is not preserved by
Csem steps (a Csem `lred` turns `Evar x` of a promoted `x` into `Eloc b_x`, which violates
`ExprOk`), so the flat entry facts of `Call.inv_callstate_kstop_iff` must be proved at
Csem-reachable call states by a separate Csem invariant with nothing protected (journal,
"M4/M5 boundary"); this module does not provide it.
-/

namespace SafeCompCert
namespace CsemDirect
namespace LocalStore

open CompCert

/-! ## The functions of the global environment -/

theorem addGlobals_defs {F V : Type} :
    ∀ (gl : List (Ident × Globdef F V)) (ge : Genv F V) (b : Block) (d : Globdef F V),
      (Genv.addGlobals ge gl).genvDefs.get b = some d →
        ge.genvDefs.get b = some d ∨ ∃ id, (id, d) ∈ gl
  | [], ge, b, d, h => .inl h
  | (id, g) :: gl, ge, b, d, h => by
      rcases addGlobals_defs gl (Genv.addGlobal ge (id, g)) b d h with h' | ⟨id', hm⟩
      · simp only [Genv.addGlobal] at h'
        by_cases hb : b = ge.genvNext
        · subst hb
          by_cases h1 : 1 ≤ ge.genvNext
          · rw [PTree.get_set_same h1] at h'; cases h'
            exact .inr ⟨id, List.mem_cons_self⟩
          · have h0 : ge.genvNext = 0 := Nat.le_zero.mp (Nat.not_lt.mp h1)
            rw [h0, PTree.get_zero] at h'; cases h'
        · rw [PTree.get_set_ne hb] at h'; exact .inl h'
      · exact .inr ⟨id', List.mem_cons_of_mem _ hm⟩

theorem genvOk_of_check {p : CsyntaxProgram} (h : checkProgram p = true) :
    GenvOk (globalenvC p) := by
  intro vf fd hf
  cases vf <;> simp only [Genv.findFunct] at hf <;> try cases hf
  rename_i b ofs
  split at hf
  · simp only [Genv.findFunctPtr, Genv.findDef] at hf
    split at hf
    · rename_i fd' hd
      cases hf
      rcases addGlobals_defs p.progDefs _ b _ hd with h' | ⟨id, hm⟩
      · simp [Genv.emptyGenv, PTree.empty, PTree.get] at h'
      · simp only [checkProgram, List.all_eq_true] at h
        have := h _ hm
        cases fd with
        | Internal f => exact this
        | External => trivial
    · cases hf
  · cases hf

/-! ## The initial memory -/

/-- Every cell of `m` is clean with respect to the bound `n` (nothing protected). -/
def CellsBelow (n : Block) (m : Mem) : Prop := ∀ b ofs, MvOk (fun _ => False) n (cell m b ofs)

theorem cellsBelow_store {n : Block} {m m' : Mem} {chunk : MemoryChunk} {b : Block} {ofs : Int}
    {v : Val} (hs : Mem.store chunk m b ofs v = some m') (hc : CellsBelow n m)
    (hv : ValOk (fun _ => False) n v) : CellsBelow n m' := by
  unfold Mem.store at hs
  split at hs
  · cases hs
    intro b' q
    show MvOk _ n (ZMap.get q (PMap.get b' (PMap.set b _ m.memContents)))
    rcases pmap_get_set_cases b' b
        (Mem.setN (encodeVal chunk v) ofs (PMap.get b m.memContents)) m.memContents with h | h
    · rw [h]
      exact setN_ok (mvOk_of_injectList_self (Memval.encodeVal_inject chunk hv)) (hc b) q
    · rw [h]; exact hc b' q
  · cases hs

theorem cellsBelow_alloc {n : Block} {m : Mem} (lo hi : Int) (hc : CellsBelow n m) :
    CellsBelow n (Mem.alloc m lo hi).1 := by
  intro b q
  show MvOk _ n (ZMap.get q (PMap.get b (PMap.set m.nextblock _ m.memContents)))
  rcases pmap_get_set_cases b m.nextblock (ZMap.init Memval.Undef) m.memContents with h | h
  · rw [h, zmap_get_init]; exact .undef _
  · rw [h]; exact hc b q

theorem cellsBelow_dropPerm {n : Block} {m m' : Mem} {b : Block} {lo hi : Int} {p : Permission}
    (hd : Mem.dropPerm m b lo hi p = some m') (hc : CellsBelow n m) : CellsBelow n m' := by
  unfold Mem.dropPerm at hd
  split at hd
  · cases hd; exact hc
  · cases hd

theorem storeZeros_facts {n : Block} :
    ∀ (k : Nat) {m m' : Mem} {b : Block} {p z : Int}, z.toNat = k →
      Genv.storeZeros m b p z = some m' →
      m'.nextblock = m.nextblock ∧ (CellsBelow n m → CellsBelow n m')
  | k, m, m', b, p, z, hk, h => by
      unfold Genv.storeZeros at h
      split at h
      · cases h; exact ⟨rfl, id⟩
      · rename_i hz
        split at h
        · rename_i m₁ hs
          have := storeZeros_facts (n := n) (z - 1).toNat rfl h
          refine ⟨this.1.trans (Mem.nextblock_store hs), fun hc => this.2 ?_⟩
          exact cellsBelow_store hs hc (by simp)
        · cases h
termination_by k => k
decreasing_by omega

theorem storeInitDataList_facts {F V : Type} {ge : Genv F V} {n : Block}
    (hsym : ∀ id b, Genv.findSymbol ge id = some b → b < n) :
    ∀ (l : List InitData) {m m' : Mem} {b : Block} {p : Int},
      Genv.storeInitDataList ge m b p l = some m' →
      m'.nextblock = m.nextblock ∧ (CellsBelow n m → CellsBelow n m')
  | [], m, m', b, p, h => by simp only [Genv.storeInitDataList] at h; cases h; exact ⟨rfl, id⟩
  | d :: l, m, m', b, p, h => by
      simp only [Genv.storeInitDataList] at h
      split at h
      · cases h
      · rename_i m₁ hd
        have ih := storeInitDataList_facts hsym l h
        have hd' : m₁.nextblock = m.nextblock ∧ (CellsBelow n m → CellsBelow n m₁) := by
          cases d with
          | Init_space => simp only [Genv.storeInitData] at hd; cases hd; exact ⟨rfl, id⟩
          | Init_addrof symb ofs =>
              simp only [Genv.storeInitData] at hd
              split at hd
              · cases hd
              · rename_i b' hb'
                exact ⟨Mem.nextblock_store hd, fun hc => cellsBelow_store hd hc
                  (valOk_ptr.2 ⟨hsym _ _ hb', id⟩)⟩
          | _ =>
              simp only [Genv.storeInitData] at hd
              exact ⟨Mem.nextblock_store hd, fun hc => cellsBelow_store hd hc (by simp)⟩
        exact ⟨ih.1.trans hd'.1, fun hc => ih.2 (hd'.2 hc)⟩

theorem allocGlobals_facts {F V : Type} {ge : Genv F V} {n : Block}
    (hsym : ∀ id b, Genv.findSymbol ge id = some b → b < n) :
    ∀ (gl : List (Ident × Globdef F V)) {m m' : Mem}, Genv.allocGlobals ge m gl = some m' →
      m'.nextblock = m.nextblock + gl.length ∧ (CellsBelow n m → CellsBelow n m')
  | [], m, m', h => by simp only [Genv.allocGlobals] at h; cases h; exact ⟨rfl, id⟩
  | g :: gl, m, m', h => by
      simp only [Genv.allocGlobals] at h
      split at h
      · cases h
      · rename_i m₁ hg
        have ih := allocGlobals_facts hsym gl h
        have hg' : m₁.nextblock = m.nextblock + 1 ∧ (CellsBelow n m → CellsBelow n m₁) := by
          rcases g with ⟨id, gd⟩
          cases gd with
          | Gfun fn =>
              simp only [Genv.allocGlobal] at hg
              exact ⟨(Mem.nextblock_dropPerm hg).trans rfl,
                fun hc => cellsBelow_dropPerm hg (cellsBelow_alloc 0 1 hc)⟩
          | Gvar gv =>
              simp only [Genv.allocGlobal] at hg
              split at hg
              · cases hg
              · rename_i m₂ hz
                split at hg
                · cases hg
                · rename_i m₃ hi
                  have h2 := storeZeros_facts (n := n) _ rfl hz
                  have h3 := storeInitDataList_facts hsym _ hi
                  refine ⟨(Mem.nextblock_dropPerm hg).trans (h3.1.trans (h2.1.trans rfl)),
                    fun hc => cellsBelow_dropPerm hg (h3.2 (h2.2 (cellsBelow_alloc _ _ hc)))⟩
        refine ⟨ih.1.trans ?_, fun hc => ih.2 (hg'.2 hc)⟩
        rw [hg'.1]; simp only [List.length_cons]; bomega

theorem addGlobals_next {F V : Type} :
    ∀ (gl : List (Ident × Globdef F V)) (ge : Genv F V),
      (Genv.addGlobals ge gl).genvNext = ge.genvNext + gl.length
  | [], ge => rfl
  | g :: gl, ge => by
      have := addGlobals_next gl (Genv.addGlobal ge g)
      simp only [Genv.addGlobals, List.foldl] at this ⊢
      rw [this]; simp only [Genv.addGlobal, List.length_cons]; bomega

theorem initMem_facts {p : CsyntaxProgram} {m₀ : Mem} (h : Genv.initMem p.toProgram = some m₀) :
    m₀.nextblock = (globalenvC p).genvGenv.genvNext ∧ MemOk (fun _ => False) m₀ ∧
      (∀ id b, Genv.findSymbol (globalenvC p).genvGenv id = some b → b < m₀.nextblock) := by
  have hsym := Genv.globalenv_symb_range p.toProgram
  obtain ⟨h1, h2⟩ := allocGlobals_facts (n := (globalenvC p).genvGenv.genvNext) hsym _ h
  have hn : m₀.nextblock = (globalenvC p).genvGenv.genvNext := by
    rw [h1]
    show Mem.empty.nextblock + _ = (Genv.addGlobals _ _).genvNext
    rw [addGlobals_next]; rfl
  refine ⟨hn, ?_, fun id b hb => hn ▸ hsym id b hb⟩
  have hc := h2 (fun b ofs => by
    simp only [cell, Mem.empty, PMap.get, PMap.init, PTree.empty, PTree.get, Option.getD]
    exact .undef _)
  intro b ofs; rw [hn]; exact hc b ofs

/-- **Initial state**: the invariant holds at the initial state of an accepted program. -/
theorem inv_initial {p : CsyntaxProgram} (hp : checkProgram p = true) {s : CState}
    (hs : InitialState p s) : Inv (globalenvC p) s := by
  cases hs with
  | initial_state_intro b fd m₀ hm hb hf _ =>
      obtain ⟨hn, hok, hsym⟩ := initMem_facts hm
      refine ⟨Mem.wf_initMem _ hm, hok, ?_, ?_, rfl, m₀.nextblock, Nat.le_refl _, hsym⟩
      · intro v hv; cases hv
      have := genvOk_of_check hp (.Vptr b Ptrofs.zero) fd (by
        simp only [Genv.findFunct]; simpa using hf)
      exact this

/-- **Every Cstrategy-reachable state** of an accepted program satisfies the invariant. -/
theorem inv_reachable {S : ExtSpec} (hS : ExtHides S) {p : CsyntaxProgram}
    (hp : checkProgram p = true) {s₀ s : CState} {t : Trace} (h₀ : InitialState p s₀)
    (hst : Smallstep.Star (Cstrategy.Step S (globalenvC p)) s₀ t s) : Inv (globalenvC p) s :=
  star_inv hS (genvOk_of_check hp) hst (inv_initial hp h₀)

end LocalStore
end CsemDirect
end SafeCompCert
