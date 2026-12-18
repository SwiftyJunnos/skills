/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.UnorderedR2
import CompCert.Lib.MapsProof

/-!
# R2 environment bridge (U2): static binding ⇒ runtime binding

`UnorderedR2.BoundS p f` is the static binding predicate checked on source
programs; `UnorderedR2.BoundE ge e` is its runtime counterpart (exactly the
premises of the two Csem `Evar` rules).  This file relates them:

* `findSymbol_of_mem_progDefs`: every (non-zero) name defined by the program
  has a symbol in `globalenvC p`;
* `envMatches_of_alloc`: the environment built by `step_internal_function`
  (`AllocVariables` from `emptyEnv`, with pairwise distinct local names)
  matches the declared locals of the function;
* `boundS_boundE`: under `EnvMatches f e`, a statically bound (non-zero) name
  is bound at runtime.

## Identifier `0`

`Ident` is `Nat` in the port, and `PTree` treats the key `0` as absent
(`PTree.get_zero`): `Genv.addGlobal` and `PTree.set` are no-ops on it.  Hence a
local or global named `0` is *never* bound at runtime (`Evar 0 ty` is stuck in
Csem), whereas `BoundS` accepts it.  The bridge lemmas therefore carry an
explicit `x ≠ 0` side condition; without it they are false.
-/

namespace SafeCompCert
namespace EnvBindingR2

open CompCert
open UnorderedR2

/-! ## Global symbols -/

private theorem findSymbol_addGlobals {F V : Type} :
    ∀ (gl : List (Ident × Globdef F V)) (ge : Genv F V) (x : Ident),
      x ≠ 0 → (x ∈ gl.map Prod.fst ∨ ∃ b, Genv.findSymbol ge x = some b) →
      ∃ b, Genv.findSymbol (Genv.addGlobals ge gl) x = some b
  | [], ge, x, _, h => by
      rcases h with h | h
      · simp at h
      · exact h
  | idg :: gl, ge, x, hx, h => by
      change ∃ b, Genv.findSymbol (Genv.addGlobals (Genv.addGlobal ge idg) gl) x = some b
      apply findSymbol_addGlobals gl (Genv.addGlobal ge idg) x hx
      by_cases hin : x ∈ gl.map Prod.fst
      · exact .inl hin
      · refine .inr ?_
        simp only [Genv.findSymbol, Genv.addGlobal]
        by_cases hid : x = idg.1
        · subst hid
          exact ⟨ge.genvNext, PTree.get_set_same (Nat.pos_of_ne_zero hx) _ _⟩
        · rw [PTree.get_set_ne hid]
          rcases h with h | h
          · simp only [List.map_cons, List.mem_cons] at h
            rcases h with h | h
            · exact absurd h hid
            · exact absurd h hin
          · exact h

/-- Every non-zero name defined by the program has a symbol in its global
environment.  (`x ≠ 0` is necessary: `0` is never a `PTree` key.) -/
theorem findSymbol_of_mem_progDefs {p : CsyntaxProgram} {x : Ident} (hx : x ≠ 0)
    (hmem : x ∈ p.progDefs.map Prod.fst) :
    ∃ b, Genv.findSymbol (globalenvC p).genvGenv x = some b :=
  findSymbol_addGlobals p.progDefs (Genv.emptyGenv p.progPublic) x hx (.inl hmem)

/-! ## Local environments built by `AllocVariables` -/

/-- Allocation leaves the bindings of names it does not allocate untouched. -/
theorem allocVariables_get_notin {ge : CGenv} {e₀ : CEnv} {m : Mem}
    {vars : List (Ident × CType)} {e : CEnv} {m' : Mem}
    (ha : AllocVariables ge e₀ m vars e m') {x : Ident}
    (hx : x ∉ vars.map Prod.fst) : e.get x = e₀.get x := by
  induction ha with
  | alloc_variables_nil => rfl
  | alloc_variables_cons e m id ty vars m1 b1 m2 e2 _ _ ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [ih hx.2, PTree.get_set_ne hx.1]

/-- Every binding produced by allocation is either inherited or allocated with
its declared type. -/
theorem allocVariables_get_some {ge : CGenv} {e₀ : CEnv} {m : Mem}
    {vars : List (Ident × CType)} {e : CEnv} {m' : Mem}
    (ha : AllocVariables ge e₀ m vars e m') {x : Ident} {b : Block} {ty : CType}
    (hget : e.get x = some (b, ty)) : e₀.get x = some (b, ty) ∨ (x, ty) ∈ vars := by
  induction ha with
  | alloc_variables_nil => exact .inl hget
  | alloc_variables_cons e m id ty' vars m1 b1 m2 e2 _ _ ih =>
      rcases ih hget with h | h
      · by_cases hid : x = id
        · subst hid
          rw [PTree.get_set_same (PTree.get_pos h)] at h
          cases h
          exact .inr (List.mem_cons_self ..)
        · rw [PTree.get_set_ne hid] at h
          exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)

/-- With pairwise distinct non-zero names, every allocated variable is bound
with its declared type. -/
theorem allocVariables_get_mem {ge : CGenv} {e₀ : CEnv} {m : Mem}
    {vars : List (Ident × CType)} {e : CEnv} {m' : Mem}
    (ha : AllocVariables ge e₀ m vars e m')
    (hnr : ListNorepet (vars.map Prod.fst))
    (hpos : ∀ x ∈ vars.map Prod.fst, x ≠ 0)
    {x : Ident} {ty : CType} (hmem : (x, ty) ∈ vars) : ∃ b, e.get x = some (b, ty) := by
  induction ha with
  | alloc_variables_nil => simp at hmem
  | alloc_variables_cons e m id ty' vars m1 b1 m2 e2 _ hrest ih =>
      cases hnr with
      | list_norepet_cons _ _ hnotin hnr' =>
          rcases List.mem_cons.mp hmem with h | h
          · cases h
            refine ⟨b1, ?_⟩
            rw [allocVariables_get_notin hrest hnotin,
              PTree.get_set_same (Nat.pos_of_ne_zero (hpos x (by simp)))]
          · exact ih hnr' (fun y hy => hpos y (by simp [hy])) h

/-- The local environment built at function entry matches the declared locals
of the function.  `hpos` excludes the identifier `0`, which `PTree` cannot
bind; `hnr` is exactly the `ListNorepet` premise of
`Sstep.step_internal_function`. -/
theorem envMatches_of_alloc {ge : CGenv} {f : Function} {m : Mem} {e : CEnv} {m' : Mem}
    (hpos : ∀ x ∈ (localVars f).map Prod.fst, x ≠ 0)
    (hnr : ListNorepet (varNames f.fnParams ++ varNames f.fnVars))
    (ha : AllocVariables ge emptyEnv m (f.fnParams ++ f.fnVars) e m') :
    EnvMatches f e := by
  have hnr' : ListNorepet ((localVars f).map Prod.fst) := by
    simpa [localVars, varNames, List.map_append] using hnr
  refine ⟨fun x ty hmem => allocVariables_get_mem ha hnr' hpos hmem,
    fun x b ty hget => ?_⟩
  rcases allocVariables_get_some ha hget with h | h
  · simp [emptyEnv, PTree.empty, PTree.get] at h
  · exact h

/-! ## Static binding ⇒ runtime binding -/

/-- A name that is not a declared local is unbound in a matching environment. -/
theorem envMatches_get_none {f : Function} {e : CEnv} (hm : EnvMatches f e)
    {x : Ident} (hx : x ∉ (localVars f).map Prod.fst) : e.get x = none := by
  cases hget : e.get x with
  | none => rfl
  | some bt =>
      obtain ⟨b, ty⟩ := bt
      exact absurd (List.mem_map.mpr ⟨(x, ty), hm.2 x b ty hget, rfl⟩) hx

/-- Under `EnvMatches f e`, a statically bound non-zero name resolves at
runtime: a declared local through the local environment, a non-shadowed
program name through its global symbol. -/
theorem boundS_boundE {p : CsyntaxProgram} {f : Function} {e : CEnv}
    (hm : EnvMatches f e) {x : Ident} {ty : CType} (hx : x ≠ 0)
    (h : BoundS p f x ty) : BoundE (globalenvC p) e x ty := by
  rcases h with h | ⟨hnot, hglob⟩
  · exact .inl (hm.1 x ty h)
  · exact .inr ⟨envMatches_get_none hm hnot, findSymbol_of_mem_progDefs hx hglob⟩

/-- Positivity of statically bound names for a function: the side condition
under which `BoundS p f` is included in every matching runtime binding. -/
def BoundSPos (p : CsyntaxProgram) (f : Function) : Prop :=
  ∀ x ty, BoundS p f x ty → x ≠ 0

/-- Program-level positivity of statically bound names. -/
def ProgramBoundSPos (p : CsyntaxProgram) : Prop :=
  ∀ id f, (id, Globdef.Gfun (CFundef.Internal f)) ∈ p.progDefs → BoundSPos p f

/-- Declared locals are statically bound, hence non-zero under `BoundSPos`. -/
theorem localNames_pos_of_boundSPos {p : CsyntaxProgram} {f : Function}
    (h : BoundSPos p f) : ∀ x ∈ (localVars f).map Prod.fst, x ≠ 0 := by
  intro x hx
  obtain ⟨⟨y, ty⟩, hmem, rfl⟩ := List.mem_map.mp hx
  exact h y ty (.inl hmem)

/-- Inclusion of binding predicates under `BoundSPos`. -/
theorem boundS_boundE_of_pos {p : CsyntaxProgram} {f : Function} {e : CEnv}
    (hpos : BoundSPos p f) (hm : EnvMatches f e) :
    ∀ x ty, BoundS p f x ty → BoundE (globalenvC p) e x ty :=
  fun x ty h => boundS_boundE hm (hpos x ty h) h

/-- The static R2 discipline of a function body transfers to the runtime
binding of any activation whose environment was built by
`step_internal_function`. -/
theorem statementNoUnseqR2_entry {p : CsyntaxProgram} {f : Function}
    {ge : CGenv} {m : Mem} {e : CEnv} {m' : Mem}
    (hpos : BoundSPos p f)
    (hnr : ListNorepet (varNames f.fnParams ++ varNames f.fnVars))
    (ha : AllocVariables ge emptyEnv m (f.fnParams ++ f.fnVars) e m')
    (h : StatementNoUnseqR2 (BoundS p f) f.fnBody) :
    StatementNoUnseqR2 (BoundE (globalenvC p) e) f.fnBody :=
  statementNoUnseqR2_mono
    (boundS_boundE_of_pos hpos
      (envMatches_of_alloc (localNames_pos_of_boundSPos hpos) hnr ha)) h

end EnvBindingR2
end SafeCompCert
