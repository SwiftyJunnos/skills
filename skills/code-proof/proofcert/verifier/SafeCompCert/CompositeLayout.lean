/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.Ctypes
import CompCert.Cfrontend.CtypesProof
import CompCert.Lib.MapsProof

/-!
# Layout well-formedness of a composite environment

Before track port-wf, the port's `CompositeEnv.Wf`
(`CompCert/Cfrontend/CtypesProof.lean`) was not satisfiable: its field
`byCopySizePos` asked `0 < sizeof env ty` for every by-copy type, including
`Tstruct id _` for an absent `id`, whose `sizeof` is `0`.  The fixed port
`Wf` is implied by `LayoutWf` (`LayoutWf.toWf`).

`LayoutWf env` is the satisfiable replacement used by the verifier.  It only
constrains the composites *present* in `env`:

* `blockcopyAlign`: the block-copy alignment `min 8 co_alignof` is `1`, `2`,
  `4` or `8`;
* `blockcopySize`: it divides `co_sizeof`;
* `sizeofNonneg`: `co_sizeof` is nonnegative;
* `zeroSizeAlign`: a composite of size `0` has block-copy alignment `1`.

The first two fields are exactly `SimplLocalsCopy.BlockcopyWf` (milestone c2).
The first three are needed by the Cshmgen translation of a copy assignment into
`EF_memcpy (sizeof ty) (alignofBlockcopy ty)`: the memcpy semantics
(`ExtcallMemcpySem`) requires an alignment in `{1,2,4,8}`, dividing a
*nonnegative* size.  A Clight copy assignment of a composite whose size is
negative still steps (it loads and stores the empty byte list), while the
generated memcpy is stuck, so `sizeofNonneg` cannot be dropped.

`zeroSizeAlign` is needed by the stuck reflection of SafeSimplExpr
(`SafeSimplExprReflect.ByCopyParamsOk`, discharged in
`SafeSimplExprReflectWF`): Clight's block copy checks the alignment of the
addresses only for a positive size, Csem's always.  A by-copy parameter of
type `struct __attribute__((aligned(8))) E {}` (size `0`, alignment `8`)
passed as `*(struct E *)(buf + 1)` makes the Csem function entry stuck while
the SafeClight entry proceeds.

Every composite environment produced by CompCert's composite builder has
power-of-two alignments and sizes rounded up to their alignment, hence
satisfies the first three fields.  It violates `zeroSizeAlign` only for a
composite of size `0` whose alignment exceeds `1`: an empty (or zero-size)
composite with an `aligned(n)` attribute, `n ≥ 2`, or a zero-size composite
whose members have alignment `≥ 2` (e.g. the GNU zero-length array
`struct { long a[0]; }`); such programs are rejected.  The port's `CProgram` does not record that
`progCompEnv` comes from the builder (CompCert's `prog_comp_env_eq` was
dropped), so the property is checked: `layoutOk` is a decision procedure on
the finite `PTree` (`layoutOk_iff`), used by `VerifierWF`.
-/

namespace SafeCompCert
namespace CompositeLayout

open CompCert

/-- Satisfiable layout well-formedness of the composites present in `env`. -/
structure LayoutWf (env : CompositeEnv) : Prop where
  blockcopyAlign : ∀ id co, env.get id = some co →
    min 8 co.coAlignof = 1 ∨ min 8 co.coAlignof = 2 ∨
      min 8 co.coAlignof = 4 ∨ min 8 co.coAlignof = 8
  blockcopySize : ∀ id co, env.get id = some co →
    zdivides (min 8 co.coAlignof) co.coSizeof = true
  sizeofNonneg : ∀ id co, env.get id = some co → 0 ≤ co.coSizeof
  zeroSizeAlign : ∀ id co, env.get id = some co → co.coSizeof = 0 →
    min 8 co.coAlignof = 1

/-- The layout check of one composite. -/
def compositeOk (co : Composite) : Bool :=
  (min 8 co.coAlignof == 1 || min 8 co.coAlignof == 2 ||
    min 8 co.coAlignof == 4 || min 8 co.coAlignof == 8) &&
  zdivides (min 8 co.coAlignof) co.coSizeof &&
  decide (0 ≤ co.coSizeof) &&
  (co.coSizeof != 0 || min 8 co.coAlignof == 1)

theorem compositeOk_iff (co : Composite) :
    compositeOk co = true ↔
      (min 8 co.coAlignof = 1 ∨ min 8 co.coAlignof = 2 ∨
        min 8 co.coAlignof = 4 ∨ min 8 co.coAlignof = 8) ∧
      zdivides (min 8 co.coAlignof) co.coSizeof = true ∧ 0 ≤ co.coSizeof ∧
      (co.coSizeof = 0 → min 8 co.coAlignof = 1) := by
  simp only [compositeOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne, ne_eq, or_assoc, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun h0 => h4.resolve_left (fun h => h h0)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, Classical.or_iff_not_imp_left.2 fun h => h4 (Classical.not_not.1 h)⟩

/-- The executable check: every composite of the finite `PTree` is laid out
    correctly. -/
def layoutOk (env : CompositeEnv) : Bool :=
  (PTree.elements env).all fun entry => compositeOk entry.2

theorem layoutOk_iff (env : CompositeEnv) : layoutOk env = true ↔ LayoutWf env := by
  constructor
  · intro h
    have hco : ∀ id co, env.get id = some co → compositeOk co = true := by
      intro id co hget
      have hmem := PTree.elements_correct env id co hget
      exact (List.all_eq_true.1 h) (id, co) hmem
    exact ⟨fun id co hg => ((compositeOk_iff co).1 (hco id co hg)).1,
      fun id co hg => ((compositeOk_iff co).1 (hco id co hg)).2.1,
      fun id co hg => ((compositeOk_iff co).1 (hco id co hg)).2.2.1,
      fun id co hg => ((compositeOk_iff co).1 (hco id co hg)).2.2.2⟩
  · intro h
    refine List.all_eq_true.2 fun entry hmem => ?_
    have hget := PTree.elements_complete env entry.1 entry.2 hmem
    exact (compositeOk_iff _).2 ⟨h.blockcopyAlign _ _ hget, h.blockcopySize _ _ hget,
      h.sizeofNonneg _ _ hget, h.zeroSizeAlign _ _ hget⟩

instance (env : CompositeEnv) : Decidable (LayoutWf env) :=
  decidable_of_iff _ (layoutOk_iff env)

/-- `LayoutWf` implies the port's (fixed) `CompositeEnv.Wf`. -/
theorem LayoutWf.toWf {env : CompositeEnv} (h : LayoutWf env) : env.Wf :=
  ⟨h.blockcopyAlign, h.blockcopySize, h.sizeofNonneg⟩

/-- `LayoutWf` is satisfiable. -/
theorem LayoutWf.empty : LayoutWf (PTree.empty : CompositeEnv) :=
  ⟨fun _ _ h => by simp [PTree.empty, PTree.get] at h,
   fun _ _ h => by simp [PTree.empty, PTree.get] at h,
   fun _ _ h => by simp [PTree.empty, PTree.get] at h,
   fun _ _ h => by simp [PTree.empty, PTree.get] at h⟩

/-- Under `LayoutWf`, every type has a nonnegative size (absent composites
    have size `0`, arrays clamp their length at `0`). -/
theorem sizeof_nonneg {env : CompositeEnv} (hwf : LayoutWf env) (ty : CType) :
    0 ≤ sizeof env ty := by
  cases ty with
  | Tarray ty n attr =>
      simp only [sizeof]
      exact Int.mul_nonneg (sizeof_nonneg hwf ty) (Int.le_max_left 0 n)
  | Tstruct id attr | Tunion id attr =>
      simp only [sizeof]
      cases h : env.get id with
      | none => decide
      | some co => exact hwf.sizeofNonneg id co h
  | Tpointer ty attr => cases hp : Archi.ptr64 <;> simp only [sizeof, hp] <;> decide
  | Tint sz sg attr => cases sz <;> simp only [sizeof] <;> decide
  | Tfloat sz attr => cases sz <;> simp only [sizeof] <;> decide
  | Tvoid | Tlong | Tfunction => simp only [sizeof] <;> decide
termination_by ty

/-- Under `LayoutWf`, a by-copy type has a positive size or a trivial
    block-copy alignment (absent composites have block-copy alignment `1`). -/
theorem byCopy_sizePos_or_align {env : CompositeEnv} (hwf : LayoutWf env) {ty : CType}
    (hmode : accessMode ty = .By_copy) :
    0 < sizeof env ty ∨ alignofBlockcopy env ty = 1 := by
  have key : ∀ id, 0 < (match env.get id with | some co => co.coSizeof | none => 0) ∨
      (match env.get id with | some co => min 8 co.coAlignof | none => 1) = 1 := by
    intro id
    cases h : env.get id with
    | none => exact .inr rfl
    | some co =>
      by_cases h0 : co.coSizeof = 0
      · exact .inr (hwf.zeroSizeAlign id co h h0)
      · have := hwf.sizeofNonneg id co h; exact .inl (by dsimp only; omega)
  cases ty with
  | Tstruct id attr | Tunion id attr => simp only [sizeof, alignofBlockcopy]; exact key id
  | Tint sz sg attr => cases sz <;> cases sg <;> simp [accessMode] at hmode
  | Tfloat sz attr => cases sz <;> simp [accessMode] at hmode
  | _ => simp [accessMode] at hmode

end CompositeLayout
end SafeCompCert
