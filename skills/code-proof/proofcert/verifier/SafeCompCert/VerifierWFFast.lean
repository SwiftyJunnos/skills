/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.VerifierWF

/-!
# A faster decision of `VerifierWF.Wf` for kernel checks (track compile-perf/pilot)

`decide +kernel` on `VerifierWF.Wf fu p` (or on `VerifierWF.checkProgram fu p = []`, or on
`VerifierWFUnordered.checkUnorderedProgram p = []`) makes the kernel evaluate the checker of record, which
computes lists of diagnostics. Two of its passes dominate that evaluation (measured: `docs/agents/compile-perf/pilot.md`, M4):

* the unordered-operand pass resolves variables with `VerifierWFUnordered.Scope.bound`, which scans the list of
  the locals of the function and then the list of the global names (in `blake2b_compress`, 390 locals, this pass
  is 14 of the 23 s of the check);
* the per-definition pass (`checkGlobdef` through `checkStatement`, `checkExpr`) builds a list of diagnostics,
  with a path, at every node of every body, to find it empty.

This module decides the same propositions pass by pass (`VerifierWF.checkProgram_eq_nil_iff`), with:

* for the unordered pass, the checker of record written over an arbitrary resolution of variables (`infoB`,
  `stmtB`; `infoB_eq`, `stmtB_eq` give back `info`, `checkUnordStmt` for `Scope.bound`), with a resolution that
  puts the locals and the global names once per function into buckets by identifier modulo `1021`, held in a
  binary trie keyed by the bits of the residue (`Trie`, structural update and lookup, cheap in the kernel), and
  answers `Scope.bound` on the two buckets of the variable (`bbound_eq`);
* for the per-definition pass, Boolean checks of the same conditions (`exprTypesOK`, `stmtTypesOK`,
  `globdefOK`; `checkExpr_eq_nil_iff`, `checkStatement_eq_nil_iff`, `globdefOK_iff` with
  `VerifierWF.checkGlobdef_eq_nil_iff`);
* the other passes as they are (`List.isEmpty` of their lists).

Nothing here is trusted: the instances below are proved (`checkProgramFast_iff`, `unordFastOK_iff`) and only
change how the kernel computes the verdict; the checker of record and the definitions of the trusted premise
(`VerifierWF.checkProgram`, `VerifierWF.Wf`) are unchanged. The instances have a high priority, so that the
`decide +kernel` proofs of acceptance (`wf_p` of the programs) use them without a change of their text; they
reach those proofs through `CsemDirect.LocalStore.Call`, which imports this module (a performance-only import).
-/

namespace SafeCompCert
namespace VerifierWFFast

open CompCert VerifierWF VerifierWFUnordered UnorderedR2
open InertDebt (decays)

/-! ## The unordered check over an arbitrary resolution of variables -/

section Generic

variable (bd : Ident → CType → Bool)

/-- `inertLV` with `bd` in place of `Scope.bound`. -/
def inertLVB : Expr → Bool
  | .Evar x ty => bd x ty
  | .Eloc _ _ .Full _ => true
  | _ => false

/-- `inertRV` with `bd` in place of `Scope.bound`. -/
def inertRVB : Expr → Bool
  | .Eval _ _ | .Esizeof _ _ | .Ealignof _ _ => true
  | .Eaddrof l _ => inertLVB bd l
  | .Evalof l ty => inertLVB bd l && decays ty && l.typeof == ty
  | _ => false

/-- `inertK` with `bd` in place of `Scope.bound`. -/
def inertKB : Kind → Expr → Bool
  | .LV, e => inertLVB bd e
  | .RV, e => inertRVB bd e

/-- `unordOK` with `bd` in place of `Scope.bound`. -/
def unordOKB (ops : List (Kind × Expr)) (allEF : Bool) : Bool :=
  allEF || decide ((ops.countP fun o => !inertKB bd o.1 o.2) ≤ 1)

mutual

/-- `info` with `bd` in place of `Scope.bound`. -/
def infoB : Expr → Bool × Bool
  | .Eval _ _ | .Evar _ _ | .Esizeof _ _ | .Ealignof _ _ | .Eloc _ _ _ _ => (true, true)
  | .Efield e _ _ | .Evalof e _ | .Ederef e _ | .Eaddrof e _
  | .Eunop _ e _ | .Ecast e _ | .Eparen e _ _ => infoB e
  | .Ebinop _ a b _ =>
      let ra := infoB a
      let rb := infoB b
      (unordOKB bd [(.RV, a), (.RV, b)] (ra.2 && rb.2) && ra.1 && rb.1, ra.2 && rb.2)
  | .Eseqand a b _ | .Eseqor a b _ | .Ecomma a b _ =>
      let ra := infoB a
      let rb := infoB b
      (ra.1 && rb.1, ra.2 && rb.2)
  | .Econdition a b c _ =>
      let ra := infoB a
      let rb := infoB b
      let rc := infoB c
      (ra.1 && rb.1 && rc.1, ra.2 && rb.2 && rc.2)
  | .Eassign l r _ =>
      let rl := infoB l
      let rr := infoB r
      (unordOKB bd [(.LV, l), (.RV, r)] (rl.2 && rr.2) && rl.1 && rr.1, false)
  | .Eassignop _ l r _ _ =>
      let rl := infoB l
      let rr := infoB r
      (unordOKB bd [(.LV, l), (.RV, r)] (rl.2 && rr.2) && rl.1 && rr.1, false)
  | .Epostincr _ l _ =>
      let rl := infoB l
      (rl.2 && rl.1, false)
  | .Ecall f args _ =>
      let rf := infoB f
      let ra := infoListB args
      (unordOKB bd ((.RV, f) :: rvOperands args) (rf.2 && ra.2) && rf.1 && ra.1, false)
  | .Ebuiltin _ _ args _ =>
      let ra := infoListB args
      (unordOKB bd (rvOperands args) ra.2 && ra.1, false)

/-- `infoList` with `bd` in place of `Scope.bound`. -/
def infoListB : Exprlist → Bool × Bool
  | .Enil => (true, true)
  | .Econs e es =>
      let r := infoB e
      let rs := infoListB es
      (r.1 && rs.1, r.2 && rs.2)

end

mutual

/-- `checkUnordStmt` with `bd` in place of `Scope.bound`. -/
def stmtB : Statement → Bool
  | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => true
  | .Sdo e => (infoB bd e).1
  | .Ssequence s₁ s₂ => stmtB s₁ && stmtB s₂
  | .Sifthenelse c s₁ s₂ => (infoB bd c).1 && stmtB s₁ && stmtB s₂
  | .Swhile c b | .Sdowhile c b => (infoB bd c).1 && stmtB b
  | .Sfor s₁ c s₂ s₃ => stmtB s₁ && (infoB bd c).1 && stmtB s₂ && stmtB s₃
  | .Sreturn none => true
  | .Sreturn (some r) => (infoB bd r).1
  | .Sswitch c ls => (infoB bd c).1 && labeledB ls
  | .Slabel _ b => stmtB b

/-- `checkUnordLabeled` with `bd` in place of `Scope.bound`. -/
def labeledB : LabeledStatements → Bool
  | .LSnil => true
  | .LScons _ b ls => stmtB b && labeledB ls

end

end Generic

section Eq

variable (s : Scope)

theorem inertLVB_eq (e : Expr) : inertLVB s.bound e = inertLV s e := by
  cases e with
  | Eloc _ _ bf _ => cases bf <;> rfl
  | _ => rfl

theorem inertRVB_eq (e : Expr) : inertRVB s.bound e = inertRV s e := by
  cases e <;> simp only [inertRVB, inertRV, inertLVB_eq]

theorem inertKB_eq (k : Kind) (e : Expr) : inertKB s.bound k e = inertK s k e := by
  cases k <;> simp only [inertKB, inertK, inertLVB_eq, inertRVB_eq]

theorem unordOKB_eq (ops : List (Kind × Expr)) (allEF : Bool) :
    unordOKB s.bound ops allEF = unordOK s ops allEF := by
  simp only [unordOKB, unordOK, countNonInert, inertKB_eq] <;> rfl

theorem infoB_eq_aux :
    (∀ e : Expr, infoB s.bound e = info s e) ∧
    (∀ es : Exprlist, infoListB s.bound es = infoList s es) := by
  have hE : ∀ e : Expr, infoB s.bound e = info s e := by
    intro e
    induction e using Expr.rec
      (motive_2 := fun es => infoListB s.bound es = infoList s es) <;>
      simp_all only [infoB, info, infoListB, infoList, unordOKB_eq]
  refine ⟨hE, fun es => ?_⟩
  induction es using Exprlist.rec (motive_1 := fun _ => True) with
  | Enil => rfl
  | Econs a as _ ih => simp only [infoListB, infoList, hE a, ih]
  | _ => trivial

theorem infoB_eq (e : Expr) : infoB s.bound e = info s e := (infoB_eq_aux s).1 e

theorem stmtB_eq (st : Statement) : stmtB s.bound st = checkUnordStmt s st := by
  induction st using Statement.rec
    (motive_2 := fun ls => labeledB s.bound ls = checkUnordLabeled s ls) with
  | Sreturn r => cases r <;> simp only [stmtB, checkUnordStmt, checkUnordExpr, infoB_eq]
  | _ => simp_all only [stmtB, labeledB, checkUnordStmt, checkUnordLabeled, checkUnordExpr, infoB_eq]

end Eq

/-! ## Binary tries keyed by the bits of a natural number -/

/-- The bits of `k`, least significant first, up to the last `1` (`fuel` bounds the recursion; `bits k` uses
`fuel = k`, which suffices). -/
def bitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | fuel + 1, k => if k = 0 then [] else (k % 2 == 1) :: bitsAux fuel (k / 2)

/-- The bits of `k`, least significant first (`[]` for `0`). -/
def bits (k : Nat) : List Bool := bitsAux k k

/-- The number denoted by a list of bits, least significant first. -/
def ofBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBits bs

theorem ofBits_bitsAux : ∀ fuel k, k ≤ fuel → ofBits (bitsAux fuel k) = k
  | 0, k, h => by simp only [bitsAux, ofBits]; omega
  | fuel + 1, k, h => by
      simp only [bitsAux]
      split
      · simp only [ofBits]; omega
      · simp only [ofBits]
        rw [ofBits_bitsAux fuel (k / 2) (by omega)]
        have := Nat.div_add_mod k 2
        have h2 : k % 2 < 2 := Nat.mod_lt _ (by decide)
        split <;> rename_i hb
        · simp only [beq_iff_eq] at hb; omega
        · simp only [beq_iff_eq] at hb; omega

theorem ofBits_bits (k : Nat) : ofBits (bits k) = k := ofBits_bitsAux k k (Nat.le_refl _)

theorem bits_inj {k k' : Nat} (h : bits k = bits k') : k = k' := by
  rw [← ofBits_bits k, ← ofBits_bits k', h]

/-- A binary trie. -/
inductive Trie (α : Type) where
  | leaf
  | node (v : Option α) (l r : Trie α)

namespace Trie

variable {α : Type}

/-- The value at the key `ks` (a path, `true` = right). -/
def look : List Bool → Trie α → Option α
  | _, .leaf => none
  | [], .node v _ _ => v
  | b :: bs, .node _ l r => look bs (if b then r else l)

/-- The trie with the value `f (look ks t)` at `ks`. -/
def upd (f : Option α → α) : List Bool → Trie α → Trie α
  | [], .leaf => .node (some (f none)) .leaf .leaf
  | [], .node v l r => .node (some (f v)) l r
  | b :: bs, .leaf =>
      if b then .node none .leaf (upd f bs .leaf) else .node none (upd f bs .leaf) .leaf
  | b :: bs, .node v l r =>
      if b then .node v l (upd f bs r) else .node v (upd f bs l) r

theorem look_leaf (ks : List Bool) : look ks (leaf : Trie α) = none := by
  cases ks <;> rfl

theorem look_upd_same (f : Option α → α) :
    ∀ (ks : List Bool) (t : Trie α), look ks (upd f ks t) = some (f (look ks t))
  | [], .leaf => rfl
  | [], .node _ _ _ => rfl
  | b :: bs, .leaf => by
      cases b <;> simp only [upd, look, look_upd_same f bs, look_leaf, ↓reduceIte,
        Bool.false_eq_true]
  | b :: bs, .node v l r => by
      cases b <;> simp only [upd, look, look_upd_same f bs, ↓reduceIte, Bool.false_eq_true]

theorem look_upd_ne (f : Option α → α) :
    ∀ (ks ks' : List Bool) (t : Trie α), ks ≠ ks' → look ks' (upd f ks t) = look ks' t
  | [], [], _, h => absurd rfl h
  | [], b :: _, .leaf, _ => by
      cases b <;> simp only [upd, look, look_leaf, ↓reduceIte, Bool.false_eq_true]
  | [], _ :: _, .node _ _ _, _ => rfl
  | _ :: _, [], .leaf, _ => by simp only [upd]; split <;> rfl
  | _ :: _, [], .node _ _ _, _ => by simp only [upd]; split <;> rfl
  | b :: bs, b' :: bs', .leaf, h => by
      by_cases hb : b = b'
      · subst hb
        have hne : bs ≠ bs' := fun e => h (by rw [e])
        cases b <;> simp only [upd, look, look_upd_ne f bs bs' _ hne, look_leaf, ↓reduceIte,
          Bool.false_eq_true]
      · cases b <;> cases b' <;> simp_all [upd, look, look_leaf]
  | b :: bs, b' :: bs', .node v l r, h => by
      by_cases hb : b = b'
      · subst hb
        have hne : bs ≠ bs' := fun e => h (by rw [e])
        cases b <;> simp only [upd, look, look_upd_ne f bs bs' _ hne, ↓reduceIte,
          Bool.false_eq_true]
      · cases b <;> cases b' <;> simp_all [upd, look]

end Trie

/-! ## Resolution of variables through tries of buckets

The locals (and the global names) are grouped in buckets by their identifier modulo `1021`, and the buckets
are put into a trie keyed by the bits of that residue (depth at most 10): `bbound` is `Scope.bound` on the two
buckets of the identifier, which hold every entry with that identifier (`bucketTrie_look`,
`gbucketTrie_look`), hence the same answer (`bbound_eq`). -/

/-- The locals in buckets by identifier modulo `1021` (each bucket in the order of the list). -/
def bucketTrie : List (Ident × CType) → Trie (List (Ident × CType))
  | [] => .leaf
  | e :: rest => (bucketTrie rest).upd (fun o => e :: o.getD []) (bits (e.1 % 1021))

/-- The global names in buckets by identifier modulo `1021`. -/
def gbucketTrie : List Ident → Trie (List Ident)
  | [] => .leaf
  | x :: rest => (gbucketTrie rest).upd (fun o => x :: o.getD []) (bits (x % 1021))

/-- `Scope.bound` on the buckets of `x`. -/
def bbound (lt : Trie (List (Ident × CType))) (gt : Trie (List Ident)) (x : Ident) (ty : CType) :
    Bool :=
  Scope.bound ⟨(lt.look (bits (x % 1021))).getD [], (gt.look (bits (x % 1021))).getD []⟩ x ty

theorem bucketTrie_look (x : Ident) :
    ∀ l : List (Ident × CType),
      ((bucketTrie l).look (bits (x % 1021))).getD [] = l.filter (fun e => e.1 % 1021 == x % 1021)
  | [] => by simp [bucketTrie, Trie.look_leaf]
  | e :: rest => by
      by_cases h : e.1 % 1021 = x % 1021
      · simp only [bucketTrie, h, Trie.look_upd_same, Option.getD_some, bucketTrie_look x rest,
          List.filter_cons, beq_self_eq_true, ↓reduceIte]
      · have hne : bits (e.1 % 1021) ≠ bits (x % 1021) := fun e' => h (bits_inj e')
        simp only [bucketTrie, Trie.look_upd_ne _ _ _ _ hne, bucketTrie_look x rest,
          List.filter_cons, beq_iff_eq, h, ↓reduceIte]

theorem gbucketTrie_look (x : Ident) :
    ∀ g : List Ident,
      ((gbucketTrie g).look (bits (x % 1021))).getD [] = g.filter (fun y => y % 1021 == x % 1021)
  | [] => by simp [gbucketTrie, Trie.look_leaf]
  | y :: rest => by
      by_cases h : y % 1021 = x % 1021
      · simp only [gbucketTrie, h, Trie.look_upd_same, Option.getD_some, gbucketTrie_look x rest,
          List.filter_cons, beq_self_eq_true, ↓reduceIte]
      · have hne : bits (y % 1021) ≠ bits (x % 1021) := fun e' => h (bits_inj e')
        simp only [gbucketTrie, Trie.look_upd_ne _ _ _ _ hne, gbucketTrie_look x rest,
          List.filter_cons, beq_iff_eq, h, ↓reduceIte]

theorem bbound_eq (l : List (Ident × CType)) (g : List Ident) (x : Ident) (ty : CType) :
    bbound (bucketTrie l) (gbucketTrie g) x ty = Scope.bound ⟨l, g⟩ x ty := by
  unfold bbound
  rw [bucketTrie_look, gbucketTrie_look]
  unfold Scope.bound Scope.localNames
  have h1 : x ∈ (l.filter (fun e => e.1 % 1021 == x % 1021)).map Prod.fst ↔ x ∈ l.map Prod.fst := by
    simp only [List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨e, ⟨he, _⟩, rfl⟩; exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩; exact ⟨e, ⟨he, rfl⟩, rfl⟩
  have h2 : (x, ty) ∈ l.filter (fun e => e.1 % 1021 == x % 1021) ↔ (x, ty) ∈ l := by
    simp only [List.mem_filter, beq_self_eq_true, and_true]
  have h3 : x ∈ g.filter (fun y => y % 1021 == x % 1021) ↔ x ∈ g := by
    simp only [List.mem_filter, beq_self_eq_true, and_true]
  have h1' : ((l.filter (fun e => e.1 % 1021 == x % 1021)).map Prod.fst).contains x =
      (l.map Prod.fst).contains x := by
    apply Bool.eq_iff_iff.2; simp only [List.contains_iff_mem, h1]
  rw [h1']
  split <;> apply Bool.eq_iff_iff.2 <;> simp only [List.contains_iff_mem, h2, h3]

/-! ## The whole-program check -/

/-- `checkUnorderedProgram p = []`, decided with the tries. -/
def unordFastOK (p : CsyntaxProgram) : Bool :=
  let gt := gbucketTrie (p.progDefs.map Prod.fst)
  p.progDefs.all fun named =>
    match named.2 with
    | .Gfun (.Internal f) => stmtB (bbound (bucketTrie (localVars f)) gt) f.fnBody
    | _ => true

theorem unordFastOK_iff (p : CsyntaxProgram) :
    unordFastOK p = true ↔ checkUnorderedProgram p = [] := by
  have hb : ∀ f : Function,
      bbound (bucketTrie (localVars f)) (gbucketTrie (p.progDefs.map Prod.fst)) =
        Scope.bound ⟨localVars f, p.progDefs.map Prod.fst⟩ := fun f => by
    funext x ty; exact bbound_eq _ _ x ty
  simp only [unordFastOK, checkUnorderedProgram, List.all_eq_true, List.flatMap_eq_nil_iff]
  refine forall_congr' fun named => imp_congr_right fun _ => ?_
  split
  · rename_i f _
    rw [hb f, stmtB_eq]
    split <;> simp_all
  · simp

/-! ## The other passes as Boolean checks

`checkGlobdef` (through `checkStatement`, `checkExpr`) builds a list of diagnostics with a path for every node;
deciding that this list is empty is deciding that no type of a node contains `volatile` and no builtin is an
inline assembly or a volatile load or store (`checkExpr_eq_nil_iff`, `checkStatement_eq_nil_iff`), which
`exprTypesOK`, `stmtTypesOK` compute directly. -/

mutual

/-- `checkExpr path e = []`, as a Boolean (`checkExpr_eq_nil_iff`). -/
def exprTypesOK : Expr → Bool
  | .Eval _ ty | .Evar _ ty | .Eloc _ _ _ ty => !typeContainsVolatile ty
  | .Efield e _ ty | .Evalof e ty | .Ederef e ty | .Eaddrof e ty | .Eunop _ e ty | .Ecast e ty
  | .Epostincr _ e ty => exprTypesOK e && !typeContainsVolatile ty
  | .Ebinop _ a b ty | .Eseqand a b ty | .Eseqor a b ty | .Eassign a b ty | .Ecomma a b ty =>
      exprTypesOK a && exprTypesOK b && !typeContainsVolatile ty
  | .Econdition a b c ty => exprTypesOK a && exprTypesOK b && exprTypesOK c && !typeContainsVolatile ty
  | .Esizeof t ty | .Ealignof t ty => !typeContainsVolatile t && !typeContainsVolatile ty
  | .Eassignop _ a b rt ty =>
      exprTypesOK a && exprTypesOK b && !typeContainsVolatile rt && !typeContainsVolatile ty
  | .Ecall f args ty => exprTypesOK f && exprlistTypesOK args && !typeContainsVolatile ty
  | .Ebuiltin ef tys args ty =>
      externalAllowed ef && tys.all (fun t => !typeContainsVolatile t) && exprlistTypesOK args &&
        !typeContainsVolatile ty
  | .Eparen e ct ty => exprTypesOK e && !typeContainsVolatile ct && !typeContainsVolatile ty

/-- `checkExprlist path es = []`, as a Boolean. -/
def exprlistTypesOK : Exprlist → Bool
  | .Enil => true
  | .Econs e es => exprTypesOK e && exprlistTypesOK es

end

mutual

/-- `checkStatement path s = []`, as a Boolean (`checkStatement_eq_nil_iff`). -/
def stmtTypesOK : Statement → Bool
  | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => true
  | .Sdo e | .Sreturn (some e) => exprTypesOK e
  | .Ssequence a b => stmtTypesOK a && stmtTypesOK b
  | .Sifthenelse e a b => exprTypesOK e && stmtTypesOK a && stmtTypesOK b
  | .Swhile e s | .Sdowhile e s => exprTypesOK e && stmtTypesOK s
  | .Sfor a e b c => stmtTypesOK a && exprTypesOK e && stmtTypesOK b && stmtTypesOK c
  | .Sswitch e ls => exprTypesOK e && labeledTypesOK ls
  | .Slabel _ s => stmtTypesOK s

/-- `checkLabeled path ls = []`, as a Boolean. -/
def labeledTypesOK : LabeledStatements → Bool
  | .LSnil => true
  | .LScons _ s r => stmtTypesOK s && labeledTypesOK r

end

theorem checkExpr_eq_nil_iff_aux :
    (∀ e : Expr, ∀ path, checkExpr path e = [] ↔ exprTypesOK e = true) ∧
    (∀ es : Exprlist, ∀ path, checkExprlist path es = [] ↔ exprlistTypesOK es = true) := by
  have hE : ∀ e : Expr, ∀ path, checkExpr path e = [] ↔ exprTypesOK e = true := by
    intro e
    induction e using Expr.rec
      (motive_2 := fun es => ∀ path, checkExprlist path es = [] ↔ exprlistTypesOK es = true) <;>
      (try intro path) <;>
      simp_all [checkExpr, checkExprlist, exprTypesOK, exprlistTypesOK, List.append_eq_nil_iff,
        checkType_eq_nil_iff, checkExternal_eq_nil_iff, List.flatMap_eq_nil_iff, List.all_eq_true,
        and_assoc]
  refine ⟨hE, fun es => ?_⟩
  induction es using Exprlist.rec (motive_1 := fun _ => True) with
  | Enil => simp [checkExprlist, exprlistTypesOK]
  | Econs a as _ ih =>
      intro path
      simp only [checkExprlist, exprlistTypesOK, List.append_eq_nil_iff, Bool.and_eq_true, hE a, ih]
  | _ => trivial

theorem checkExpr_eq_nil_iff (path : String) (e : Expr) :
    checkExpr path e = [] ↔ exprTypesOK e = true := checkExpr_eq_nil_iff_aux.1 e path

theorem checkStatement_eq_nil_iff :
    ∀ (st : Statement) (path : String), checkStatement path st = [] ↔ stmtTypesOK st = true := by
  intro st
  induction st using Statement.rec
    (motive_2 := fun ls => ∀ path, checkLabeled path ls = [] ↔ labeledTypesOK ls = true) with
  | Sreturn r => cases r <;> intro path <;> simp [checkStatement, stmtTypesOK, checkExpr_eq_nil_iff]
  | _ =>
      (try intro path)
      simp_all [checkStatement, checkLabeled, stmtTypesOK, labeledTypesOK, List.append_eq_nil_iff,
        checkExpr_eq_nil_iff, and_assoc]

/-- `checkGlobdef path gd = []`, as a Boolean (`globdefOK_iff`, `VerifierWF.checkGlobdef_eq_nil_iff`). -/
def globdefOK : Globdef CFundefC CType → Bool
  | .Gfun (.Internal f) => f.fnParams.all (fun x => !typeContainsVolatile x.2) && stmtTypesOK f.fnBody
  | .Gfun (.External _ _ _ _) => true
  | .Gvar v => !v.gvarVolatile

theorem globdefOK_iff (path : String) (gd : Globdef CFundefC CType) :
    globdefOK gd = true ↔
      match gd with
      | .Gfun (.Internal f) =>
          (∀ x ∈ f.fnParams, typeContainsVolatile x.2 = false) ∧
            checkStatement (path ++ ".body") f.fnBody = []
      | .Gfun (.External _ _ _ _) => True
      | .Gvar v => v.gvarVolatile = false := by
  match gd with
  | .Gfun (.Internal f) =>
      simp only [globdefOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
        checkStatement_eq_nil_iff]
  | .Gfun (.External _ _ _ _) => simp [globdefOK]
  | .Gvar v => simp [globdefOK]

/-- `checkProgram fu p = []`, pass by pass: Boolean checks for the per-definition pass and the unordered pass. -/
def checkProgramFast (firstUnused : Ident) (p : CsyntaxProgram) : Bool :=
  (checkProgramCtl firstUnused p).isEmpty && p.progDefs.all (fun named => globdefOK named.2) &&
    (checkCompEnv p).isEmpty && (checkWellKinded p).isEmpty && (checkIdentifiers p).isEmpty &&
    (checkBuiltinCalls p).isEmpty && unordFastOK p

theorem checkProgramFast_iff (firstUnused : Ident) (p : CsyntaxProgram) :
    checkProgramFast firstUnused p = true ↔ checkProgram firstUnused p = [] := by
  rw [checkProgram_eq_nil_iff]
  simp only [checkProgramFast, Bool.and_eq_true, List.isEmpty_iff, unordFastOK_iff, List.all_eq_true,
    globdefOK_iff "defs", checkGlobdef_eq_nil_iff, and_assoc] <;>
  -- the two `match`es are the same up to their auxiliary matchers (one per module)
  exact Iff.rfl

/-- The faster decision of `Wf` (high priority: chosen by `decide`). -/
instance (priority := high) decWf (firstUnused : Ident) (p : CsyntaxProgram) :
    Decidable (Wf firstUnused p) :=
  decidable_of_iff (checkProgramFast firstUnused p = true) (checkProgramFast_iff firstUnused p)

/-- The faster decision of `checkProgram fu p = []` (high priority: chosen by `decide`). -/
instance (priority := high) decCheckProgram (firstUnused : Ident) (p : CsyntaxProgram) :
    Decidable (checkProgram firstUnused p = []) :=
  decidable_of_iff (checkProgramFast firstUnused p = true) (checkProgramFast_iff firstUnused p)

/-- The faster decision of `checkUnorderedProgram p = []` (high priority: chosen by `decide`). -/
instance (priority := high) decCheckUnordered (p : CsyntaxProgram) :
    Decidable (checkUnorderedProgram p = []) :=
  decidable_of_iff (unordFastOK p = true) (unordFastOK_iff p)

end VerifierWFFast
end SafeCompCert
