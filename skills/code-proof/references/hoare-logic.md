# Hoare logic in Lean (optional)

LHL stands for **Leanified Hoare Logic**: encode a Hoare logic as a Lean inductive and prove it sound against an executable semantics, so each derivation ends in the kernel. None of this is required. The default route goes by function = model through symbolic execution (`proofs.md`). Reach for these rules where a loop or a call proves more easily with invariants and contracts.

## The rules

`F ⊢[Γ] ⦃P⦄ c ⦃Q | R⦄`: given procedure table `F` plus proved contracts `Γ`, running from `P` cannot fault; falling through satisfies `Q`, and returning satisfies `R`. Assertions have type `State → Prop`. That judgement gives partial correctness only, not termination.

What follows is an abbreviated sketch of the rules, not a module that stands alone. Consult the pinned `LHL` snapshot, where the rules are the `WpD` inductive in `breeze/lean/LHL/WP/WP.lean` (contracts in `LHL/Logic/Contracts.lean`) for the full signatures, covering array stores and blocking.

```lean
abbrev Ctx := PName → State → List Int → Assn × Assn   -- (pre, post) per call site

inductive HoareP (F : Table) (Γ : Ctx) : Assn → Com → Assn → Assn → Prop where
  | skip   : HoareP F Γ Q .skip Q R
  | fail   : HoareP F Γ (fun _ => False) .fail Q R
  | ret    : HoareP F Γ R .ret Q R
  | assign : HoareP F Γ (fun σ => e.defined σ ∧ Q (σ.setVar x (e.val σ))) (.assign x e) Q R
  | havoc  : HoareP F Γ (fun σ => ∀ v, Q (σ.setVar x v)) (.havoc x) Q R
  | seq    : HoareP F Γ P c₁ M R → HoareP F Γ M c₂ Q R → HoareP F Γ P (.seq c₁ c₂) Q R
  | if_    : (∀ σ, P σ → b.defined σ) →
             HoareP F Γ (fun σ => P σ ∧ b.val σ) c₁ Q R →
             HoareP F Γ (fun σ => P σ ∧ ¬ b.val σ) c₂ Q R → HoareP F Γ P (.if_ b c₁ c₂) Q R
  | while  : (∀ σ, I σ → b.defined σ) →
             HoareP F Γ (fun σ => I σ ∧ b.val σ) c I R →
             HoareP F Γ I (.whileDo b c) (fun σ => I σ ∧ ¬ b.val σ) R
  | call   : F.lookup p = some pr →
             HoareP F Γ (fun σ => let vs := args.map (·.val σ)
               (∀ e ∈ args, e.defined σ) ∧ (Γ p σ vs).1 (pr.enter σ vs)
               ∧ ∀ τ, (Γ p σ vs).2 τ → Q (pr.exit σ τ)) (.call p args) Q R
  | conseq : (∀ σ, P σ → P' σ) → HoareP F Γ P' c Q' R → (∀ σ, Q' σ → Q σ) →
             HoareP F Γ P c Q R

-- Recursion rule: every body meets its contract, assuming all contracts.
def Contracts (F : Table) (Γ : Ctx) : Prop :=
  ∀ p pr σ₀ vs, F.lookup p = some pr →
    HoareP F Γ (Γ p σ₀ vs).1 pr.body (Γ p σ₀ vs).2 (Γ p σ₀ vs).2

theorem sound (hC : Contracts F Γ) (h : HoareP F Γ P c Q R) :
    ∀ σ, P σ → NeverFaults F c σ ∧ FinishesIn F c Q σ ∧ ReturnsIn F c R σ
```

Points that matter:

- **Safety lives in the preconditions** (`defined`, in-bounds), so each derivation shows no fault.
- **Two postconditions:** `ret` and normal termination are distinct exits. Use `Q | R` where their obligations differ; `Q | Q` abbreviates the valid single-postcondition form.
- **Call frame:** `pr.exit` restores parameters and locals, not globals or arrays. Contracts need to state any global/array preservation the caller requires, while body proofs must establish it. Relational contracts may use Lean auxiliary variables (`Γ : Int → Ctx`).
- **Partial correctness:** `while` lacks a variant; prove termination separately.
- **Useful derived rules:** one-sided consequence; framing (facts about variables untouched by `c` survive); `∃`/`∀`/`∨`/`∧` in preconditions; dead branches.
- **Pointwise variant:** identical rules read backwards from a single state, with premises `e.eval σ = .ok v` rather than `defined` guards. A derivation then becomes a symbolic execution with only these abstraction points: `seq`'s middle assertion, invariants and contracts.

## Over the shared semantics

The triple below gives a schematic definition of partial correctness for a function call, built on the shared semantics (`semantics/Proofs/Exec.lean`). Before using it, check imports plus outcome constructors against the pinned revision:

```lean
def Triple (P : Program) (L : Lib) (f : String)
    (pre : List Val → St → Prop) (post : List Val → St → Val → St → Prop) : Prop :=
  ∀ n o vs s, pre vs s →
    match runM (callFunc P L n f vs) o s with
    | (.ok v, s')            => post vs s v s'
    | (.error (.ub _), _)    => False
    | (.error (.stuck _), _) => False
    | (.error _, _)          => True   -- fault, exn, outOfFuel: partial correctness
```

Turn the rules into lemmas about `Triple` using the `sym_*` equations (`semantics/Proofs/Sym.lean`), with `Contracts` spanning the call graph. Keep the result in the project; should it pay off across more than one function, offer it upstream with its soundness proof.
