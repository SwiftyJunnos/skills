/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import Lean
import SafeCompCert.CsemTCBNonVacuity
import SafeCompCert.Testing.AxiomCheck

/-!
# Enforced non-vacuity of the trusted per-function statements (checker)

Not trusted (a meta-level check, like `Testing.ProvenanceCheck`).  Used by
`tests/calldag/TcbProvenance.lean` (`#pre_reached_check`, run by `tests/calldag/check_tcb.sh`) and
by its negative test `tests/calldag/pre_reached_negative.lean`.

A trusted statement `CSem_fun_spec_holds S p "<f>" Pre Post` or `CSem_fun_safe S p "<f>" Pre`
holds vacuously when no reachable call of `<f>` satisfies `Pre` (e.g. `Pre = False`).  `check`
requires, for every such statement (given by the caller), a **witness**: a theorem among the
candidates (the caller passes the theorems of the non-trusted modules) whose type is *literally*
`CSem_fun_pre_reached S p "<f>" Pre` (`CsemTCBNonVacuity`: a reachable, returning call of `<f>`
satisfying `Pre`), with *syntactically the same* (`Expr` equality, as the other checks of
`TcbProvenance`) external specification `S`, program `p`, name, variable type and `Pre` as the
statement, and whose proof depends only on `propext`, `Classical.choice`, `Quot.sound`
(`AxiomCheck.nonStandardAxioms`: `collectAxioms` and an independent traversal of the
constant bodies; no `sorryAx`, no new axiom).

**The one exception**: a witness is one concrete run, not a specification, so its Boolean
execution check may be proved natively, and that is the recommended route for a new
witness unless kernel evaluation is cheap.  Precisely,
a caller may list exact axioms in `nativePreReachedAxioms` (default `[]`, so every existing
instance is unchanged), and a witness may then depend on **at most one** of them and on no other
non-standard axiom.  Each listed name must exist, be an axiom, have the compiler-generated name
shape `<thm>._native.native_decide.ax_…` and have literally the type
`decide (<execution check> = true) = true` for a head of the closed list
`nativeExecutionChecks` at its exact arity (`nativeAxiomError?`: syntactic, metadata aside, no
unfolding, the canonical `instDecidableEqBool`).  The name shape is never sufficient by itself:
acceptance needs the explicit reviewed list, the type, and the textual gate
`verifier/tests/check_native_decide.py` (allowlist `verifier/tests/native_decide_allow.txt`,
or `--allow FILE` for a standalone project), which confines the tactic to named witness
modules at a named count and forbids `axiom` declarations in every Lean source.  Trusted
for that one Boolean: the Lean compiler and runtime, the C compiler, the shared libraries
and the `@[implemented_by]` / `@[csimp]` of the evaluated closure; the kernel replay
accepts the axiom and does not rerun the computation, while the soundness of the
interpreter, the bridges to `Pre` and the assembly stay kernel-checked.  No other checker
reads this list: trusted statements, `PreCovers`, `Returns`, covered clients and
`names_canonical` stay standard-only, so a native witness is never a premise of another
statement.
-/

open Lean Meta Elab Command

namespace SafeCompCert.Testing.PreReachedCheck

/-- `c a₁ … aₖ` with `c = head` and exactly `k` arguments ↦ the arguments. -/
def appOf? (head : Name) (k : Nat) (e : Expr) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf head && e.getAppNumArgs == k then some e.getAppArgs else none

/-- The key `[S, p, f, X, Pre]` of a statement `CSem_fun_spec_holds S p f Pre Post` or
    `CSem_fun_safe S p f Pre` (implicit variable type `X`), if the type has this shape. -/
def stmtKey? (ty : Expr) : Option (Array Expr) :=
  match appOf? ``SafeCompCert.CsemTCB.CSem_fun_spec_holds 6 ty with
  | some a => some (a.extract 0 5)
  | none => appOf? ``SafeCompCert.CsemTCB.CSem_fun_safe 5 ty

/-- The key `[S, p, f, X, Pre]` of a witness `CSem_fun_pre_reached S p f Pre`. -/
def witnessKey? (ty : Expr) : Option (Array Expr) :=
  appOf? ``SafeCompCert.CsemTCB.CSem_fun_pre_reached 5 ty

/-- The outcome of `check`: violations, number of statements checked, witnesses used. -/
structure Result where
  errs : Array String := #[]
  nStmts : Nat := 0
  used : Array Name := #[]

/-- The standard axioms. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The shape violation message. -/
def shapeMsg (n : Name) : String :=
  s!"{n}: not literally of the form CSem_fun_spec_holds S p f Pre Post or CSem_fun_safe S p f \
    Pre (no definition alias, no leading ∀, no Prop class or structure field; a trusted \
    CD<Alg>Csem module states only these and CSem_safe S p)"

/-- The closed list of generic execution-check functions a configured native `PreReached`
    axiom may evaluate, with their exact elaborated arities (implicit arguments included): the
    chain checks from the initial state or a checkpoint (`Exec/ChainMay`, `CJson/NV/Chain`)
    and the single reached-call checks (`Exec/Run`, `RunInput`, `RunWorld`, `LibcMay`,
    `LibcCJ`, `CJson/ExecCJ`).  Designated by name, so this checker does not import the
    execution stack; a misspelled entry fails closed (no axiom type carries it).  Not listed,
    deliberately: complete-run and stuck checks, checkpoint segments, project-local checks and
    aliases — a project that needs one extends this list in review, or states its Boolean with a
    listed head.  The list restricts the shape only; that the Boolean implies the witness is
    the kernel-checked bridge in the witness proof itself. -/
def nativeExecutionChecks : List (Name × Nat) :=
  [(`SafeCompCert.CsemDirect.MinizGlue.checkChainMayC, 5),
   (`SafeCompCert.CsemDirect.MinizGlue.checkChainMayCFrom, 4),
   (`SafeCompCert.CsemDirect.CJson.NV.checkChainCJ, 6),
   (`SafeCompCert.CsemDirect.CJson.NV.checkChainCJC, 6),
   (`SafeCompCert.CsemDirect.CJson.NV.checkChainCJCFrom, 5),
   (`SafeCompCert.CsemDirect.Exec.checkPreReachedId, 6),
   (`SafeCompCert.CsemDirect.Exec.checkPreReachedIdW, 9),
   (`SafeCompCert.CsemDirect.Exec.checkPreReachedIdS, 9),
   (`SafeCompCert.CsemDirect.Exec.checkPreReachedIdMay, 8),
   (`SafeCompCert.CsemDirect.Exec.checkPreReachedIdCJ, 9),
   (`SafeCompCert.CsemDirect.CJson.CJ.checkPreReachedCJ, 9)]

/-- Is `e`, metadata aside, exactly the constant `n`? -/
def isConst (n : Name) (e : Expr) : Bool := e.consumeMData.isConstOf n

/-- The execution-check head of a type literally `decide (H … = true) = true`, where `H` is a
    head of `nativeExecutionChecks` at its exact arity, or `none`.  Syntactic (`Expr` shape,
    metadata aside at the inspected nodes; nothing is unfolded or reduced, so an alias, a
    projection, `@decide` at another `Decidable` instance or `H … = false` is rejected): the
    outer and inner equalities are `Eq Bool _ Bool.true`, the decision is `Decidable.decide`
    at `instDecidableEqBool (H …) Bool.true` for syntactically the same `H …`. -/
def nativeAxiomHead? (ty : Expr) : Option Name := do
  let a ← appOf? ``Eq 3 ty
  guard (isConst ``Bool a[0]! && isConst ``Bool.true a[2]!)
  let d ← appOf? ``Decidable.decide 2 a[1]!
  let p ← appOf? ``Eq 3 d[0]!
  guard (isConst ``Bool p[0]! && isConst ``Bool.true p[2]!)
  let b := p[1]!.consumeMData
  let i ← appOf? ``instDecidableEqBool 2 d[1]!
  guard (i[0]!.consumeMData == b && isConst ``Bool.true i[1]!)
  (nativeExecutionChecks.find? fun (h, k) =>
    b.getAppFn.isConstOf h && b.getAppNumArgs == k).map (·.1)

/-- Does `n` have the name shape Lean gives the axiom of a native decision,
    `<thm>._native.native_decide.ax_…`?  A necessary condition only, never the acceptance
    criterion (`nativeAxiomError?`).  The components are compared as strings, so this checker
    itself holds no tactic token for `verifier/tests/check_native_decide.py` to confine. -/
def isNativeDecideName (n : Name) : Bool :=
  match n.components.reverse with
  | last :: mid :: pre :: _ :: _ =>
    last.toString.startsWith "ax_" && mid.toString == "native_decide" &&
      pre.toString == "_native"
  | _ => false

/-- Why the configured name `n` is not an admissible native `PreReached` axiom, or `none`:
    it must exist in `env`, be an axiom (not a theorem, definition or opaque constant), carry
    the generated name shape (`isNativeDecideName`) and state literally the decision of a
    recognised execution check (`nativeAxiomHead?`). -/
def nativeAxiomError? (env : Environment) (n : Name) : Option String :=
  match env.find? n with
  | none => some s!"configured native PreReached axiom {n} not found"
  | some (.axiomInfo a) =>
    if !isNativeDecideName n then
      some s!"configured native PreReached axiom {n}: not of the generated name shape \
        <thm>._native.native_decide.ax_…"
    else if (nativeAxiomHead? a.type).isNone then
      some s!"configured native PreReached axiom {n}: its type is not literally \
        decide (<execution check> = true) = true for a head of \
        PreReachedCheck.nativeExecutionChecks at its exact arity: {a.type}"
    else none
  | some _ => some s!"configured native PreReached axiom {n} is not an axiom"

/-- The violations of a configured list of native `PreReached` axioms (`nativeAxiomError?`
    of each, a name listed more than once). -/
def nativeConfigErrors (env : Environment) (configured : List Name) : Array String :=
  Id.run do
  let mut errs : Array String := #[]
  let mut seen : List Name := []
  for n in configured do
    if seen.contains n then
      errs := errs.push s!"configured native PreReached axiom {n} is listed more than once"
    else
      seen := n :: seen
      if let some e := nativeAxiomError? env n then errs := errs.push e
  return errs

/-- Check every statement of `stmts` (theorem names; other shapes are reported) against the
    witness candidates `cands` (theorem names).  `inst` maps the type of a statement to the
    statement checked (default: itself); an instance whose statements are universally quantified
    over a parameter with a hypothesis passes the instance of the type at a value satisfying the
    hypothesis, and checks that value separately (`RegParamCheck`).
    `nativePreReachedAxioms` is the explicit, reviewed configuration of the native exception
    (the header of this module; default `[]`): its violations are reported
    (`nativeConfigErrors`, whether or not any witness uses a listed name), and a witness is
    accepted only when its non-standard axioms are at most one admissible listed axiom.  A
    listed axiom that is inadmissible admits nothing.  `includeConfigErrors := false` leaves
    those configuration violations out of the result, for a caller that checks several groups
    of statements against one configuration and reports `nativeConfigErrors` itself, once
    (`HeldStmtCheck.check`); admissibility is decided the same way either way, so it admits
    no witness the default would reject. -/
def check (stmts cands : Array Name) (inst : Expr → Expr := id)
    (nativePreReachedAxioms : List Name := []) (includeConfigErrors : Bool := true) :
    CoreM Result := do
  let env ← getEnv
  let admissible := nativePreReachedAxioms.eraseDups.filter
    fun n => (nativeAxiomError? env n).isNone
  let mut ws : Array (Name × Array Expr) := #[]
  for n in cands do
    if let some (.thmInfo t) := env.find? n then
      if let some k := witnessKey? t.type then ws := ws.push (n, k)
  -- the axioms of every candidate witness, in one shared traversal (`AxiomCheck`)
  let axs : Std.HashMap Name (List Name) :=
    Std.HashMap.ofList (← AxiomCheck.nonStandardAxiomsBatch (ws.map (·.1))).toList
  let mut r : Result :=
    { errs := if includeConfigErrors then nativeConfigErrors env nativePreReachedAxioms else #[] }
  for n in stmts do
    let some ci := env.find? n
      | r := { r with errs := r.errs.push s!"statement {n} not found" }
    let some key := stmtKey? (inst ci.type)
      | r := { r with errs := r.errs.push (shapeMsg n) }
    r := { r with nStmts := r.nStmts + 1 }
    match ws.find? (fun (_, k) => k == key) with
    | none =>
      r := { r with errs := r.errs.push s!"{n}: no theorem (in a non-trusted module) of type \
        CSem_fun_pre_reached {key[0]!} {key[1]!} {key[2]!} {key[4]!} (a reachable, returning \
        call satisfying the precondition; convention: <fn>_pre_reached in CD<Alg>CsemRun)" }
    | some (w, _) =>
      let bad := axs.getD w []
      if bad.length ≤ 1 && bad.all admissible.contains then
        unless r.used.contains w do r := { r with used := r.used.push w }
      else
        r := { r with errs := r.errs.push (s!"{n}: its witness {w} depends on non-standard \
          axioms {bad}" ++ if nativePreReachedAxioms.isEmpty then "" else
          s!" (at most one admissible configured native PreReached axiom is allowed, \
            configured: {nativePreReachedAxioms})") }
  return r

/-- The theorems declared in the modules `mods` of the environment (compiler-internal names
    skipped). -/
def theoremsOfModules (env : Environment) (mods : Name → Bool) : Array Name := Id.run do
  let names := env.header.moduleNames
  let mut out := #[]
  for i in [0:names.size] do
    unless mods names[i]! do continue
    for n in env.header.moduleData[i]!.constNames do
      if n.isInternal then continue
      if let some (.thmInfo _) := env.find? n then out := out.push n
  return out

/-- The module declaring `c` (`none`: the current file, or not found). -/
def moduleOf (env : Environment) (c : Name) : Option Name :=
  -- `(env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!` (`EnvModules.moduleOf?_eq`)
  EnvModules.moduleOf? env c

/-- Does the type `ty` mention `CSem_fun_spec_holds` or `CSem_fun_safe`, directly or through the
    definitions (values) and inductive types (constructor types) declared in a module accepted by
    `unfold` (`none`: the current file)?  This sees through definition aliases (`def MySpec :=
    CSem_fun_spec_holds …`), `Prop` classes or structures whose fields are such statements, and
    leading binders. -/
def mentionsStmt (env : Environment) (unfold : Option Name → Bool) (ty : Expr) : Bool := Id.run do
  let targets := [``SafeCompCert.CsemTCB.CSem_fun_spec_holds, ``SafeCompCert.CsemTCB.CSem_fun_safe]
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := ty.getUsedConstants
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if targets.contains n then return true
    if seen.contains n then continue
    seen := seen.insert n
    unless env.contains n && unfold (moduleOf env n) do continue
    let some ci := env.find? n | continue
    let es : Array Expr := match ci with
      | .defnInfo d => #[d.type, d.value]
      | .thmInfo d => #[d.type]
      | .inductInfo d => #[d.type]
      | .ctorInfo d => #[d.type]
      | _ => #[ci.type]
    let extra : Array Name := match ci with
      | .inductInfo d => d.ctors.toArray
      | _ => #[]
    for e in es do
      for u in e.getUsedConstants do
        unless seen.contains u do stack := stack.push u
    for u in extra do
      unless seen.contains u do stack := stack.push u
  return false

/-- Is the inductive type of the constructor `c` a family of propositions (its type ends in
    `Prop`)? -/
def ctorOfPropType (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.ctorInfo d) => match env.find? d.induct with
    | some (.inductInfo i) => i.type.getForallBody.isProp
    | _ => false
  | _ => false

/-- A theorem genuinely generated by Lean for a type declared by the module: a field projection
    (`getProjectionFnInfo?`: `<Pre>.args_eq`, …), or `<T>.mk.inj` / `.injEq` / `.sizeOf_spec`
    where `<T>.mk` is a constructor of a type that is **not** a family of propositions (Lean
    generates none of these for a `Prop` structure, so a theorem with such a name is
    hand-written). -/
def generatedThm (env : Environment) (n : Name) : Bool :=
  (env.getProjectionFnInfo? n).isSome ||
    (match env.find? n.getPrefix with
      | some (.ctorInfo _) =>
        !ctorOfPropType env n.getPrefix &&
          [`inj, `injEq, `sizeOf_spec].any fun s => n.getString! == s.toString
      | _ => false)

/-- The statements to check among the constants `cs` of a trusted `CD<Alg>Csem` module (all its
    constants: theorems **and** definitions, private and `_`-prefixed names included):

    * every constant whose type mentions `CSem_fun_spec_holds` or `CSem_fun_safe` (`mentionsStmt`,
      through aliases declared in a module accepted by `unfold`) — whatever its kind or name;
    * every other non-internal theorem, except a literal whole-program `CSem_safe S p` and the
      theorems Lean genuinely generates for the module's types (`generatedThm`).

    `check` then reports each selected constant whose type is not literally `CSem_fun_spec_holds
    S p f Pre Post` / `CSem_fun_safe S p f Pre`: an alias, a leading `∀`, a `Prop` class field, …
    is a violation, not silently skipped. -/
def selectStmts (env : Environment) (unfold : Option Name → Bool) (cs : Array Name) :
    Array Name :=
  cs.filter fun n => match env.find? n with
    | some ci =>
      mentionsStmt env unfold ci.type ||
        (match ci with
          | .thmInfo _ => !n.isInternal && !generatedThm env n &&
              (appOf? ``SafeCompCert.CsemTCB.CSem_safe 2 ci.type).isNone
          | _ => false)
    | none => false

/-- All constants declared in the modules `mods` (internal names included). -/
def constantsOfModules (env : Environment) (mods : Name → Bool) : Array Name := Id.run do
  let names := env.header.moduleNames
  let mut out := #[]
  for i in [0:names.size] do
    unless mods names[i]! do continue
    out := out ++ env.header.moduleData[i]!.constNames
  return out

/-- The trusted statements of the modules `CD<Alg>Csem` (`alg? m = some <Alg>`), with their
    `<Alg>`: `selectStmts` on all their constants, aliases unfolded through the trusted modules
    accepted by `unfold`. -/
def csemStatements (env : Environment) (alg? : Name → Option String)
    (unfold : Option Name → Bool) : Array (Name × String) := Id.run do
  let mods := env.header.moduleNames
  let mut out := #[]
  for i in [0:mods.size] do
    let some alg := alg? mods[i]! | continue
    for n in selectStmts env unfold env.header.moduleData[i]!.constNames do
      out := out.push (n, alg)
  return out

/-- The theorems declared in the current file. -/
def localTheorems (env : Environment) : Array Name :=
  env.constants.map₂.foldl (fun acc n ci => match ci with
    | .thmInfo _ => if n.isInternal then acc else acc.push n
    | _ => acc) #[]

/-- Run `check` and report: one summary line, one error per violation (`PRE-REACHED CHECK
    VIOLATION`). -/
def report (what : String) (stmts cands : Array Name) (inst : Expr → Expr := id)
    (nativePreReachedAxioms : List Name := []) : CommandElabM Unit := do
  let r ← liftCoreM (check stmts cands inst nativePreReachedAxioms)
  let axs := if nativePreReachedAxioms.isEmpty then "standard axioms only" else
    s!"standard axioms or at most one configured native PreReached axiom \
      {nativePreReachedAxioms}"
  logInfo m!"PreReached: {r.nStmts} {what} statements checked for a witness \
    CSem_fun_pre_reached (same S/p/function/Pre, {axs}); {r.used.size} witness \
    theorems used, {r.errs.size} violations."
  for e in r.errs do logError m!"PRE-REACHED CHECK VIOLATION: {e}"

end SafeCompCert.Testing.PreReachedCheck
