/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import Lean
import SafeCompCert.Testing.AxiomCheck

/-!
# The use of the termination statements `CSem_fun_returns[_any]` (checker)

Not trusted (a meta-level check, like `Testing.PreReachedCheck`).  Used by
`tests/calldag/TcbProvenance.lean` (`#returns_check`, run by `tests/calldag/check_tcb.sh`), by
every per-project provenance instance (through the generic provenance check) and by the negative
test `tests/calldag/returns_negative.lean`.  Track WITNESS, decision D2 (`docs/witness/JOURNAL.md`).

`CsemTCB.CSem_fun_returns` / `CSem_fun_returns_any` (`SafeCompCert/CsemTCBReturns.lean`) state a
termination claim (may-termination on the precondition: some run of each such call returns).
The verifier's specifications are partial correctness; the maintainer's rule is that such a claim
is a **non-vacuity statement only, never a premise**.  The **claim notions** are the trusted
notions asserting that a run exists: the two termination notions, `CSem_fun_pre_reached`,
`CSem_lib_contract_reached`, `CSem_call_returns`, `CSem_eval_call`, `CSem_call_stops` and
`CallRun.RunUntil` (with its constructors and lemmas).  The modules that define them and the
statement forms (`CsemTCB`, `CsemTCBNonVacuity`, `CsemTCBReturns`, `CallRun`, `CsemTCBLibState`,
the `notionModules`) are exempt and are not
unfolded: `CSem_fun_spec_holds` uses `CSem_eval_call` as a hypothesis (partial correctness), so
the check stops at the statement forms and looks at their arguments.  On the elaborated constants
of the trusted modules, each with a role:

* **vocabulary** (`SafeCompCert.CsemTCBReturns` and `SafeCompCert.CsemTCBReturnsAny`): they declare exactly the two definitions (and their
  compiler-generated
  auxiliaries);
* **statements** (a trusted `<Proj>Returns` module): every constant (internal names excepted:
  the internal-name check of the generic provenance checker checks separately that they are
  generated auxiliaries) is a theorem whose type is *literally* `CSem_fun_returns S p "<f>" Pre`
  or `CSem_fun_returns_any S F "<f>" Pre` (no alias, no leading `∀`, no definition); its arguments
  do not mention a claim notion (directly or through definitions of trusted modules); it is
  **paired**: a theorem of a trusted module has type literally `CSem_fun_safe S p "<f>" Pre`
  (resp. `CSem_fun_safe_any S F "<f>" Pre`, the head of `CsemTCB` or of `CsemTCBAnyWF`: `safeAnyHeads`)
  with syntactically the same arguments (`Expr`
  equality, implicit variable type included); and, for `CSem_fun_returns S p "<f>" Pre`, a
  theorem of the environment has type literally `CSem_fun_pre_reached S p "<f>" Pre` (same
  arguments) and uses only the standard axioms (direct non-vacuity, independent of the instance's
  own pre-reached check; for `_any`, non-vacuity rests on the pairing with `CSem_fun_safe_any`);
* **other** trusted constants (outside the `notionModules`): their types (and the values of
  definitions, the types of constructors; for a theorem of type `CSem_fun_pre_reached …`, its
  arguments) do not mention a claim notion, directly or through the definitions and inductive
  types of trusted modules — so no precondition, postcondition, domain, library or premise of a
  trusted statement contains a termination or reachability claim, and no termination statement
  lies outside a `<Proj>Returns` module.

**Adoption guards** (`adoptionErrors`): every imported module named `SafeCompCert.Testing.*Returns`
is trusted by the configuration, and every theorem of the environment of type literally
`CSem_fun_returns[_any] …` outside the trusted modules (a proof module, the current file) is
restated with the same arguments by a trusted `<Proj>Returns` theorem; so a statement module left
out of an instance's `trustedModules`, or a proof module named `…Returns`, is reported, not
silently skipped.

**Limits.** The claim notions are designated by name: a claim re-derived from the port's
semantics without them (e.g. `Star (Step S ge) s t s'` with a final-state condition, written in a
trusted precondition) is not recognised, and remains for the review of the trusted lines (the
provenance checker confines the trusted statements to the trusted modules, the libc
specification, the program data and listed constants).  The pairing is syntactic (`Expr`
equality): an eta-expanded or restated precondition is reported as unpaired (safe direction).
(The axioms of the trusted theorems are checked by the trusted-axiom checks, as for every trusted
statement.)  This module does not import `CsemTCBReturns`, so that importing the checker (the
generic provenance checker does) does not bring the vocabulary module, trusted whenever imported,
into every checked environment.
-/

open Lean Meta Elab Command

namespace SafeCompCert.Testing.ReturnsCheck

/-- The two termination notions. -/
def targets : List Name :=
  [`SafeCompCert.CsemTCB.CSem_fun_returns, `SafeCompCert.CsemTCB.CSem_fun_returns_any]

/-- The non-vacuity witness notion `CSem_fun_pre_reached` (`CsemTCBNonVacuity`). -/
def preReachedName : Name := `SafeCompCert.CsemTCB.CSem_fun_pre_reached

/-- The **claim notions**: the trusted notions that assert that a run exists (a return, or a
    return or a stuck state): the two termination notions, `CSem_fun_pre_reached`,
    `CSem_call_returns`, `CSem_eval_call`, `CSem_call_stops` and `RunUntil` (with its constructors,
    recursors and lemmas: every constant whose name extends `CallRun.RunUntil`), and the
    library-contract non-vacuity form `CSem_lib_contract_reached` (`CsemTCBLibState`).  None of
    them may occur in a trusted precondition, postcondition, domain, library, bundle or premise. -/
def claims : List Name :=
  targets ++ [preReachedName, `SafeCompCert.CsemTCB.CSem_lib_contract_reached,
    `SafeCompCert.CsemTCB.CSem_call_returns,
    `SafeCompCert.CsemTCB.CSem_eval_call, `SafeCompCert.CsemTCB.CSem_call_stops,
    `SafeCompCert.CallRun.RunUntil]

/-- Is `n` a claim notion (or a constant whose name extends one: `RunUntil.done`, …)? -/
def isClaim (n : Name) : Bool := claims.any (·.isPrefixOf n)

/-- The modules that **define** the claim notions and the statement forms (`CsemTCB`,
    `CsemTCBNonVacuity`, `CsemTCBReturns`, `CallRun`, `CsemTCBLibState`): their constants are
    exempt from the claim check and are not unfolded by it (`CSem_fun_spec_holds` is defined with
    `CSem_eval_call`, where an evaluation is a hypothesis: partial correctness; the library
    contracts of `CsemTCBLibState` are built on it).  The arguments of a library-contract statement
    — its law family and its bundle, whose entries name the preconditions and postconditions —
    are trusted definitions, unfolded and scanned like any other. -/
def notionModules : List Name :=
  [`SafeCompCert.CsemTCB, `SafeCompCert.CsemTCBNonVacuity, `SafeCompCert.CsemTCBReturns,
    `SafeCompCert.CallRun, `SafeCompCert.CsemTCBLibState,
    -- the any-client parts split out of `CsemTCB`, `CsemTCBReturns`, `CsemTCBLibState`
    `SafeCompCert.CsemTCBAny, `SafeCompCert.CsemTCBReturnsAny, `SafeCompCert.CsemTCBLibStateAny]

/-- The vocabulary modules: `CsemTCBReturns` (`CSem_fun_returns`) and `CsemTCBReturnsAny`
    (`CSem_fun_returns_any`, split out of `CsemTCBReturns`). -/
def vocabModules : List Name := [`SafeCompCert.CsemTCBReturns, `SafeCompCert.CsemTCBReturnsAny]

/-- `c a₁ … aₖ` with `c = head` and exactly `k` arguments ↦ the arguments. -/
def appOf? (head : Name) (k : Nat) (e : Expr) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf head && e.getAppNumArgs == k then some e.getAppArgs else none

/-- `(any?, [S, p/F, f, X, Pre])` of a literal `CSem_fun_returns S p f Pre` (`false`) or
    `CSem_fun_returns_any S F f Pre` (`true`). -/
def returnsKey? (ty : Expr) : Option (Bool × Array Expr) :=
  match appOf? `SafeCompCert.CsemTCB.CSem_fun_returns 5 ty with
  | some a => some (false, a)
  | none => (appOf? `SafeCompCert.CsemTCB.CSem_fun_returns_any 5 ty).map (true, ·)

/-- The any-client safety heads a `CSem_fun_returns_any` statement may be paired with: the old
    `CsemTCB.CSem_fun_safe_any` (premise `SafeCAccepted`, module `CsemTCBAny`, deleted on the Csem-direct
    branch) and the `CsemTCBAnyWF.CSem_fun_safe_any` (premise `SafeCAcceptedWF`, M11 decision; the
    restored `CsemTCBReturns` states `CSem_fun_returns_any` over `SafeCAcceptedWF`; track cdp-infra M2, negative
    test `tests/calldag/returns_wf_negative.sh`). -/
def safeAnyHeads : List Name :=
  [`SafeCompCert.CsemTCB.CSem_fun_safe_any, `SafeCompCert.CsemTCBAnyWF.CSem_fun_safe_any]

/-- `(any?, [S, p/F, f, X, Pre])` of a literal `CSem_fun_safe S p f Pre` / `CSem_fun_safe_any S F
    f Pre` (either head of `safeAnyHeads`). -/
def safeKey? (ty : Expr) : Option (Bool × Array Expr) :=
  match appOf? `SafeCompCert.CsemTCB.CSem_fun_safe 5 ty with
  | some a => some (false, a)
  | none => (safeAnyHeads.findSome? (appOf? · 5 ty)).map (true, ·)

/-- The module declaring `c` (`none`: the current file, or not found). -/
def moduleOf (env : Environment) (c : Name) : Option Name :=
  -- `(env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!` (`EnvModules.moduleOf?_eq`)
  EnvModules.moduleOf? env c

/-- A claim notion mentioned by the expressions `es`, directly or through the definitions
    (values), theorems (types) and inductive types (constructor types) declared in a module
    accepted by `unfold` (`none`: the current file), the `notionModules` excepted (not
    unfolded).  `clean`: constants already known to reach no claim notion with the same `unfold`
    (the constants visited by earlier calls that returned `none`; track witness-perf, journal M11):
    they are neither expanded nor pushed.  The result is the same as with no clean constants: a
    clean constant is not a claim notion and everything it reaches (with this `unfold`) is clean,
    so skipping it removes from the traversal only steps that push and pop clean constants, and the
    other constants are popped, checked and expanded in the same order.  Returns the claim found,
    or `none` with `clean` extended by the constants visited (closed under the traversal, no claim
    among them).  Negative test: `tests/calldag/returns_clean_negative.lean` (a claim reached past a
    shared clean sub-definition, and after a traversal that found it). -/
def claimInC? (env : Environment) (unfold : Option Name → Bool) (clean : NameHashSet)
    (es : Array Expr) : Option Name × NameHashSet := Id.run do
  let mut seen : NameHashSet := {}
  let mut stack : Array Name := es.foldl (fun acc e => acc ++ e.getUsedConstants) #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if isClaim n then return (some n, clean)
    if seen.contains n || clean.contains n then continue
    seen := seen.insert n
    unless env.contains n do continue
    let m := moduleOf env n
    unless unfold m do continue
    if m.any notionModules.contains then continue
    let some ci := env.find? n | continue
    let es : Array Expr := match ci with
      | .defnInfo d => #[d.type, d.value]
      | .inductInfo d => #[d.type]
      | _ => #[ci.type]
    let extra : Array Name := match ci with
      | .inductInfo d => d.ctors.toArray
      | _ => #[]
    for e in es do
      for u in e.getUsedConstants do
        unless seen.contains u || clean.contains u do stack := stack.push u
    for u in extra do
      unless seen.contains u || clean.contains u do stack := stack.push u
  return (none, seen.fold (·.insert ·) clean)

/-- A claim notion mentioned by the expressions `es` (`claimInC?` with no clean constants). -/
def claimIn? (env : Environment) (unfold : Option Name → Bool) (es : Array Expr) : Option Name :=
  (claimInC? env unfold {} es).1

/-- The role of a trusted constant. -/
inductive Role where
  | vocab
  | stmt
  | other
  deriving BEq

/-- The outcome of `check`. -/
structure Result where
  errs : Array String := #[]
  nStmts : Nat := 0
  nAny : Nat := 0
  /-- The keys `[S, p, f, X, Pre]` of the per-program statements (`CSem_fun_returns`). -/
  keys : Array (Name × Array Expr) := #[]

/-- Check the trusted constants `cs` (with their roles); `unfold` accepts the trusted modules (the
    definitions followed by `claimIn?`); `pairs` are the theorems among which the paired
    `CSem_fun_safe[_any]` statements are searched (the theorems of the trusted modules). -/
def check (env : Environment) (unfold : Option Name → Bool) (cs : Array (Name × Role))
    (pairs : Array Name) : Result := Id.run do
  let safes : Array (Bool × Array Expr) := pairs.filterMap fun n =>
    match env.find? n with
    | some (.thmInfo t) => safeKey? t.type
    | _ => none
  let mut r : Result := {}
  -- constants found to reach no claim notion (`claimInC?`): shared by the traversals of this check
  let mut clean : NameHashSet := {}
  for (n, role) in cs do
    let some ci := env.find? n | r := { r with errs := r.errs.push s!"{n} not found" }
    match role with
    | .vocab =>
      unless n.isInternal || targets.contains n do
        r := { r with errs := r.errs.push s!"{n}: the vocabulary module {((moduleOf env n).map toString).getD "(the current file)"} \
          ({vocabModules}) declares only CSem_fun_returns and CSem_fun_returns_any" }
    | .stmt =>
      if n.isInternal then continue
      match ci with
      | .thmInfo t =>
        match returnsKey? t.type with
        | none =>
          r := { r with errs := r.errs.push s!"{n}: not literally of the form CSem_fun_returns S p \
            f Pre or CSem_fun_returns_any S F f Pre (a <Proj>Returns module states only these: no \
            alias, no leading ∀, no other statement)" }
        | some (any, key) =>
          r := { r with nStmts := r.nStmts + 1, nAny := r.nAny + (if any then 1 else 0) }
          unless any do r := { r with keys := r.keys.push (n, key) }
          let (claim, clean') := claimInC? env unfold clean key
          clean := clean'
          if let some c := claim then
            r := { r with errs := r.errs.push s!"{n}: an argument of the statement mentions the \
              claim notion {c} (a termination or reachability claim is never a premise)" }
          unless safes.any (· == (any, key)) do
            let what := if any then "CSem_fun_safe_any" else "CSem_fun_safe"
            r := { r with errs := r.errs.push s!"{n}: no trusted theorem of type {what} \
              {key[0]!} {key[1]!} {key[2]!} {key[4]!} (the same external specification, \
              program or library, name and precondition)" }
      | _ =>
        r := { r with errs := r.errs.push s!"{n}: a <Proj>Returns module declares only theorems \
          CSem_fun_returns / CSem_fun_returns_any (found another kind of constant)" }
    | .other =>
      if (moduleOf env n).any notionModules.contains then continue
      let es : Array Expr := match ci with
        | .defnInfo d => #[d.type, d.value]
        | .thmInfo d =>
          -- a non-vacuity statement `CSem_fun_pre_reached …`: its arguments (a termination
          -- statement outside a `<Proj>Returns` module is reported: it would escape the pairing)
          let ty := d.type.consumeMData
          if ty.getAppFn.isConstOf preReachedName then ty.getAppArgs else #[ty]
        | _ => #[ci.type]
      let es := match ci with
        | .inductInfo d => es ++ d.ctors.toArray.filterMap fun c => (env.find? c).map (·.type)
        | _ => es
      let (claim, clean') := claimInC? env unfold clean es
      clean := clean'
      if let some c := claim then
        r := { r with errs := r.errs.push s!"{n}: mentions the claim notion {c} outside a \
          <Proj>Returns statement (a termination or reachability claim is never part of a \
          trusted precondition, postcondition, domain, library, definition or premise)" }
  return r

/-- The trusted constants of the environment with their roles: `isStmtModule` selects the
    `<Proj>Returns` modules among the modules satisfying `trusted`. -/
def trustedRoles (env : Environment) (trusted : Name → Bool) (isStmtModule : Name → Bool) :
    Array (Name × Role) := Id.run do
  let mods := env.header.moduleNames
  let mut out := #[]
  for i in [0:mods.size] do
    let m := mods[i]!
    let role : Option Role :=
      if vocabModules.contains m then some .vocab
      else if trusted m then some (if isStmtModule m then .stmt else .other)
      else none
    let some role := role | continue
    for n in env.header.moduleData[i]!.constNames do out := out.push (n, role)
  return out

/-- The theorems of the modules satisfying `trusted`. -/
def trustedTheorems (env : Environment) (trusted : Name → Bool) : Array Name := Id.run do
  let mods := env.header.moduleNames
  let mut out := #[]
  for i in [0:mods.size] do
    unless trusted mods[i]! do continue
    for n in env.header.moduleData[i]!.constNames do
      if let some (.thmInfo _) := env.find? n then out := out.push n
  return out

/-- Is `m` a `<Proj>Returns` module (by name)? -/
def isReturnsModule (m : Name) : Bool :=
  m.toString.startsWith "SafeCompCert.Testing." && m.toString.endsWith "Returns"

/-- The theorems of the whole environment (every module and the current file; internal names
    skipped) whose type is literally a termination statement. -/
def returnsTheorems (env : Environment) : Array (Name × Bool × Array Expr) :=
  env.constants.fold (fun acc n ci => match ci with
    | .thmInfo t =>
      if n.isInternal then acc else
      match returnsKey? t.type with
      | some (any, key) => acc.push (n, any, key)
      | none => acc
    | _ => acc) #[]

/-- The theorems of the whole environment whose type is literally `CSem_fun_pre_reached …`. -/
def preReachedTheorems (env : Environment) : Array Name :=
  env.constants.fold (fun acc n ci => match ci with
    | .thmInfo t =>
      if !n.isInternal && (appOf? preReachedName 5 t.type).isSome then acc.push n else acc
    | _ => acc) #[]

/-- **Adoption guards** (pure part): every imported module named like a statement module
    (`isReturnsModule`) is trusted (`trusted`); every theorem of the environment of type literally
    `CSem_fun_returns[_any] …` outside the trusted modules is restated, with the same arguments,
    by a theorem of a trusted `<Proj>Returns` module (so no termination statement is silently
    left out of the check: a `<Proj>Returns` module missing from the configuration's trusted
    modules is reported). -/
def adoptionErrors (env : Environment) (trusted : Name → Bool) : Array String := Id.run do
  let mut errs := #[]
  for m in env.header.moduleNames do
    if isReturnsModule m && !trusted m then
      errs := errs.push s!"module {m} is named like a <Proj>Returns statement module but is not \
        trusted by this configuration (list it in trustedModules; a proof module must not end in \
        Returns)"
  let all := returnsTheorems env
  let isStmt : Name → Bool := fun n => match moduleOf env n with
    | some m => trusted m && isReturnsModule m
    | none => false
  let stmts := all.filter (isStmt ·.1)
  for (n, any, key) in all do
    if isStmt n then continue
    if (moduleOf env n).any trusted then continue  -- reported by `check` (role `other`)
    unless stmts.any (fun (_, a, k) => a == any && k == key) do
      errs := errs.push s!"{n} (module {(moduleOf env n).getD `«current file»}) states \
        {if any then "CSem_fun_returns_any" else "CSem_fun_returns"} outside the trusted \
        statements, and no theorem of a trusted <Proj>Returns module restates it with the same \
        arguments"
  return errs

/-- **Direct non-vacuity**: for each per-program statement `(n, [S, p, f, X, Pre])`, a theorem of
    the environment of type literally `CSem_fun_pre_reached S p f Pre` (same arguments), proved
    with the standard axioms only. -/
def preReachedErrors (keys : Array (Name × Array Expr)) : CoreM (Array String) := do
  -- no statement, no error: the candidates (a pass over every constant of the environment) are not computed
  if keys.isEmpty then return #[]
  let cands := preReachedTheorems (← getEnv)
  let mut errs := #[]
  for (n, key) in keys do
    let (w, dirty) ← AxiomCheck.cleanWitness cands fun ty => appOf? preReachedName 5 ty == some key
    if w.isNone then
      errs := errs.push s!"{n}: no theorem of type CSem_fun_pre_reached {key[0]!} {key[1]!} \
        {key[2]!} {key[4]!} (same arguments) proved with the standard axioms only \
        {if dirty.isEmpty then "" else s!"(candidates with other axioms: {dirty})"}"
  return errs

/-- Report a result. -/
def logResult (what : String) (r : Result) : CommandElabM Unit := do
  logInfo m!"Returns: {r.nStmts} {what} CSem_fun_returns statements checked ({r.nAny} any-client), \
    each paired with CSem_fun_safe / CSem_fun_safe_any (same S/program or library/function/Pre) \
    and, per program, a CSem_fun_pre_reached witness; no claim notion in another trusted constant \
    or in an argument (never a premise); adoption guards; {r.errs.size} violations."
  for e in r.errs do logError m!"RETURNS CHECK VIOLATION: {e}"

/-- The check on the trusted modules `trusted` (the `<Proj>Returns` modules among them by name),
    the vocabulary modules `CsemTCBReturns`, `CsemTCBReturnsAny` included if imported. -/
def checkTrusted (what : String) (trusted : Name → Bool) : CommandElabM Unit := do
  let env ← getEnv
  let tr := fun m => trusted m || vocabModules.contains m
  let unfold : Option Name → Bool := fun m => match m with | some m => tr m | none => false
  let r := check env unfold (trustedRoles env tr isReturnsModule) (trustedTheorems env tr)
  let pre ← liftCoreM (preReachedErrors r.keys)
  logResult what { r with errs := r.errs ++ pre ++ adoptionErrors env tr }

end SafeCompCert.Testing.ReturnsCheck
