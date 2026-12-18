/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import Lean
import SafeCompCert.CsemTCB
import SafeCompCert.Testing.ProvenanceCheck

/-!
# Any-client check for a library outside the CallDag family (not trusted)

The CallDag check `#any_client_check` (`tests/calldag/TcbProvenance.lean`) finds its modules by
the naming pattern `CD<Alg>AnyClient` / `CD<Alg>Csem` / `CD<Alg>.p`.  `anyClientCheck` is the same
check for one trusted any-client module whose fixed-program statements are spread over several
Csem statement modules (heatshrink: `HSAnyProvenance`):

* **shape** — *every* constant of the module is inspected, whatever its name: no `private`
  constant, no internal name (a component starting with `_`) except the compiler's code-generation
  auxiliaries of a `CLib` definition of the module (`<def>._cstage1`, `._closed…`, …); every other
  constant is either a theorem whose type is *literally* `CSem_fun_spec_holds_any S F "<f>" Pre
  Post` or `CSem_fun_safe_any S F "<f>" Pre` (no alias, no `∀` prefix) — the statements, selected
  by their type, not by their name — or a definition of type `CLib`; a constant whose type
  mentions `CSem_fun_spec_holds_any`/`CSem_fun_safe_any` without being a statement is rejected;
  at least one `CSem_fun_spec_holds_any`;
* **pairs** — for every `CSem_fun_spec_holds_any S F "<f>" Pre Post` a `CSem_fun_safe_any S F
  "<f>" Pre` with syntactically the same `S`, `F`, `"<f>"`, variable type and `Pre`, and
  conversely;
* **names** — `"<f>"` is a string literal, the name of a function entry of `F` (`F.funs` reduced
  to entries with literal names); the global variables of `F` reduce to entries with literal
  names distinct from the function names, and its internal globals (`CLib.internal`) to literal
  names of its variables;
* **Csem correspondence** — every any-client statement has syntactically the same `S`, `"<f>"`,
  variable type, `Pre` (and `Post`) as a `CSem_fun_spec_holds S p "<f>" Pre Post` (resp.
  `CSem_fun_safe S p "<f>" Pre`) theorem of one of the given Csem modules, stated on the given
  program `p`; and conversely (**completeness**) every such theorem of these modules, on `p`, has
  an any-client counterpart; a theorem of these modules that mentions `CSem_fun_spec_holds` /
  `CSem_fun_safe` without having literally one of the two shapes (e.g. a `∀` prefix) is
  reported, so that it cannot escape the completeness check;
* **covered original** — for every library `F` of the statements some theorem of a non-trusted
  module has the type `P p ∧ ContainsC p F` and depends only on the standard axioms
  (the library's own program is a covered client: `ContainsC` is satisfiable and the trusted
  library is the exporter's output), `P` the scope premise of the family of the statements;
* **one family** (track csd-r0, M11 step R0) — the statements are recognised with the heads of
  either family, `CsemTCB.CSem_fun_spec_holds_any`/`CSem_fun_safe_any` (premise `SafeCAccepted`)
  or `CsemTCBAnyWF.CSem_fun_spec_holds_any`/`CSem_fun_safe_any` (premise `SafeCAcceptedWF`), but
  the module uses one family only (a module that mixes them is reported); pairs are formed within
  the family, and the covered-original witness is over the premise of the family;
* **axioms** — every statement depends only on `ProvenanceCheck.standardAxioms`.

`compsCheck`: the composites of a library reduce to exactly the given literal tags, each with a
definition (`some`) — e.g. the anonymous struct tags of heatshrink, which depend on the
elaborator's counter.

Negative tests: `tests/heatshrink/any_client_negative.sh`, and for the `CsemTCBAnyWF` family
`tests/calldag/anywf_negative.sh`.

It reports a summary line `<label>: …` and one error per violation.

**Closure** (track csd-b7, M11 blocker B7): this module imports only Lean, `CsemTCB` and
`ProvenanceCheck` (no `SafeCAccept`, no `CsemTCBAny`, checked by
`tests/licence/check_closure.sh`); the heads of both families are raw names (`families`), checked by
`Testing/CheckerNamesGuard`.  Its behaviour does not depend on these imports: a name that is not a
constant of the instance's environment is matched by no statement and no witness.
-/

namespace SafeCompCert.Testing.AnyClientCheck

open Lean Elab Command Meta

/-- `c a₁ … aₖ` with `c = head` and exactly `k` arguments ↦ the arguments. -/
def appOf? (head : Name) (k : Nat) (e : Expr) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf head && e.getAppNumArgs == k then some e.getAppArgs else none

/-- The literal C names of a list of library entries (reduced by `whnf`), `proj` the name
    projection (`CFunDef.name`, `CGlobDef.name`). -/
partial def litNames (proj : Name) (F : Expr) : MetaM (Option (List String)) := do
  let F ← whnf F
  if F.isAppOfArity ``List.nil 1 then return some []
  if F.isAppOfArity ``List.cons 3 then
    match ← whnf (mkApp (mkConst proj) F.appFn!.appArg!) with
    | .lit (.strVal s) => return (← litNames proj F.appArg!).map (s :: ·)
    | _ => return none
  return none

/-- A list of string literals (reduced by `whnf`), e.g. `CLib.internal`. -/
partial def litStrings (L : Expr) : MetaM (Option (List String)) := do
  let L ← whnf L
  if L.isAppOfArity ``List.nil 1 then return some []
  if L.isAppOfArity ``List.cons 3 then
    match ← whnf L.appFn!.appArg! with
    | .lit (.strVal s) => return (← litStrings L.appArg!).map (s :: ·)
    | _ => return none
  return none

/-- The theorems of a module (all names, `private` ones included) with their types. -/
def moduleTheorems (env : Environment) (m : Name) : Array (Name × Expr) :=
  match env.header.moduleNames.findIdx? (· == m) with
  | none => #[]
  | some i => env.header.moduleData[i]!.constNames.filterMap fun n =>
      match env.find? n with
      | some (.thmInfo t) => some (n, t.type.consumeMData)
      | _ => none

/-- The last name components that Lean's compiler gives, one for one, to the auxiliary
    declarations it generates for a definition (boxed calling convention, compiler stages,
    structural unfolding, the unsafe recursive version, reduced arity), in alphabetical order. -/
def codegenSuffixes : List String :=
  ["_boxed", "_cstage1", "_cstage2", "_redArg", "_sunfold", "_unsafe_rec"]

/-- Code-generation auxiliaries of a definition `d` (last component), accepted in a trusted
    any-client module only below a `CLib` definition of the module: one of `codegenSuffixes`, or an
    extracted closed term (`_closed`, `_closed_<k>`, …: every component that begins with `_closed`). -/
def codegenAux (s : String) : Bool :=
  codegenSuffixes.contains s || s.startsWith "_closed"

-- the accepted set on the components met so far, and near misses
#guard ["_boxed", "_cstage1", "_cstage2", "_redArg", "_sunfold", "_unsafe_rec", "_closed",
  "_closed_1", "_closed_12"].all codegenAux
#guard !(["", "_box", "_cstage", "_cstage3", "_redarg", "_unfold", "_unsafe", "_close", "closed_1",
  "_private", "match_1", "proof_1", "eq_1", "_cstage1x"].any codegenAux)

/-- The any-client families `(premise, spec head, safe head)`: the family of `CsemTCBAny` and the
    family of `CsemTCBAnyWF`.  Raw names (single backtick) for both families: this
    module imports neither `CsemTCBAnyWF` (so that importing the checker does not make it trusted
    in an instance) nor `CsemTCBAny` (track csd-b7, M11 blocker B7).  The names are the same
    as the compile-time-resolved ones they replace; that every one of them names a definition of
    the expected module is checked by `Testing/CheckerNamesGuard` (built by `lake build Tests`). -/
def families : List (Name × Name × Name) :=
  [(`SafeCompCert.CsemTCB.SafeCAccepted, `SafeCompCert.CsemTCB.CSem_fun_spec_holds_any,
     `SafeCompCert.CsemTCB.CSem_fun_safe_any),
   (`SafeCompCert.CsemTCBAnyWF.SafeCAcceptedWF, `SafeCompCert.CsemTCBAnyWF.CSem_fun_spec_holds_any,
     `SafeCompCert.CsemTCBAnyWF.CSem_fun_safe_any)]

/-- A `CSem_fun_spec_holds_any` or `CSem_fun_safe_any` of either family occurs in `e`. -/
def mentionsAny (e : Expr) : Bool :=
  e.foldConsts false fun c b => b || families.any fun (_, sp, sf) => c == sp || c == sf

/-- The candidate covered-original witnesses of `anyClientCheck`: the theorems of type `P _ ∧ _` (`P`
    the premise of a family of `families`) of the modules neither stopped (`stop`) nor trusted, in
    the order of the modules and of their constants, with their types without outer metadata.  (The
    theorems of the right shape of each module are collected first and `trusted` is asked only for
    the modules that have some, so that a costly `trusted` of an instance is evaluated on a few
    modules, not on every module: track witness-perf, journal M11.) -/
def coveredOriginalCandidates (env : Environment) (trusted stop : Name → Bool) :
    Array (Name × Expr) := Id.run do
  let mods := env.header.moduleNames
  let mut witnesses : Array (Name × Expr) := #[]
  for i in [0:mods.size] do
    if stop mods[i]! then continue
    let mut found : Array (Name × Expr) := #[]
    for n in env.header.moduleData[i]!.constNames do
      if let some (.thmInfo t) := env.find? n then
        let ty := t.type.consumeMData
        if ty.isAppOfArity ``And 2 && families.any (fun (prem, _) =>
            ty.appFn!.appArg!.consumeMData.isAppOfArity prem 1) then
          found := found.push (n, ty)
    if found.isEmpty || trusted mods[i]! then continue
    witnesses := witnesses ++ found
  return witnesses

/-- **The any-client check** of the trusted module `anyMod` against the Csem statement modules
    `csemMods` of the program `prog`; `trusted`/`stop` decide which modules may not hold the
    coverage witness; `inst` maps the type of each statement (of `anyMod` and of `csemMods`) to the
    statement checked (default: itself; `PreReachedCheck.check`). -/
def anyClientCheck (label : String) (trusted stop : Name → Bool) (anyMod : Name)
    (csemMods : List Name) (prog : Name) (inst : Expr → Expr := id)
    (witnesses? : Option (Array (Name × Expr)) := none) : CommandElabM Unit := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut errs : Array String := #[]
  let some ai := mods.findIdx? (· == anyMod)
    | logError m!"ANY-CLIENT CHECK VIOLATION: {anyMod} is not imported"; return
  for c in csemMods do
    unless mods.contains c do errs := errs.push s!"{c} is not imported"
  let pC := mkConst prog
  -- shape
  -- statements: name, premise of the family, arguments
  let mut specs : Array (Name × Name × Array Expr) := #[]
  let mut safes : Array (Name × Name × Array Expr) := #[]
  let isLibDef (d : Name) : Bool :=
    match env.find? d with
    | some (.defnInfo di) => di.type.consumeMData.isConstOf ``SafeCompCert.CsemTCB.CLib &&
        env.header.moduleData[ai]!.constNames.contains d
    | _ => false
  for n in env.header.moduleData[ai]!.constNames do
    if isPrivateName n then
      errs := errs.push s!"{n} (trusted any-client file): private constants are not allowed"
      continue
    if n.isInternal then
      let ok := match n with
        | .str pre last => codegenAux last && !pre.isInternal && isLibDef pre
        | _ => false
      unless ok do
        errs := errs.push s!"{n} (trusted any-client file): internal names are not allowed \
          (only the code-generation auxiliaries of a CLib definition)"
      continue
    match env.find? n with
    | some (.thmInfo t) =>
      let ty := inst t.type.consumeMData
      let spec? := families.findSome? fun (prem, sp, _) => (appOf? sp 6 ty).map (prem, ·)
      let safe? := families.findSome? fun (prem, _, sf) => (appOf? sf 5 ty).map (prem, ·)
      if let some (prem, a) := spec? then
        specs := specs.push (n, prem, a)
      else if let some (prem, a) := safe? then
        safes := safes.push (n, prem, a)
      else
        errs := errs.push s!"{n} (trusted any-client file): the type is not literally \
          CSem_fun_spec_holds_any S F \"<f>\" Pre Post or CSem_fun_safe_any S F \"<f>\" Pre"
    | some (.defnInfo d) =>
      unless d.type.consumeMData.isConstOf ``SafeCompCert.CsemTCB.CLib do
        errs := errs.push s!"{n} (trusted any-client file): definitions must have type CLib"
    | _ => errs := errs.push s!"{n} (trusted any-client file): only CLib definitions and \
        theorems are allowed"
  -- every constant whose type mentions the any-client forms is a statement
  for n in env.header.moduleData[ai]!.constNames do
    if let some ci := env.find? n then
      if mentionsAny ci.type && !(specs.any (·.1 == n) || safes.any (·.1 == n)) then
        errs := errs.push s!"{n} (trusted any-client file): its type mentions \
          CSem_fun_spec_holds_any / CSem_fun_safe_any but it is not a statement"
  if specs.isEmpty then errs := errs.push s!"{anyMod} has no theorem of type CSem_fun_spec_holds_any"
  -- one family per module
  let prems : List Name := (families.map (·.1)).filter fun prem =>
    specs.any (·.2.1 == prem) || safes.any (·.2.1 == prem)
  if prems.length > 1 then
    errs := errs.push s!"{anyMod} mixes the any-client statements of several scope premises \
      {prems} (a trusted any-client module uses the heads of one family)"
  -- pairs (within a family)
  let mut nPairs : Nat := 0
  for (n, prem, sa) in specs do
    if safes.any (fun (_, fp, fa) => fp == prem && fa == sa.extract 0 5) then nPairs := nPairs + 1
    else errs := errs.push s!"{n}: no CSem_fun_safe_any theorem with the same \
      S/library/function/precondition"
  for (n, prem, fa) in safes do
    unless specs.any (fun (_, sp, sa) => sp == prem && fa == sa.extract 0 5) do
      errs := errs.push s!"{n}: no CSem_fun_spec_holds_any theorem with the same \
        S/library/function/precondition"
  -- names and library variables
  let stmts := (specs ++ safes).map fun (n, _, a) => (n, a)
  -- the libraries, each with the premises of the families of its statements
  let mut libs : Array Expr := #[]
  let mut libPrems : Array (Expr × Name) := #[]
  for (_, prem, a) in specs ++ safes do
    unless libs.contains a[1]! do libs := libs.push a[1]!
    unless libPrems.contains (a[1]!, prem) do libPrems := libPrems.push (a[1]!, prem)
  for (n, a) in stmts do
    let ok ← liftTermElabM do
      let some ns ← litNames ``SafeCompCert.CsemTCB.CFunDef.name
          (mkApp (mkConst ``SafeCompCert.CsemTCB.CLib.funs) a[1]!) | return false
      match ← whnf a[2]! with
      | .lit (.strVal f) => return ns.contains f
      | _ => return false
    unless ok do
      errs := errs.push s!"{n}: the function name is not a literal name of an entry of the library"
  let mut nVars : Nat := 0
  for F in libs do
    let res ← liftTermElabM do
      let some vs ← litNames ``SafeCompCert.CsemTCB.CGlobDef.name
          (mkApp (mkConst ``SafeCompCert.CsemTCB.CLib.vars) F) | return none
      let some fs ← litNames ``SafeCompCert.CsemTCB.CFunDef.name
          (mkApp (mkConst ``SafeCompCert.CsemTCB.CLib.funs) F) | return none
      let some is ← litStrings (mkApp (mkConst ``SafeCompCert.CsemTCB.CLib.internal) F)
        | return none
      return if vs.all (fun v => !fs.contains v) && is.all vs.contains then some vs.length
        else none
    match res with
    | some k => nVars := nVars + k
    | none => errs := errs.push s!"the global variables of the library {F} do not reduce to \
        entries with literal names distinct from the library's function names, or its internal \
        globals (`CLib.internal`) are not literal names of its variables"
  -- Csem correspondence and completeness (statements on `prog` only)
  let ctyped := (csemMods.toArray.flatMap (moduleTheorems env)).map fun (n, ty) => (n, inst ty)
  for (n, ty) in ctyped do
    let mentions := ty.foldConsts false fun c b => b || c == ``SafeCompCert.CsemTCB.CSem_fun_spec_holds ||
      c == ``SafeCompCert.CsemTCB.CSem_fun_safe
    if mentions && (appOf? ``SafeCompCert.CsemTCB.CSem_fun_spec_holds 6 ty).isNone &&
        (appOf? ``SafeCompCert.CsemTCB.CSem_fun_safe 5 ty).isNone then
      errs := errs.push s!"{n} (Csem module): mentions CSem_fun_spec_holds / CSem_fun_safe \
        without having literally the shape CSem_fun_spec_holds S p \"<f>\" Pre Post or \
        CSem_fun_safe S p \"<f>\" Pre"
  let cspecs := ctyped.filterMap fun (n, ty) =>
    (appOf? ``SafeCompCert.CsemTCB.CSem_fun_spec_holds 6 ty).bind fun a =>
      if a[1]! == pC then some (n, a) else none
  let csafes := ctyped.filterMap fun (n, ty) =>
    (appOf? ``SafeCompCert.CsemTCB.CSem_fun_safe 5 ty).bind fun a =>
      if a[1]! == pC then some (n, a) else none
  let specMatch (y x : Array Expr) : Bool :=
    y[0]! == x[0]! && y[2]! == x[2]! && y[3]! == x[3]! && y[4]! == x[4]! && y[5]! == x[5]!
  let safeMatch (y x : Array Expr) : Bool :=
    y[0]! == x[0]! && y[2]! == x[2]! && y[3]! == x[3]! && y[4]! == x[4]!
  for (n, _, y) in specs do
    unless cspecs.any (fun (_, x) => specMatch y x) do
      errs := errs.push s!"{n}: no CSem_fun_spec_holds theorem on {prog} in {csemMods} with the \
        same S/function/variables/Pre/Post"
  for (n, _, y) in safes do
    unless csafes.any (fun (_, x) => safeMatch y x) do
      errs := errs.push s!"{n}: no CSem_fun_safe theorem on {prog} in {csemMods} with the same \
        S/function/variables/Pre"
  let mut nCsem : Nat := 0
  for (n, x) in cspecs do
    if specs.any (fun (_, _, y) => specMatch y x) then nCsem := nCsem + 1
    else errs := errs.push s!"{n}: no CSem_fun_spec_holds_any counterpart in {anyMod}"
  for (n, x) in csafes do
    if safes.any (fun (_, _, y) => safeMatch y x) then nCsem := nCsem + 1
    else errs := errs.push s!"{n}: no CSem_fun_safe_any counterpart in {anyMod}"
  -- covered original (`witnesses?`: `coveredOriginalCandidates env trusted stop`, when the caller
  -- computed it: `anyClientChecks`)
  let witnesses : Array (Name × Expr) := match witnesses? with
    | some ws => ws
    | none => coveredOriginalCandidates env trusted stop
  let mut nCovered : Nat := 0
  for (F, prem) in libPrems do
    let want := mkApp2 (mkConst ``And)
      (mkApp (mkConst prem) pC)
      (mkApp2 (mkConst ``SafeCompCert.CsemTCB.ContainsC) pC F)
    -- a matching witness with standard axioms only (`AxiomCheck`: collectAxioms and a traversal of
    -- the constant bodies, one shared traversal)
    match ← liftCoreM (SafeCompCert.Testing.AxiomCheck.cleanWitness (witnesses.map (·.1))
        (· == want)) with
    | (some _, _) => nCovered := nCovered + 1
    | (none, dirty) => errs := errs.push s!"no theorem (in a non-trusted module, standard axioms \
      only) of type {prem.getString!} {prog} ∧ ContainsC {prog} {F}: the library's own program must \
      be a covered client{SafeCompCert.Testing.AxiomCheck.dirtyMsg dirty}"
  -- axioms
  for (n, bad) in ← liftCoreM (SafeCompCert.Testing.AxiomCheck.nonStandardAxiomsBatch
      (stmts.map (·.1))) do
    unless bad.isEmpty do
      errs := errs.push s!"{n} depends on non-standard axioms {bad}"
  logInfo m!"{label}: {anyMod}: premise {prems.map (·.getString!)}, {specs.size} \
    CSem_fun_spec_holds_any statements, each with a \
    CSem_fun_safe_any companion ({nPairs} paired), {safes.size} CSem_fun_safe_any statements, \
    {libs.size} libraries ({nCovered} covered by {prog}), {nVars} library global variables, \
    {nCsem} Csem spec/safe theorems on {prog} ({csemMods.length} modules) matched by an \
    any-client counterpart, axioms of the {stmts.size} theorems standard."
  for e in errs do logError m!"ANY-CLIENT CHECK VIOLATION: {e}"

/-- `anyClientCheck label trusted stop anyMod csemMods prog inst` for each `(anyMod, csemMods, prog)`
    of `items`, in this order (the same checks and messages), the candidate covered-original witnesses
    (`coveredOriginalCandidates`, a pass over every constant of the environment) computed once for
    all: they depend only on the environment, `trusted` and `stop`, the same for every item, and
    `anyClientCheck` changes no environment (track compile-perf/checks: `CDProvenance` checks 25
    any-client modules). -/
def anyClientChecks (label : String) (trusted stop : Name → Bool)
    (items : List (Name × List Name × Name)) (inst : Expr → Expr := id) : CommandElabM Unit := do
  let ws := coveredOriginalCandidates (← getEnv) trusted stop
  for (anyMod, csemMods, prog) in items do
    anyClientCheck label trusted stop anyMod csemMods prog inst (some ws)

/-- The composites of the library `lib` (a constant of type `CLib`) reduce to exactly the tags
    `want`, in this order, each with a definition. -/
def compsCheck (label : String) (lib : Name) (want : List String) : CommandElabM Unit := do
  let res ← liftTermElabM do
    let compT := mkApp (mkConst ``Option [0]) (mkConst ``CompCert.Composite)
    let rec go (e : Expr) (fuel : Nat) : MetaM (Option (List (String × Bool))) := do
      match fuel with
      | 0 => return none
      | fuel + 1 =>
        let e ← whnf e
        if e.isAppOfArity ``List.nil 1 then return some []
        if e.isAppOfArity ``List.cons 3 then
          let hd := e.appFn!.appArg!
          let n ← whnf (mkApp3 (mkConst ``Prod.fst [0, 0]) (mkConst ``String) compT hd)
          let c ← withTransparency .all <| whnf
            (mkApp3 (mkConst ``Prod.snd [0, 0]) (mkConst ``String) compT hd)
          match n with
          | .lit (.strVal s) =>
            return (← go e.appArg! fuel).map ((s, c.isAppOfArity ``Option.some 2) :: ·)
          | _ => return none
        return none
    -- Lean v4.35: `whnf` of `PTree.get` at a name-based identifier (a level per bit, over 100
    -- bits for a long tag) recurses deeper than the default `maxRecDepth` 512
    withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 8192 }) <|
      go (mkApp (mkConst ``SafeCompCert.CsemTCB.CLib.comps) (mkConst lib)) 1000
  match res with
  | some l =>
    if l.map (·.1) == want && l.all (·.2) then
      logInfo m!"{label}: the composites of {lib} are {want}, all defined."
    else
      logError m!"ANY-CLIENT CHECK VIOLATION: the composites of {lib} are {l} (tag, defined), \
        expected {want}, all defined"
  | none => logError m!"ANY-CLIENT CHECK VIOLATION: the composites of {lib} do not reduce to a \
      list of literal tags"

/-- The composites of the library `lib` (a constant of type `CLib`), reduced as `compsCheckDefined`
    does: each tag with `true` if its definition reduces to `some _`, `false` if to `none`; `none` if
    they do not reduce to such a list. -/
def compsDefinedOf (lib : Name) : MetaM (Option (List (String × Bool))) := do
  let compT := mkApp (mkConst ``Option [0]) (mkConst ``CompCert.Composite)
  let rec go (e : Expr) (fuel : Nat) : MetaM (Option (List (String × Bool))) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      let e ← whnf e
      if e.isAppOfArity ``List.nil 1 then return some []
      if e.isAppOfArity ``List.cons 3 then
        let hd := e.appFn!.appArg!
        let n ← whnf (mkApp3 (mkConst ``Prod.fst [0, 0]) (mkConst ``String) compT hd)
        let c ← withTransparency .all <| whnf
          (mkApp3 (mkConst ``Prod.snd [0, 0]) (mkConst ``String) compT hd)
        let def? : Option Bool :=
          if c.isAppOfArity ``Option.some 2 then some true
          else if c.isAppOfArity ``Option.none 1 then some false
          else none
        match n, def? with
        | .lit (.strVal s), some d => return (← go e.appArg! fuel).map ((s, d) :: ·)
        | _, _ => return none
      return none
  -- Lean v4.35: `whnf` of `PTree.get` at a name-based identifier (a level per bit, over 100
  -- bits for a long tag) recurses deeper than the default `maxRecDepth` 512
  withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 8192 }) <|
    go (mkApp (mkConst ``SafeCompCert.CsemTCB.CLib.comps) (mkConst lib)) 1000

/-- The messages of `compsCheckDefined label lib want` for the result `res` of `compsDefinedOf lib`. -/
def compsDefinedLog (label : String) (lib : Name) (want : List (String × Bool))
    (res : Option (List (String × Bool))) : CommandElabM Unit := do
  match res with
  | some l =>
    if l == want then
      logInfo m!"{label}: the composites of {lib} are {want} (tag, defined)."
    else
      logError m!"ANY-CLIENT CHECK VIOLATION: the composites of {lib} are {l} (tag, defined), \
        expected {want}"
  | none => logError m!"ANY-CLIENT CHECK VIOLATION: the composites of {lib} do not reduce to a \
      list of literal tags with a definition or none"

/-- The composites of the library `lib` (a constant of type `CLib`) reduce to exactly the tags of
    `want`, in this order, each defined iff its flag is `true` (`compsCheck` with entries
    `(t, none)` allowed: a tag the library mentions through a pointer without defining it). -/
def compsCheckDefined (label : String) (lib : Name) (want : List (String × Bool)) :
    CommandElabM Unit := do
  compsDefinedLog label lib want (← liftTermElabM (compsDefinedOf lib))

/-- `compsCheckDefined label lib want` for each `(label, lib, want)` of `items`, in this order: the
    same reductions and the same messages (logged after all the reductions, in the same order), the
    reductions in one `MetaM` run, so that `whnf`'s cache is shared (track compile-perf/checks: the
    libraries of an instance are usually built from the same `compsOf p tags`, whose entries were
    reduced again for each library).  The cache holds only closed terms without metavariables (keyed
    with the transparency setting), within one command (the same environment and options), so a hit
    is the `whnf` result of the same term; each reduction has its own heartbeat budget
    (`withCurrHeartbeats`, as the separate `liftTermElabM` of `compsCheckDefined` gives it). -/
def compsCheckDefinedAll (items : List (String × Name × List (String × Bool))) :
    CommandElabM Unit := do
  let res ← liftTermElabM <| items.mapM fun (_, lib, _) => withCurrHeartbeats (compsDefinedOf lib)
  for ((label, lib, want), r) in items.zip res do
    compsDefinedLog label lib want r

end SafeCompCert.Testing.AnyClientCheck
