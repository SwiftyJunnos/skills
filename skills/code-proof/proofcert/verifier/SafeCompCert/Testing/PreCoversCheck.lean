/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import Lean
import SafeCompCert.CsemTCBPreCover
import SafeCompCert.Testing.PreReachedCheck

/-!
# Enforced domain coverage of the trusted per-function statements (checker)

Not trusted (a meta-level check, like `Testing.PreReachedCheck`).  Used by
`tests/calldag/TcbProvenance.lean` (`#pre_covers_check`, run by `tests/calldag/check_tcb.sh`) and
by its negative test `tests/calldag/pre_covers_negative.lean`.

`check` requires, for every trusted statement `CSem_fun_spec_holds S p "<f>" Pre Post` or
`CSem_fun_safe S p "<f>" Pre` of a module `CD<Alg>Csem` (given by the caller, with `<Alg>`), a
**coverage witness**: a theorem among the candidates (the caller passes the theorems of the
non-trusted modules) whose type is *literally* `PreCovers p "<f>" Pre D abs`
(`CsemTCBPreCover`) such that

* `p`, the name, the variable type and `Pre` are *syntactically* those of the statement (`Expr`
  equality; `S` plays no role in coverage);
* `D` and `abs` are **constants declared in the trusted module `CD<Alg>Dom`** of the same program
  (a reader reads them there; `#tcb_provenance` checks what they mention, `check_tcb.sh` that the
  module holds definitions only), not lambdas or applications written in the proof module;
* `D` and `abs` are **memory-free**: no constant reachable from their types and definitions
  (through every module except Lean's core) is `CompCert.Mem` — so `D` cannot be stated through
  the precondition (`D d := ∃ m args x, Pre m args x ∧ abs x = d` would make `exact` trivial) or
  through any memory predicate: it is plain mathematics;
* the proof uses only `propext`, `Classical.choice`, `Quot.sound` (`AxiomCheck.nonStandardAxioms`:
  `collectAxioms` and an independent traversal of the constant bodies).
-/

open Lean Meta Elab Command

namespace SafeCompCert.Testing.PreCoversCheck

open SafeCompCert.Testing.PreReachedCheck (appOf? stmtKey? allowedAxioms shapeMsg moduleOf)

/-- The key `[p, f, X, α, Pre, D, abs]` of a witness `PreCovers p f Pre D abs`. -/
def witnessKey? (ty : Expr) : Option (Array Expr) :=
  appOf? ``SafeCompCert.CsemTCB.PreCovers 7 ty

/-- Lean's core: not traversed by the memory-freedom check. -/
def coreModule (m : Name) : Bool :=
  m.getRoot == `Init || m.getRoot == `Std || m.getRoot == `Lean

/-- Does the closure of `c` (types, and values of definitions; constructors of inductive types)
    reach `CompCert.Mem`?  Returns the path's last constant mentioning it, if so. -/
def reachesMem (env : Environment) (c : Name) : Option Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[c]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    if let some m := moduleOf env n then
      if coreModule m then continue
    let es : Array Expr := match ci with
      | .defnInfo d => #[ci.type, d.value]
      | .inductInfo _ => #[ci.type]
      | _ => #[ci.type]
    let extra : Array Name := match ci with
      | .inductInfo i => i.ctors.toArray
      | _ => #[]
    for e in es do
      for u in e.getUsedConstants do
        if u == ``CompCert.Mem then return some n
        unless seen.contains u do stack := stack.push u
    for u in extra do
      unless seen.contains u do stack := stack.push u
  return none

/-- The outcome of `check`. -/
structure Result where
  errs : Array String := #[]
  nStmts : Nat := 0
  used : Array Name := #[]
  /-- `(function, domain, abstraction, witness)` of each used witness, for the report. -/
  triples : Array String := #[]

/-- The trusted domain module of the program `<alg>`: `SafeCompCert.Testing.CD<Alg>Dom`. -/
def domModule (alg : String) : Name := s!"SafeCompCert.Testing.CD{alg}Dom".toName

/-- The rule of `#pre_covers_check`: the domain and abstraction of a statement of `<alg>` are
    declared in `CD<Alg>Dom` (`m` is the declaring module, `none` for the current file). -/
def inDomModule (alg : String) (m : Option Name) : Bool := m == some (domModule alg)

/-- Why the witness `w` with key `k` is not acceptable for a statement of program `<alg>`
    (`none`: acceptable); `domOk` decides where `D` and `abs` may be declared (`inDomModule`;
    the negative test relaxes it to exercise the other conditions). -/
def witnessProblem (domOk : String → Option Name → Bool) (alg : String) (w : Name)
    (k : Array Expr) (axs : Std.HashMap Name (List Name) := {})
    (domName : String → Name := domModule) : CoreM (Option String) := do
  let env ← getEnv
  let domMod := domName alg
  let α := k[3]!.consumeMData
  if α.isConstOf ``Unit || α.getAppFn.isConstOf ``PUnit then
    return some s!"its domain is a predicate on {α}: a domain must describe the inputs (a \
      `Unit` domain says only that the precondition is satisfiable)"
  for (what, e) in [("domain", k[5]!), ("abstraction", k[6]!)] do
    let some c := (e.consumeMData).constName?
      | return some s!"its {what} {e} is not a constant (it must be a definition of {domMod})"
    unless domOk alg (moduleOf env c) do
      return some s!"its {what} {c} is not declared in the trusted module {domMod}"
    if let some n := reachesMem env c then
      return some s!"its {what} {c} mentions memories (CompCert.Mem, through {n}): a domain is \
        plain mathematics, not stated through the precondition or a memory predicate"
  let bad ← match axs.get? w with
    | some b => pure b
    | none => AxiomCheck.nonStandardAxioms w
  unless bad.isEmpty do
    return some s!"its proof depends on non-standard axioms {bad}"
  return none

/-- Check every statement of `stmts` (theorem names with the `<Alg>` of their program; other
    shapes are reported) against the witness candidates `cands` (theorem names); `inst` as in
    `PreReachedCheck.check`. -/
def check (stmts : Array (Name × String)) (cands : Array Name)
    (domOk : String → Option Name → Bool := inDomModule)
    (domName : String → Name := domModule) (inst : Expr → Expr := id) : CoreM Result := do
  let env ← getEnv
  let mut ws : Array (Name × Array Expr) := #[]
  for n in cands do
    if let some (.thmInfo t) := env.find? n then
      if let some k := witnessKey? t.type then ws := ws.push (n, k)
  -- the axioms of every candidate witness, in one shared traversal (`AxiomCheck`)
  let axs : Std.HashMap Name (List Name) :=
    Std.HashMap.ofList (← AxiomCheck.nonStandardAxiomsBatch (ws.map (·.1))).toList
  let mut r : Result := {}
  for (n, alg) in stmts do
    let some ci := env.find? n
      | r := { r with errs := r.errs.push s!"statement {n} not found" }
    let some key := stmtKey? (inst ci.type)
      | r := { r with errs := r.errs.push (shapeMsg n) }
    r := { r with nStmts := r.nStmts + 1 }
    let matching := ws.filter fun (_, k) =>
      k[0]! == key[1]! && k[1]! == key[2]! && k[2]! == key[3]! && k[4]! == key[4]!
    if matching.isEmpty then
      r := { r with errs := r.errs.push s!"{n}: no theorem (in a non-trusted module) of type \
        PreCovers {key[1]!} {key[2]!} {key[4]!} D abs (the precondition accepts exactly a \
        domain D; convention: <fn>_pre_covers in CD{alg}PreCover, D and abs in {domName alg})" }
      continue
    let mut ok : Option Name := none
    let mut firstErr : String := ""
    for (w, k) in matching do
      match ← witnessProblem domOk alg w k axs domName with
      | none => ok := some w; break
      | some e => if firstErr.isEmpty then firstErr := s!"{n}: its coverage witness {w}: {e}"
    match ok with
    | some w =>
      unless r.used.contains w do
        let k := (matching.find? (·.1 == w)).get!.2
        r := { r with used := r.used.push w,
                      triples := r.triples.push s!"{key[2]!}: D = {k[5]!}, abs = {k[6]!} ({w})" }
    | none => r := { r with errs := r.errs.push firstErr }
  return r

/-- Run `check` and report: one summary line, one error per violation (`PRE-COVERS CHECK
    VIOLATION`). -/
def report (what : String) (stmts : Array (Name × String)) (cands : Array Name)
    (domOk : String → Option Name → Bool := inDomModule)
    (domName : String → Name := domModule) (inst : Expr → Expr := id) : CommandElabM Unit := do
  let r ← liftCoreM (check stmts cands domOk domName inst)
  logInfo m!"PreCovers: {r.nStmts} {what} statements checked for a coverage witness PreCovers \
    (same p/function/Pre, domain and abstraction memory-free definitions of the trusted domain \
    module (CD<Alg>Dom; given by the caller), standard \
    axioms only); {r.used.size} witness theorems used, {r.errs.size} violations."
  for t in r.triples do logInfo m!"PreCovers witness: {t}"
  for e in r.errs do logError m!"PRE-COVERS CHECK VIOLATION: {e}"

end SafeCompCert.Testing.PreCoversCheck
