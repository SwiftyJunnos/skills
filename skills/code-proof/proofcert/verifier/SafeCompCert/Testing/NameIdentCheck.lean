/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import Lean
import SafeCompCert.NameIdentFacts
import SafeCompCert.Testing.AxiomCheck
import SafeCompCert.Testing.ProgModuleCheck

/-!
# Checks on name-based identifiers (used by `tests/calldag/TcbProvenance.lean`)

Not trusted.  Two checks on elaborated constants, for the trusted by-name statements
(`CsemTCB.CSem_fun_spec_holds S p "<f>"`, library entries `⟨"<f>", …⟩`, `compsOf p ["<tag>"]`),
which designate a function or a composite tag through `NameIdent.ofString`
(`docs/calldag/NAMEIDS_JOURNAL.md`):

* `namesCanonicalErrors env mods`: for every program namespace `M` of `mods`, the theorem
  `NameIdent.Canonical MSrc.names` (literally this type) is declared as `M.names_canonical` (the
  generated SCM module `M`, `tools/scm-extract.sh --name-ids`) or as `MNames.names_canonical` (the
  module `MNames` that `tools/csem-extract.sh --prog-module --name-ids` writes, track
  csd-b8; accepted since track csd-b7): the exporter's identifiers are the encoding that the trusted
  statements use.  At least one of the two must exist; each one that exists is checked (a theorem,
  of exactly this type; `MNames.names_canonical` declared in the module `MNames`, as
  `ProgModuleCheck.namesModuleErrors` requires); and the table `MSrc.names` of the type is declared
  in the module `MSrc` (`ProgModuleCheck.declModule`; not in the module running the check nor in
  another one: review csd-b8-review1 S1, closed by track csd-b7);
  `namesCanonicalAxiomErrors mods`: the theorems that exist depend only on the standard axioms
  (`AxiomCheck`; a `names_canonical` proved by `sorry` is rejected).  Command:
  `#names_canonical_check_mods M₁ M₂ …` (both).
* `strLits e`: the string literals of an expression.  `NameIdent.ofString` reads characters
  (`Char.toNat`, then `% 256` for escaped bytes), which is the exporter's byte encoding — and
  injective — only on ASCII; CompCert's identifiers are ASCII (`A-Z a-z 0-9 _ $`, its lexer has
  no universal character names), so a non-ASCII name in a trusted statement could not designate
  any C function.  `TcbProvenance` requires every string literal of a trusted constant to be
  ASCII.  Command (for tests): `#ascii_strings_check_consts c₁ c₂ …`.
-/

open Lean Elab Command

namespace SafeCompCert.Testing.NameIdentCheck

/-- The places of the canonical-names theorem of the program namespace `m`: the generated SCM
    module `m` (`m.names_canonical`, no module requirement, as before track csd-b7) and the
    module `mNames` (`mNames.names_canonical`, declared in the module `mNames`). -/
def namesCanonicalTheorems (m : Name) : List (Name × Option Name) :=
  [(m ++ `names_canonical, none),
   (ProgModuleCheck.suffixed m "Names" ++ `names_canonical, some (ProgModuleCheck.suffixed m "Names"))]

/-- The errors of the `names_canonical` check for the programs `mods`
(namespaces such as `SafeCompCert.Testing.HS`; their `Src` module is `<M>Src`). -/
def namesCanonicalErrors (env : Environment) (mods : List Name) : Array String := Id.run do
  let mut errs := #[]
  for m in mods do
    let want := mkApp (mkConst ``SafeCompCert.NameIdent.Canonical)
      (mkConst ((m.toString ++ "Src").toName ++ `names))
    let thms := namesCanonicalTheorems m
    if thms.all (fun (thm, _) => !env.contains thm) then
      errs := errs.push s!"{m ++ `names_canonical} is missing (extract {m} with --name-ids), and so \
        is {ProgModuleCheck.suffixed m "Names" ++ `names_canonical} (tools/csem-extract.sh \
        --prog-module --name-ids)"
      continue
    for (thm, mod?) in thms do
      match env.find? thm with
      | some (.thmInfo t) =>
        unless t.type.consumeMData == want do
          errs := errs.push s!"{thm} has type {t.type}, not NameIdent.Canonical {m}Src.names"
        if let some mod := mod? then
          unless ProgModuleCheck.declModule env thm == some mod do
            errs := errs.push s!"{thm} is declared in {ProgModuleCheck.whereDeclared env thm}, not in \
              the module {mod}"
      | some _ => errs := errs.push s!"{thm} is not a theorem"
      | none => pure ()
    -- the table of the statement is the exporter's, declared in its module `MSrc`
    let src := (m.toString ++ "Src").toName
    let tbl := src ++ `names
    if !env.contains tbl then
      errs := errs.push s!"{tbl} is missing"
    else unless ProgModuleCheck.declModule env tbl == some src do
      errs := errs.push s!"{tbl} is declared in {ProgModuleCheck.whereDeclared env tbl}, not in the \
        module {src}"
  return errs

/-- The `names_canonical` theorems of `mods` (either place) that exist but depend on non-standard
    axioms. -/
def namesCanonicalAxiomErrors (mods : List Name) : CoreM (Array String) := do
  let mut errs := #[]
  for m in mods do
    for (thm, _) in namesCanonicalTheorems m do
      unless (← getEnv).contains thm do continue
      let bad ← AxiomCheck.nonStandardAxioms thm
      unless bad.isEmpty do errs := errs.push s!"{thm} depends on non-standard axioms {bad}"
  return errs

/-- The whole check on the programs `mods`: the number of programs with no violation, and every
    violation (`namesCanonicalErrors` then `namesCanonicalAxiomErrors`, in this order).  The count is per
    program (review csd-b7-review1 N2: a program may have several violations, e.g. both places and the
    table, so `mods.length - errs.size` undercounts). -/
def namesCanonicalReport (mods : List Name) : CoreM (Nat × Array String) := do
  let env ← getEnv
  let mut nOk := 0
  for m in mods do
    if (namesCanonicalErrors env [m]).isEmpty && (← namesCanonicalAxiomErrors [m]).isEmpty then
      nOk := nOk + 1
  return (nOk, namesCanonicalErrors env mods ++ (← namesCanonicalAxiomErrors mods))

/-- `#names_canonical_check_mods M₁ M₂ …`: `namesCanonicalErrors` and
    `namesCanonicalAxiomErrors` on these modules. -/
elab "#names_canonical_check_mods" ms:(ppSpace ident)* : command => do
  let mods := ms.toList.map (·.getId)
  let (nOk, errs) ← liftCoreM (namesCanonicalReport mods)
  logInfo m!"NamesCanonical: {nOk} of {mods.length} programs have \
    names_canonical ({", ".intercalate (mods.map toString)})."
  for e in errs do logError m!"NAMES CANONICAL VIOLATION: {e}"

/-- The string literals of an expression. -/
partial def strLits (e : Expr) (acc : Array String := #[]) : Array String :=
  match e with
  | .lit (.strVal s) => acc.push s
  | .app f a => strLits a (strLits f acc)
  | .lam _ t b _ | .forallE _ t b _ => strLits b (strLits t acc)
  | .letE _ t v b _ => strLits b (strLits v (strLits t acc))
  | .mdata _ b => strLits b acc
  | .proj _ _ b => strLits b acc
  | _ => acc

/-- Is the string ASCII? -/
def isAscii (s : String) : Bool := s.toList.all (·.toNat < 128)

/-- The non-ASCII string literals of the type, and for a definition the value, of `ci`. -/
def nonAsciiLits (ci : ConstantInfo) : Array String :=
  let es := match ci with
    | .defnInfo d => #[ci.type, d.value]
    | _ => #[ci.type]
  (es.foldl (fun acc e => strLits e acc) #[]).filter (!isAscii ·)

/-- `#ascii_strings_check_consts c₁ c₂ …`: the string literals of these constants are ASCII. -/
elab "#ascii_strings_check_consts" cs:(ppSpace ident)* : command => do
  let env ← getEnv
  for c in cs do
    let some ci := env.find? c.getId | logError m!"unknown constant {c.getId}"; continue
    for s in nonAsciiLits ci do
      logError m!"NON-ASCII NAME VIOLATION: {c.getId} contains the string literal {repr s}"

/-- The non-ASCII string literals of the constants of the modules `mods` (types, and values of
definitions): `(constant, literal)`. -/
def nonAsciiInModules (env : Environment) (mods : List Name) : Array (Name × String) := Id.run do
  let mut out := #[]
  let names := env.header.moduleNames
  for i in [0:names.size] do
    unless mods.contains names[i]! do continue
    for n in env.header.moduleData[i]!.constNames do
      if let some ci := env.find? n then
        for s in nonAsciiLits ci do out := out.push (n, s)
  return out

/-- `#ascii_strings_check_modules M₁ M₂ …`: every string literal of the constants of these
(trusted) modules is ASCII. -/
elab "#ascii_strings_check_modules" ms:(ppSpace ident)* : command => do
  let env ← getEnv
  let mods := ms.toList.map (·.getId)
  for m in mods do
    unless env.header.moduleNames.contains m do logError m!"module {m} is not imported"
  let bad := nonAsciiInModules env mods
  logInfo m!"AsciiNames: string literals of {mods.length} modules checked."
  for (n, s) in bad do
    logError m!"NON-ASCII NAME VIOLATION: {n} contains the string literal {repr s}"

end SafeCompCert.Testing.NameIdentCheck
