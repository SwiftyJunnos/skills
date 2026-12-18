/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import Lean
import SafeCompCert.NameIdentFacts
import SafeCompCert.Testing.AxiomCheck

/-!
# Checks of the program modules written by `tools/csem-extract.sh --prog-module`

Not trusted (imports Lean, `NameIdentFacts`, `Testing/AxiomCheck`).  Track `csd-b8` (M11 blocker
B8, journal `docs/csemdirect/JOURNAL-b8.md`).  A checker of generated modules, like `Testing/NameIdentCheck`; it
states nothing about Csem.

`tools/csem-extract.sh --prog-module --name-ids … foo.c Mod` writes, besides `ModSrc` and `ModProg`, the
module `ModNames` with one theorem, `ModNames.names_canonical : NameIdent.Canonical ModSrc.names`: every
identifier of the exporter's table is `NameIdent.ofString` of its C name, which is what lets a by-name statement
designate a function or a composite tag (`TRUSTED_BASE.md` T1.3, T3.3).

`#names_module_check M₁ M₂ …` (each `Mᵢ` a program namespace, e.g. `SafeCompCert.Testing.MinizAll`) checks, for
every `M`:

* `MNames.names_canonical` exists and is a theorem;
* its type, metadata removed, is the expression `NameIdent.Canonical MSrc.names` itself (`Expr ==`): the
  expression that `Testing/NameIdentCheck.namesCanonicalErrors` requires of the type of `M.names_canonical`, the
  theorem that `tools/scm-extract.sh --name-ids` writes in the generated module `M`; so the two theorems have the
  same statement (both are equal, as expressions, to this one);
* it is declared in the module `MNames` (not in the module running the check, nor elsewhere);
* the constants `MSrc.names`, `MSrc.types`, `MSrc.defs`, `MSrc.pub`, `MSrc.mainId` exist and are declared in the
  module `MSrc` (not in `MNames` or in the checking module: review csd-b8-review1 S1);
* it depends only on the standard axioms (`AxiomCheck.nonStandardAxioms`).

Each violation is an error, so the module running the command does not build.  Every violation carries a tag
naming the part of the check that found it: `missing`, `kind` (not a theorem / not a definition), `module` (declared
outside its module), `src` (an `MSrc` constant missing or declared outside `MSrc`), `type`, `value`, `axioms`,
`elab` (the expected statement or value does not elaborate).  `namesModuleErrors`/`progModuleErrors` are the checks
as functions; the negative-test commands `#names_module_check_fails M "tag" …` and `#prog_module_check_fails M "tag"
…` require the set of tags reported for `M` to be exactly the given one (review csd-b8-review2 S2: a test pins which
parts fire, so a part that became vacuous, e.g. an `Expr ==` comparison always true, makes it fail).

`#prog_module_check M₁ M₂ …` checks the program modules `MProg` (written identically by
`tools/csem-extract.sh --prog-module` and `tools/scm-extract.sh --prog-module`): `M.mk_ok` is a theorem and `M.p`
a definition, both declared in the module `MProg`, with the type and value that the elaboration of
`isOK (makeProgram MSrc.types MSrc.defs MSrc.pub MSrc.mainId) = true` and `getOK _ M.mk_ok : CsyntaxProgram` give
here (`Expr ==`; `isOK`/`getOK` of `Testing/ResOK`), the five `MSrc` constants are declared in `MSrc` (as above),
and `M.mk_ok` depends only on the standard axioms.  So the `p` of the statements is the program of `MSrc`, whatever
the text of the doc block of `MProg`.
-/

open Lean Elab Command

namespace SafeCompCert.Testing.ProgModuleCheck

/-- The program namespace `M` with the suffix `s` appended to its last component (`MSrc`, `MNames`). -/
def suffixed (m : Name) (s : String) : Name :=
  match m with
  | .str pre last => .str pre (last ++ s)
  | _ => .str m s

/-- The statement required of the canonical-names theorem of the program `M`:
`NameIdent.Canonical MSrc.names`. -/
def namesCanonicalType (m : Name) : Expr :=
  mkApp (mkConst ``SafeCompCert.NameIdent.Canonical) (mkConst (suffixed m "Src" ++ `names))

/-- The module that declares the imported constant `n`, if any. -/
def declModule (env : Environment) (n : Name) : Option Name :=
  -- `(env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!` (`EnvModules.moduleOf?_eq`)
  EnvModules.moduleOf? env n

/-- Where the constant `n` is declared, for the messages. -/
def whereDeclared (env : Environment) (n : Name) : String :=
  match declModule env n with
  | some d => s!"the module {d}"
  | none => "the current module"

/-- A violation: the part of the check that found it (tag) and the message. -/
abbrev Violation := String × String

/-- The constants of `MSrc` that the program and its canonical-names statement are made of. -/
def srcConsts : List Name := [`names, `types, `defs, `pub, `mainId]

/-- The `src` violations: the constants `srcConsts` of `MSrc` exist and are declared in the module `MSrc`. -/
def srcErrors (env : Environment) (m : Name) : Array Violation := Id.run do
  let src := suffixed m "Src"
  let mut errs := #[]
  for c in srcConsts do
    let n := src ++ c
    if !env.contains n then
      errs := errs.push ("src", s!"{n} is missing")
    else unless declModule env n == some src do
      errs := errs.push ("src", s!"{n} is declared in {whereDeclared env n}, not in the module {src}")
  return errs

/-- The violations of the canonical-names check for the program `m` (a namespace). -/
def namesModuleErrors (m : Name) : CoreM (Array Violation) := do
  let env ← getEnv
  let mod := suffixed m "Names"
  let thm := mod ++ `names_canonical
  match env.find? thm with
  | some (.thmInfo t) =>
    let mut errs := srcErrors env m
    unless t.type.consumeMData == namesCanonicalType m do
      errs := errs.push ("type", s!"{thm} has type {t.type}, not NameIdent.Canonical {suffixed m "Src"}.names")
    unless declModule env thm == some mod do
      errs := errs.push ("module", s!"{thm} is declared in {whereDeclared env thm}, not in the module {mod}")
    let bad ← AxiomCheck.nonStandardAxioms thm
    unless bad.isEmpty do
      errs := errs.push ("axioms", s!"{thm} depends on non-standard axioms {bad}")
    return errs
  | some _ => return #[("kind", s!"{thm} is not a theorem")]
  | none => return #[("missing", s!"{thm} is missing (extract {m} with tools/csem-extract.sh --prog-module --name-ids)")]

/-- The violations of the program-module check for the program `m` (a namespace). -/
def progModuleErrors (m : Name) : TermElabM (Array Violation) := do
  let env ← getEnv
  let src := suffixed m "Src"
  let mod := suffixed m "Prog"
  for n in [m ++ `mk_ok, m ++ `p] do
    unless env.contains n do
      return #[("missing", s!"{n} is missing (extract {m} with --prog-module)")]
  let mut errs := srcErrors env m
  for n in [m ++ `mk_ok, m ++ `p] do
    unless declModule env n == some mod do
      errs := errs.push ("module", s!"{n} is declared in {whereDeclared env n}, not in the module {mod}")
  let ty ← try
      instantiateMVars (← Term.withoutErrToSorry <| Term.elabTermAndSynthesize
        (← `($(mkIdent `SafeCompCert.Testing.FinalNonVacuity.isOK)
          ($(mkIdent `CompCert.makeProgram) $(mkIdent (src ++ `types)) $(mkIdent (src ++ `defs))
            $(mkIdent (src ++ `pub)) $(mkIdent (src ++ `mainId))) = true)) none)
    catch e => return errs.push ("elab", s!"cannot elaborate the statement of {m}.mk_ok from {src}: {← e.toMessageData.toString}")
  match env.find? (m ++ `mk_ok) with
  | some (.thmInfo t) =>
    unless t.type.consumeMData == ty do errs := errs.push ("type", s!"{m}.mk_ok has type {t.type}, not {ty}")
    let bad ← AxiomCheck.nonStandardAxioms (m ++ `mk_ok)
    unless bad.isEmpty do errs := errs.push ("axioms", s!"{m}.mk_ok depends on non-standard axioms {bad}")
  | _ => errs := errs.push ("kind", s!"{m}.mk_ok is not a theorem")
  let v ← try
      instantiateMVars (← Term.withoutErrToSorry <| Term.elabTermAndSynthesize
        (← `(($(mkIdent `SafeCompCert.Testing.FinalNonVacuity.getOK) _ $(mkIdent (m ++ `mk_ok)) :
          $(mkIdent `CompCert.CsyntaxProgram)))) none)
    catch e => return errs.push ("elab", s!"cannot elaborate the value of {m}.p: {← e.toMessageData.toString}")
  match env.find? (m ++ `p) with
  | some (.defnInfo d) =>
    unless d.type.consumeMData == mkConst `CompCert.CsyntaxProgram do
      errs := errs.push ("type", s!"{m}.p has type {d.type}, not CsyntaxProgram")
    unless d.value.consumeMData == v.consumeMData do
      errs := errs.push ("value", s!"{m}.p has value {d.value}, not {v}")
  | _ => errs := errs.push ("kind", s!"{m}.p is not a definition")
  return errs

/-- Report the violations of a check over several programs; one error per violation. -/
def report (what label : String) (mods : List Name) (errs : Array Violation) : CommandElabM Unit := do
  for (tag, e) in errs do logError m!"{label} VIOLATION [{tag}]: {e}"
  if errs.isEmpty then
    logInfo m!"{what}: {mods.length} programs pass ({", ".intercalate (mods.map toString)})."

/-- `#names_module_check M₁ M₂ …`: `namesModuleErrors` on these programs. -/
elab "#names_module_check" ms:(ppSpace ident)* : command => do
  let mods := ms.toList.map (·.getId)
  let mut errs := #[]
  for m in mods do
    errs := errs ++ (← liftCoreM (namesModuleErrors m))
  report "NamesModule (canonical-names modules)" "NAMES MODULE" mods errs

/-- `#prog_module_check M₁ M₂ …`: `progModuleErrors` on these programs. -/
elab "#prog_module_check" ms:(ppSpace ident)* : command => do
  let mods := ms.toList.map (·.getId)
  let mut errs := #[]
  for m in mods do
    errs := errs ++ (← liftTermElabM (progModuleErrors m))
  report "ProgModule (program modules)" "PROG MODULE" mods errs

/-- Negative test: the set of tags of `errs` is exactly `want`. -/
def expectTags (cmd : String) (m : Name) (want : List String) (errs : Array Violation) : CommandElabM Unit := do
  let got := (errs.toList.map (·.1)).eraseDups.mergeSort (· ≤ ·)
  let want := want.eraseDups.mergeSort (· ≤ ·)
  if got == want then
    logInfo m!"{cmd} {m}: expected violations {want}: {errs.toList.map (·.2)}"
  else
    logError m!"{cmd} {m}: violations tagged {got}, expected exactly {want}: {errs.toList}"

/-- `#names_module_check_fails M "tag" …`: the canonical-names check reports for `M` violations whose set of tags
is exactly the given one. -/
elab "#names_module_check_fails" m:ident tags:(ppSpace str)* : command => do
  let errs ← liftCoreM (namesModuleErrors m.getId)
  expectTags "#names_module_check_fails" m.getId (tags.toList.map (·.getString)) errs

/-- `#prog_module_check_fails M "tag" …`: the program-module check reports for `M` violations whose set of tags is
exactly the given one. -/
elab "#prog_module_check_fails" m:ident tags:(ppSpace str)* : command => do
  let errs ← liftTermElabM (progModuleErrors m.getId)
  expectTags "#prog_module_check_fails" m.getId (tags.toList.map (·.getString)) errs

end SafeCompCert.Testing.ProgModuleCheck
