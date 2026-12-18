-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

/-
The trusted half of `breeze_check.py`. A separate process, so nothing in the
agent's `Verify.lean` (macros, notation, `#eval`, `#print` output) can touch
what it prints.

    lean --run BreezeAudit.lean <Checked.olean> <Frozen.olean> <namespace> <theorem> <0|1> <wp|sc>

`Checked` is the compiled `Verify.lean`; `Frozen` is its frozen region alone
(the imports, the encoding and the spec), compiled by the checker from the
same text the freeze hash covers. This program never imports either, so none
of their code runs. It reads the constants out of the files, replays each of
`Checked` into an environment built from its imports (the kernel checks every
one again), and then checks, on the replayed terms:

- every constant of `Frozen` is in `Checked` with the identical type and
  value: nothing after the freeze redefines or rewrites what `prog`, `spec`
  and their helpers mean;
- `<ns>.spec` and `<ns>.prog` are defined in the frozen region;
- `<ns>.prog` and `<ns>.spec` do not use `Classical.choice` (a `prog` built with
  `Classical.choose` is not a program anyone can read; `propext` and
  `Quot.sound` appear in honest definitions through library lemmas), and
  the semantics' well-formedness checker on `<ns>.prog` (`LHL.checkProgram`,
  `LHL.Conc.checkCProgram`) reduces to `true` in the kernel, so the program is
  well-formed (its checker is proved against `WfProgram` / `WfCProgram`): every
  name declared, every call to a declared procedure, `main` present;
- the frozen region registered nothing in the environment but definitions:
  no instance, simp lemma, macro, parser, attribute or notation, read from the
  environment extensions Lean itself recorded, so no scan of the text can be
  desynchronised by a lexical trick;
- the theorem is a theorem whose type is exactly the semantics' statement on
  `<ns>.spec` and `<ns>.prog`, or `Not` of it for a refutation (a shadowing
  definition in the file is a different name): `LHL.Holds` (wp),
  `LHL.Conc.CHolds` (sc), and `<ns>.spec` has the semantics' specification type
  (`LHL.Spec`, `LHL.Conc.CSpec`) and `<ns>.prog` its program type (`LHL.Program`,
  `LHL.Conc.CProgram`);
- the constants it uses depend on no axiom but `propext`, `Classical.choice`,
  `Quot.sound` (so no `sorryAx`, no `ofReduceBool` from `native_decide`, no
  axiom of the file's own).

It prints exactly one line, `breeze-audit: OK <axioms>` or `breeze-audit: FAIL
<why>`, and exits 0 or 1.
-/
import Lean

open Lean

def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]
/-- The environment extensions whose entries an honest frozen region may leave:
bookkeeping Lean writes for every module, and for definitions (compiled code,
reducibility, declaration ranges, namespaces, doc comments (module and declaration), equation lemmas,
match auxiliaries, structural recursion data). Anything else (instances, simp
sets, parsers, macros, attributes, notations) means the file did more than
define a program and a spec. -/
def allowedExtensions : List String :=
  [ "Lean.modPkgExt", "Lean.moduleDocExt", "Lean.docStringExt", "Lean.extraModUses", "Lean.namespacesExt"
  , "Lean.exportedAxiomsExt", "Lean.Compiler.LCNF.baseExt", "Lean.Compiler.LCNF.impureSigExt"
  , "Lean.Compiler.LCNF.monoExt", "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt"
  , "Lean.declRangeExt", "Lean.deprecatedModuleExt", "Lean.IR.declMapExt"
  , "Lean.Compiler.inlineAttrs", "Lean.Elab.Structural.eqnInfoExt"
  , "Lean.Meta.Match.Extension.extension", "recExt", "reducibilityCore", "sineQueNon"
  , "symbolFrequency", "Lean.noncomputableExt", "Lean.Compiler.metaExt", "Lean.indirectModUseExt"
  , "Lean.Meta.Match.matcherExt", "Lean.Meta.matchEqnsExt", "Lean.Elab.eqnsExt"
  , "Lean.Compiler.specExtension", "Lean.Compiler.LCNF.specExtension"
  , "Lean.Compiler.LCNF.Specialize.specCacheExt"
  , "Lean.Compiler.implementedByAttr", "Lean.auxRecExt", "Lean.noConfusionExt"
  , "Lean.protectedExt", "Lean.privateExt", "Lean.projectionFnInfoExt"
  , "Lean.structureExt", "Lean.Meta.recursorAttribute" ]

/-- The sequential semantics' modules (key `wp`): every module of the pinned `LHL`
snapshot. -/
def wpImports : List Name :=
  [ `Init, `LHL.Core, `LHL.Wf, `LHL.WfCheck, `LHL.Notation
  , `LHL.Interp.Sound, `LHL.Interp.Complete, `LHL.Interp.Fast, `LHL.Interp.Program
  , `LHL.Interp.Entry, `LHL.Lib.Data, `LHL.Lib.Eval, `LHL.Logic.Tables, `LHL.Logic.Contracts
  , `LHL.WP.WP, `LHL.WP.WPHelpers, `LHL.WP.WPSoundAndComplete ]

/-- The concurrent semantics' modules (key `sc`) beyond the sequential ones: every
module of the pinned `LHLConc` snapshot. -/
def scImports : List Name :=
  [ `LHLConc.Syntax, `LHLConc.Semantics, `LHLConc.Notation, `LHLConc.Wf, `LHLConc.WfCheck
  , `LHLConc.Lemmas, `LHLConc.Refute, `LHLConc.RG, `LHLConc.RG.Assn, `LHLConc.RG.Triple, `LHLConc.RG.Rules
  , `LHLConc.RG.Par, `LHLConc.RG.Call, `LHLConc.RG.Arrays, `LHLConc.RG.Tactic
  , `LHLConc.RG.Program ]

/-- One semantics: what its file may import, the statement constant, the specification
and program types, and the program's kernel well-formedness check (`prog → Bool`). -/
structure Semantics where
  imports : List Name
  holds : Name
  specType : Name
  progType : Name
  wfKernel : Name
  /-- The module of `wfKernel`, imported by the audit whatever the file imports. -/
  wfModule : Name

/-- The exact modules a run may import, per semantics. A root prefix is not enough: a
module outside the pinned snapshots could re-export `Lean`. Some pinned modules reach
`Lean` themselves (`LHL.WP.WP` and `LHL.WP.WPHelpers` for the WP tactics and simp sets,
and anything importing `LHL.WfCheck` via `Std`): that is allowed for these pinned,
vendored modules only (`docs/specs/2026-11-26-breeze-semantics.md`); the checker's text
rules still keep the file itself from running code of its own. -/
def semanticsOf : String → Option Semantics
  | "wp" => some
      { imports := wpImports, holds := `LHL.Holds, specType := `LHL.Spec
        progType := `LHL.Program, wfKernel := `LHL.checkProgram, wfModule := `LHL.WfCheck }
  | "sc" => some
      { imports := wpImports ++ scImports, holds := `LHL.Conc.CHolds
        specType := `LHL.Conc.CSpec, progType := `LHL.Conc.CProgram
        wfKernel := `LHL.Conc.checkCProgram, wfModule := `LHLConc.WfCheck }
  | _ => none

def fail (why : String) : IO UInt32 := do
  IO.println s!"breeze-audit: FAIL {why}"
  return 1

/-- Every axiom `c` depends on, through types and values. -/
partial def axiomsOf (env : Kernel.Environment) (c : Name) : StateM (NameSet × NameSet) Unit := do
  if (← get).1.contains c then return
  modify fun (seen, ax) => (seen.insert c, ax)
  match env.find? c with
  | none => pure ()
  | some ci =>
    if let .axiomInfo _ := ci then
      modify fun (seen, ax) => (seen, ax.insert c)
    for d in ci.getUsedConstantsAsSet do
      axiomsOf env d

/-- Like `axiomsOf`, but does not read theorem bodies: a definition may use a
library lemma that depends on `Classical.choice` (`==` on `Int`, `List.foldl`),
and only the data it computes matters. -/
partial def dataAxiomsOf (env : Kernel.Environment) (c : Name) : StateM (NameSet × NameSet) Unit := do
  if (← get).1.contains c then return
  modify fun (seen, ax) => (seen.insert c, ax)
  match env.find? c with
  | none => pure ()
  | some ci =>
    if let .axiomInfo _ := ci then
      modify fun (seen, ax) => (seen, ax.insert c)
    let ds := match ci with
      | .thmInfo t => t.type.getUsedConstantsAsSet
      | _ => ci.getUsedConstantsAsSet
    for d in ds do
      dataAxiomsOf env d

def main (args : List String) : IO UInt32 := do
  let [olean, frozenOlean, ns, thm, neg, semName] := args
    | fail "usage: BreezeAudit <checked.olean> <frozen.olean> <namespace> <theorem> <0|1> <wp|sc>"
  let some sem := semanticsOf semName
    | fail s!"unknown semantics {semName} (wp or sc)"
  initSearchPath (← findSysroot)
  let (md, _) ← readModuleData olean
  let (fd, _) ← readModuleData frozenOlean
  if fd.imports != md.imports then
    return ← fail "the frozen region and the checked file import different modules"
  for i in md.imports do
    unless sem.imports.contains i.module do
      return ← fail s!"import {i.module} is not one of the modules a {semName} run may import"
  -- The checker comes from the pinned snapshot whatever the file imports: a file that
  -- does not import it cannot define its own (the replay would clash with it).
  let base ← importModules (md.imports.push { module := sem.wfModule }) {} (trustLevel := 0)
  let mut consts : Std.HashMap Name ConstantInfo := {}
  for ci in md.constants do
    consts := consts.insert ci.name ci
  for fc in fd.constants do
    match consts[fc.name]? with
    | none => return ← fail s!"{fc.name} of the frozen region is missing after the freeze"
    | some cc =>
      if fc.type != cc.type || fc.value? (allowOpaque := true) != cc.value? (allowOpaque := true) then
        return ← fail s!"{fc.name} differs from its frozen definition"
  let nsName := ns.toName
  for n in [`spec, `prog] do
    unless fd.constNames.contains (nsName ++ n) do
      return ← fail s!"{nsName ++ n} is not defined in the frozen region"
  for (ext, es) in fd.entries do
    if es.size == 0 then continue
    let extName := (ext.toString.splitOn ".0.").getLast!
    unless allowedExtensions.contains extName do
      return ← fail s!"the frozen region registered something besides definitions ({extName}): an instance, simp lemma, macro, parser or attribute"
  let env ← try Environment.replay consts base
    catch e => return ← fail s!"the kernel rejects a declaration: {e}"
  let thmName := nsName ++ thm.toName
  let holds : Name := sem.holds
  if consts.contains holds || (env.getModuleIdxFor? holds).isNone then
    return ← fail s!"{holds} is not the library's"
  if consts.contains sem.wfKernel || (env.getModuleIdxFor? sem.wfKernel).isNone then
    return ← fail s!"{sem.wfKernel} is not the library's"
  let k := env.toKernelEnv
  let some (.thmInfo t) := k.find? thmName
    | return ← fail s!"{thmName} is not a theorem"
  let stmt := mkApp2 (mkConst holds) (mkConst (nsName ++ `spec)) (mkConst (nsName ++ `prog))
  let want := if neg == "1" then mkApp (mkConst ``Not) stmt else stmt
  unless t.type == want do
    return ← fail s!"the type of {thmName} is not {holds} {nsName}.spec {nsName}.prog"
  for (n, ty) in [(`spec, sem.specType), (`prog, sem.progType)] do
    match k.find? (nsName ++ n) with
    | some (.defnInfo d) =>
      unless d.type == mkConst ty do
        return ← fail s!"{nsName ++ n} does not have type {ty}"
    | _ => return ← fail s!"{nsName ++ n} is not a definition"
  for n in [`spec, `prog] do
    let (_, (_, axs)) := (dataAxiomsOf k (nsName ++ n)).run ({}, {})
    -- `propext` and `Quot.sound` appear in honest definitions through library
    -- lemmas about `Int` and `Nat`. `Classical.choice` is how a program or a spec
    -- gets conjured from an existence proof, so it is the one that is refused.
    if axs.contains `Classical.choice then
      return ← fail s!"{nsName ++ n} uses Classical.choice: it must be a plain definition, not chosen from an existence proof"
  let wf := mkApp (mkConst sem.wfKernel) (mkConst (nsName ++ `prog))
  match Kernel.whnf env LocalContext.empty wf with
  | .ok (.const ``Bool.true _) => pure ()
  | _ => return ← fail s!"{sem.wfKernel} {nsName}.prog does not reduce to true: the program is not well-formed (no `main`, an undeclared name, or an ill-formed procedure)"
  let (_, (_, ax)) := (axiomsOf k thmName).run ({}, {})
  let used := ax.toList.map (·.toString) |>.toArray.qsort (· < ·) |>.toList
  let bad := ax.toList.filter (fun a => !allowedAxioms.contains a)
  unless bad.isEmpty do
    return ← fail s!"{thmName} depends on {bad.map (·.toString)}"
  IO.println s!"breeze-audit: OK {used}"
  return 0
