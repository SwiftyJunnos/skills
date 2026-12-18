/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import Lean
import SafeCompCert.Testing.TcbScopeCheck
import SafeCompCert.Testing.NameIdentCheck
import SafeCompCert.Testing.AxiomCheck
import SafeCompCert.Testing.ReturnsCheck
import SafeCompCert.Testing.MallocLegacy

/-!
# Provenance check of trusted statements (generic, parameterised)

Not trusted.  The one checker behind every provenance script of the trusted base:
`tests/calldag/TcbProvenance.lean` (`#tcb_provenance`, the CallDag programs) and the
per-project instances (`Testing/HSDecoderProvenance`, `HSEncoderProvenance`,
`HSHarnessRoundtripProvenance`, and the other compression projects).  An instance is a
`Config` (trusted modules, allowlist, extra roots, programs extracted by name, ASCII check)
and one command, `run_cmd ProvenanceCheck.check <config>`.

**The check** (on the elaborated constants, not on the text).  Starting from **every constant
declared in a trusted module** (and the `extraRoots`), it follows all constants occurring in
the *type* of each constant and, for definitions, in its *body* (inductive types: the types of
their constructors).  The bodies of theorems are not followed (proofs are checked by the
kernel, not read).  The traversal stops at the modules trusted as a whole (`stop`: the CompCert
port `CompCert.*` and Lean's core `Init`, `Std`, `Lean`).  Every reached constant must be

* declared in a trusted module, or in a module allowed as a whole: the `SafeCompCert.Libc*`
  modules, the `CD<Alg>Src` data of the imported CallDag programs (`CD<Alg>Csem` imported),
  and `Config.allowedModule`;
* or one of the individually allowed constants `(module, constant)` (with its
  compiler-generated auxiliaries `c.match_1`, …): `Config.allowedConsts`, plus `p` and
  `mk_ok` of every imported CallDag program;
* or a **scope constant** (`TcbScopeCheck.scopeConsts`: allowed, not traversed), whose
  premise position is then checked (`TcbScopeCheck.scopeCheck`, per scope premise:
  `CsemTCB.SafeCAccepted` and `CsemTCBAnyWF.SafeCAcceptedWF`).

Any other reached constant is reported (with the constant that mentions it); an axiom or an
opaque constant declared in a trusted module, and an extra root that does not exist, are
reported too, and so are a listed trusted module that is not imported and an internal or
private name in a trusted module that is not a compiler-generated auxiliary (`internalNameErrors`).  **Axioms** (`checkAxioms`,
always run by `check`; not configurable): every constant declared in a trusted module and every
extra root (theorems, and definitions, inductive types, … alike) depends only on the standard
axioms `propext`, `Classical.choice`, `Quot.sound` (`AxiomCheck`: Lean's `collectAxioms` and an
independent traversal of the constant bodies, transitively through proof and definition bodies,
across every module), so a `sorry` (`sorryAx`), a new `axiom`, or a `native_decide` (on Lean 4.33
the tactic adds an auxiliary axiom `<thm>._native.native_decide.ax_…` stating the evaluated
decision, `decide P = true`; checked: `#print axioms` lists only that axiom) anywhere below a trusted statement is rejected (the build only warns about
`sorry`).  **Covered clients** (`coveredClients`): for each `(p, F)` some theorem of a
non-trusted module (or of the instance file) has the type `P p ∧ ContainsC p F` (`P` the scope
premise of the trusted any-client statements over `F`: `SafeCAccepted`, or `SafeCAcceptedWF` for
the heads of `CsemTCBAnyWF`; `coveredPremise`) and
depends only on the standard axioms.  **Allocation that may fail** (`checkMallocMayOf`, run by
`checkProvenance`, hence by `check` on every instance and by `#tcb_provenance` on the CallDag
trusted base; not configurable; track malloc-mayfail, decision D5): no theorem of a trusted
module and no extra root states a property over a specification whose `malloc` may fail (one
that reaches `LibcMallocMay.MayFail`: `LibcSpecMay.libcMay`, `LibcSpecMay.withMayFail S`) of a
program that contains the builtin `EF_malloc` (extracted without `--malloc-may-fail`: its
`malloc` calls never fail, whatever the specification), within the limits stated at
`mallocMayErrors` (programs written as constructor data; not port functions or non-constructive
definitions); and, check R (track malloc-default), per occurrence of a statement head, no
specification that does not reduce to `LibcSpecMay.withMayFail _` for a program or library that
declares an allocation outside the closed legacy list `MallocLegacy` (limit R1 at
`mallocMayErrors`); negative test
`tests/calldag/malloc_may_negative.lean` (through `check`), and `check_tcb.sh` requires the
`0 violations` line of `#tcb_provenance`.
Optional checks: `namesCanonical` (the listed generated programs were
extracted with `--name-ids`, `NameIdentCheck.namesCanonicalErrors`) and `asciiTrusted` (every
string literal of the listed trusted modules is ASCII, `NameIdentCheck.nonAsciiInModules`; a
listed trusted module that is not imported is an error).
-/

open Lean Elab Command
open SafeCompCert.Testing.TcbScopeCheck

namespace SafeCompCert.Testing.ProvenanceCheck

/-! ## Shared vocabulary -/

/-- Modules trusted as a whole and not traversed. -/
def defaultStop (m : Name) : Bool :=
  [`Init, `Std, `Lean, `CompCert].any (·.isPrefixOf m)

/-- Prefix of the CallDag program modules. -/
def testing : String := "SafeCompCert.Testing.CD"

/-- `SafeCompCert.Testing.CD<Alg>Csem` ↦ `some "<Alg>"`. -/
def cdAlgOfCsem (m : Name) : Option String :=
  let s := m.toString
  if s.startsWith testing && s.endsWith "Csem" then
    some ((s.drop testing.length).dropEnd 4).toString
  else none

/-- `SafeCompCert.Testing.CD*Spec` (per-family specifications). -/
def isSpecModule (m : Name) : Bool :=
  let s := m.toString
  s.startsWith testing && s.endsWith "Spec"

/-- The general trusted modules of every C-level statement: the Csem vocabulary, the call
    runner, and `NameIdent` (the identifier `NameIdent.ofString f` of a C name). -/
def baseTrusted : List Name :=
  [`SafeCompCert.CsemTCB, `SafeCompCert.CsemTCBMem, `SafeCompCert.CallRun, `SafeCompCert.NameIdent]

/-- The shared trusted vocabulary of the compression libraries (`Compress.MemSpec`: `byteMv`,
    `BytesIn`, `WritableBytes`, `Sep`); trusted by the LZ4 and FastLZ checks. -/
def compressTrusted : List Name := [`SafeCompCert.Compress.MemSpec]

/-- The individually allowed constants of every check: the memory vocabulary re-exported by
    `CsemTCBMem` (defined in `CsemTCBMemDefs`, written next to the SafeC#minor big-step rules and
    moved there with the same names), `getOK`/`isOK` of the
    generated programs (in namespace `FinalNonVacuity`, defined in `Testing/ResOK`: moved there
    with the same names by track `csd-specroot`), and the external specification without externals
    at the base of `LibcSpec.libc`. -/
def baseAllowedConsts : List (Name × Name) :=
  [(`SafeCompCert.CsemTCBMemDefs, `SafeCompCert.SafeCsharpminorBigstep.ArrayAt),
   (`SafeCompCert.CsemTCBMemDefs, `SafeCompCert.SafeCsharpminorBigstep.ArrayRO),
   (`SafeCompCert.CsemTCBMemDefs, `SafeCompCert.SafeCsharpminorBigstep.IsInt),
   (`SafeCompCert.CsemTCBMemDefs, `SafeCompCert.SafeCsharpminorBigstep.locRange),
   (`SafeCompCert.CsemTCBMemDefs, `SafeCompCert.SafeCsharpminorBigstep.Modifies),
   (`SafeCompCert.ListSegments, `SafeCompCert.ListSegments.Sorted),
   (`SafeCompCert.Testing.ResOK, `SafeCompCert.Testing.FinalNonVacuity.isOK),
   (`SafeCompCert.Testing.ResOK, `SafeCompCert.Testing.FinalNonVacuity.getOK),
   (`SafeCompCert.ExtSpecNonVacuity, `SafeCompCert.ExtSpecNonVacuity.noExternals)]

/-- The explicit memory-permission vocabulary (`SafeCsharpminorPermsFrame`), and its
    restatement `MemOldPerms.OldPermsKept` (track `csd-specroot`; equivalent to `PermsKeptAll`:
    `MemOldPermsBridge.oldPermsKept_iff`), named by the trusted miniz failure outcomes. -/
def permsFrameConsts : List (Name × Name) :=
  [(`SafeCompCert.SafeCsharpminorPermsFrame, `SafeCompCert.SafeCsharpminorPermsFrame.PermsKeptAll),
   (`SafeCompCert.SafeCsharpminorPermsFrame, `SafeCompCert.SafeCsharpminorPermsFrame.PermsKept),
   (`SafeCompCert.MemOldPerms, `SafeCompCert.MemOldPerms.OldPermsKept)]

/-- The module `<Mod>Prog` of a generated module `<Mod>` (`tools/scm-extract.sh --prog-module`). -/
def progModuleOf : Name → Name
  | .str pre s => .str pre (s ++ "Prog")
  | m => m

/-- The program of a generated module `m`: `m.p := getOK (makeProgram …) m.mk_ok`, declared in `m`,
    or in `<m>Prog` when `m` was extracted with `--prog-module` (same names). -/
def programConsts (m : Name) : List (Name × Name) :=
  [(m, m ++ `p), (m, m ++ `mk_ok), (progModuleOf m, m ++ `p), (progModuleOf m, m ++ `mk_ok)]

/-- The module declaring `n` (`none`: the current file, or not found):
    `(env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!` (`EnvModules.moduleOf?_eq`;
    read from `env.header.modules`, without building the array of all the module names at each call). -/
def modOf (env : Environment) (n : Name) : Option Name :=
  EnvModules.moduleOf? env n

/-- The constants mentioned by `ci` that the traversal follows. -/
def children (env : Environment) (ci : ConstantInfo) : Array Name := Id.run do
  let mut es : Array Expr := #[ci.type]
  match ci with
  | .defnInfo d => es := es.push d.value
  | .opaqueInfo d => es := es.push d.value
  | .inductInfo i =>
    for c in i.ctors do
      if let some cc := env.find? c then es := es.push cc.type
  | _ => pure ()
  let mut out := #[]
  for e in es do
    out := out ++ e.getUsedConstants
  return out

/-! ## Configuration -/

/-- The trusted modules that hold definitions only, by default: the vocabulary modules
    `CsemTCBMem`, `CsemTCBNonVacuity`, `CsemTCBPreCover`, `CsemTCBLibState`, `NameIdent`, `CsemTCBReturns`,
    the any-client parts `CsemTCBAny`, `CsemTCBReturnsAny`, `CsemTCBLibStateAny`, the
    any-client forms `CsemTCBAnyWF` (track csd-r0), every
    module whose name
    ends in `Spec` (`CD*Spec`, the compression `*Spec` files, `Compress.MemSpec`,
    `Compress.LZ4BlockSpec`) and every `Testing.CD<Alg>Dom` (input domains). -/
def defaultDefinitionsOnly (m : Name) : Bool :=
  [`SafeCompCert.CsemTCBMem, `SafeCompCert.CsemTCBNonVacuity, `SafeCompCert.CsemTCBPreCover,
    `SafeCompCert.CsemTCBLibState, `SafeCompCert.NameIdent, `SafeCompCert.CsemTCBReturns,
    `SafeCompCert.CsemTCBAny, `SafeCompCert.CsemTCBReturnsAny,
    `SafeCompCert.CsemTCBLibStateAny, `SafeCompCert.CsemTCBAnyWF].contains m ||
    m.toString.endsWith "Spec" ||
    (m.toString.startsWith "SafeCompCert.Testing.CD" && m.toString.endsWith "Dom")

structure Config where
  /-- Trusted modules listed explicitly: every constant is a root. -/
  trustedModules : List Name
  /-- Further trusted modules, by pattern (e.g. the CallDag `CD*Spec`/`CD<Alg>Csem`). -/
  trustedPred : Name → Bool := fun _ => false
  /-- Modules allowed as a whole when reached, beyond the trusted modules, `SafeCompCert.Libc*`
      and the `CD<Alg>Src` of the imported CallDag programs. -/
  allowedModule : Name → Bool := fun _ => false
  /-- Individually allowed constants `(module, constant)` (prefixes: auxiliaries included), beyond
      `p`/`mk_ok` of the imported CallDag programs. -/
  allowedConsts : List (Name × Name)
  /-- Roots outside the trusted modules (the constants of a statement); each must exist. -/
  extraRoots : List Name := []
  /-- Modules trusted as a whole, not traversed. -/
  stop : Name → Bool := defaultStop
  /-- Text after the program count of the summary, from the trusted modules. -/
  summaryExtra : Array Name → String := fun _ => ""
  /-- Report the scope constants reached (summary). -/
  reportScope : Bool := false
  /-- Generated programs whose `names_canonical` is checked (`--name-ids` extraction). -/
  namesCanonical : List Name := []
  /-- Check that the string literals of `trustedModules` are ASCII. -/
  asciiTrusted : Bool := false
  /-- Instance-specific post-checks, run by `check` after the generic ones (e.g. the any-client
      check of `HSAnyProvenance`), so that re-running `check` on the configuration (as
      `tests/calldag/instances_recheck.lean` does) runs them too.  They receive the predicates the
      instance gives them, not the resolved one (`Config.trustedIn`, `Config.resolve`). -/
  postChecks : CommandElabM Unit := pure ()
  /-- Covered clients `(p, F)`: a witness theorem `P p ∧ ContainsC p F` (standard axioms only) must
      exist in a non-trusted module or in the instance file, `P` the scope premise of the trusted
      any-client statements over `F` (`coveredPremise`: `CsemTCB.SafeCAccepted`, or
      `CsemTCBAnyWF.SafeCAcceptedWF` when they are stated with the heads of `CsemTCBAnyWF`). -/
  coveredClients : List (Name × Name) := []
  /-- Filled by `Config.memo` (an instance leaves it `none`): the imported modules and those of
      them where `Config.trustedRaw` holds, so that `Config.trusted` reads a table instead of
      scanning `trustedModules` (`Config.trusted_memo`: the same predicate).  An instance's own
      value is never read (track compile-perf/checkfix, review A of the compile-perf merge,
      should-fix 3): `Config.resolve`, the entry of every reader of an instance's configuration
      (`check`, `checkProvenance`, `trustedIn`, `resolvedExtra`), decides with `Config.trustedRaw`
      and clears the table (`Config.resolve_irrel`, `Config.check_irrel`, `Config.check_without_table`,
      `Config.checkProvenance_irrel`, `Config.trustedIn_eq`, `Config.resolvedExtra_irrel`; negative test
      `tests/calldag/trusted_table_negative.lean`). -/
  trustedTable : Option (NameHashSet × NameHashSet) := none

/-- The any-client parts split out of trusted vocabulary modules (so that
    the fixed-program modules do not depend on the scope premise `SafeCAccepted`), with the module
    they were split from: `CsemTCBAny` (`SafeCAccepted`, `CSem_fun_spec_holds_any`,
    `CSem_fun_safe_any`, formerly in `CsemTCB`) and `CsemTCBLibStateAny` (`CSem_lib_contract_any`,
    formerly in `CsemTCBLibState`).  `CsemTCBReturnsAny` is a vocabulary module of the termination
    statements (`ReturnsCheck.vocabModules`).  Since track csd-r0 (M11 step R0) also `CsemTCBAnyWF`
    (the any-client forms over the scope premise `SafeCAcceptedWF`, a counterpart of
    `CsemTCBAny` and `CsemTCBLibStateAny`), trusted with `CsemTCB` as `CsemTCBAny` is; its
    `CSem_lib_contract_any` reaches `CsemTCBLibState`, trusted with it (`anyWFVocab`,
    `Config.resolve`). -/
def anyParts : List (Name × Name) :=
  [(`SafeCompCert.CsemTCBAny, `SafeCompCert.CsemTCB),
   (`SafeCompCert.CsemTCBLibStateAny, `SafeCompCert.CsemTCBLibState),
   (`SafeCompCert.CsemTCBAnyWF, `SafeCompCert.CsemTCB)]

/-- Whether `m` is trusted by `cfg`: listed, selected by the pattern, a vocabulary module of
    the termination statements `CsemTCBReturns` / `CsemTCBReturnsAny` (trusted whenever imported,
    in every configuration, so that a `<Proj>Returns` statement can use them and `ReturnsCheck`
    sees them), or the any-client part (`anyParts`) of a module listed or selected by the pattern:
    exactly the trust the moved definitions had in the module they were split from. -/
def Config.trustedRaw (cfg : Config) (m : Name) : Bool :=
  cfg.trustedModules.contains m || cfg.trustedPred m || ReturnsCheck.vocabModules.contains m ||
    anyParts.any fun (part, base) => m == part && (cfg.trustedModules.contains base || cfg.trustedPred base)

/-- `Config.trustedRaw`, read from `cfg.trustedTable` at the imported modules when `Config.memo` has
    filled it (`Config.trusted_memo`; without a table, `Config.trusted_of_none`).  Track
    compile-perf/checks: the predicate is evaluated on every imported module in a dozen passes of a
    check, and scans the list of trusted modules (140 in `CDProvenance`) each time. -/
def Config.trusted (cfg : Config) (m : Name) : Bool :=
  match cfg.trustedTable with
  | some (imported, holds) => if imported.contains m then holds.contains m else cfg.trustedRaw m
  | none => cfg.trustedRaw m

theorem Config.trusted_of_none (cfg : Config) (h : cfg.trustedTable = none) :
    cfg.trusted = cfg.trustedRaw := by
  funext m
  simp [Config.trusted, h]

/-- The any-client module (track csd-b1; registered by track csd-r0). -/
def anyWFModule : Name := `SafeCompCert.CsemTCBAnyWF

/-- The trusted vocabulary that `CsemTCBAnyWF` reaches outside its scope premise: the library
    contracts `CsemTCBLibState` (`CSem_lib_contract`, below `CsemTCBAnyWF.CSem_lib_contract_any`)
    and the two vocabulary modules it imports and uses, `CsemTCBNonVacuity`, `CsemTCBPreCover`.
    Trusted whenever `CsemTCBAnyWF` is (`Config.resolve`), so that the module does not have to be
    split as `CsemTCBAny`/`CsemTCBLibStateAny` were (design `docs/csemdirect/M11_RESTATE.md` §4,
    "Provenance checker registration"). -/
def anyWFVocab : List Name :=
  [`SafeCompCert.CsemTCBLibState, `SafeCompCert.CsemTCBNonVacuity, `SafeCompCert.CsemTCBPreCover]

/-- The configuration `cfg` in the environment `env`: when `CsemTCBAnyWF` is imported and trusted
    (`Config.trustedRaw`: listed, or the any-client part of the trusted `CsemTCB`), the modules of
    `anyWFVocab` are trusted too (by `trustedPred`, so their any-client parts `anyParts` follow,
    e.g. `CsemTCBLibStateAny`).  Otherwise `cfg` unchanged.  In both cases without table
    (`trustedTable := none`, `Config.resolve_table`): the table of `Config.trusted` is filled by
    `Config.memo` after `resolve`; a value set by an instance is neither read here nor kept
    (`Config.resolve_irrel`; for a configuration without table, that of every instance, the result
    is the former `resolve`'s).  Applied by `check` and `checkProvenance` (idempotent). -/
def Config.resolve (cfg : Config) (env : Environment) : Config :=
  if env.header.moduleNames.contains anyWFModule && cfg.trustedRaw anyWFModule then
    { cfg with trustedPred := fun m => cfg.trustedPred m || anyWFVocab.contains m, trustedTable := none }
  else { cfg with trustedTable := none }

/-- The trusted predicate of `cfg` in `env`, after `resolve`.  The post-checks of an instance
    (`postChecks`: `AnyClientCheck`, `LibContractCheck`, `PreReachedCheck`, …) receive the predicate
    the instance passes them, not this one (review csd-r0-review1 N1): an instance that relies on
    `resolve` for `CsemTCBLibState` (the law heads of `LibContractCheck`) passes
    `cfg.trustedIn env` (with `cfg` its configuration without `postChecks`) or lists the module. -/
def Config.trustedIn (cfg : Config) (env : Environment) : Name → Bool := (cfg.resolve env).trusted

/-- The modules of `env` that `resolve` adds to the trusted modules of `cfg` (shown by
    `tests/calldag/instances_recheck.lean` on the `InstanceTrusted:` line). -/
def Config.resolvedExtra (cfg : Config) (env : Environment) : List Name :=
  -- `cfg.trustedIn env m` is `(cfg.resolve env).trusted m`: the configuration resolved once, not once
  -- per module (`resolve` scans the imported modules; track compile-perf/checks); `trustedRaw` of the
  -- instance's configuration, not `trusted`, which would read a table the instance set (`resolvedExtra_irrel`)
  let r := cfg.resolve env
  env.header.moduleNames.toList.filter fun m => r.trusted m && !cfg.trustedRaw m

/-- The imported modules of `env` where `p` holds. -/
def holdsOn (env : Environment) (p : Name → Bool) : NameHashSet :=
  env.header.moduleNames.foldl (fun s m => if p m then s.insert m else s) {}

/-- The value of `p` at `m`, read from `holds` (`holdsOn env p`) when `m` is one of the imported
    modules `imported` (`holdsOn env (fun _ => true)`), and `p m` otherwise: so
    `memoLookup imported (holdsOn env p) p m = p m` for every `m` (the predicates are pure
    functions); only the cost changes. -/
def memoLookup (imported holds : NameHashSet) (p : Name → Bool) (m : Name) : Bool :=
  if imported.contains m then holds.contains m else p m

/-- `cfg` with its module predicates `trustedPred`, `allowedModule`, `stop` memoised on the
    imported modules of `env` (`memoLookup`: the same functions, evaluated once per module, for the
    predicates of the generated instances that build names or scan lists on every call; track
    witness-perf, journal M11).  The hash sets are computed here, once (a `let` of this function,
    not of a function that Lean's compiler would eta-expand and recompute at every call).  Applied
    by `check` (and `checkProvenance`) after `resolve`; nothing else of `cfg` changes (`postChecks`
    keep the predicates the instance gives them). -/
def Config.memo (cfg : Config) (env : Environment) : Config :=
  let imported := holdsOn env fun _ => true
  let trustedH := holdsOn env cfg.trustedPred
  let allowedH := holdsOn env cfg.allowedModule
  let stopH := holdsOn env cfg.stop
  let cfg' : Config :=
    { cfg with trustedPred := memoLookup imported trustedH cfg.trustedPred,
               allowedModule := memoLookup imported allowedH cfg.allowedModule,
               stop := memoLookup imported stopH cfg.stop }
  -- the table of `Config.trusted` (track compile-perf/checks), from the memoised predicates
  { cfg' with trustedTable := some (imported, holdsOn env cfg'.trustedRaw) }

/-! The memoisation changes no predicate (review of M11, suggestion 1): `holdsOn env p` holds the
imported modules where `p` holds, so `memoLookup` returns `p m` for every `m`, and `Config.memo` is
the identity but for the table of `Config.trusted` (`Config.memo_eq`), whose `Config.trusted` is
`Config.trustedRaw` (`Config.trusted_memo`), i.e. `Config.trusted` of a configuration without table
(`Config.trusted_of_none`), which `Config.resolve` always returns (`Config.resolve_table`); only the cost
changes. -/

theorem foldl_insert_contains (p : Name → Bool) (a : Name) :
    ∀ (l : List Name) (s : NameHashSet),
      (l.foldl (fun s m => if p m then s.insert m else s) s).contains a =
        (s.contains a || (l.contains a && p a))
  | [], s => by simp
  | x :: l, s => by
    rw [List.foldl_cons, foldl_insert_contains p a l]
    have hi : ∀ (t : NameHashSet), NameHashSet.contains (t.insert x) a = (x == a || t.contains a) :=
      fun t => Std.HashSet.contains_insert (m := t)
    by_cases hx : x = a
    · subst hx; by_cases h : p x <;> simp [h, hi]
    · have hxa : (x == a) = false := by simpa using hx
      have hx' : ¬ a = x := fun h => hx h.symm
      by_cases h : p x <;> simp [h, hi, hxa, hx']

theorem holdsOn_contains (env : Environment) (p : Name → Bool) (m : Name) :
    (holdsOn env p).contains m = (env.header.moduleNames.contains m && p m) := by
  unfold holdsOn
  rw [← Array.foldl_toList, foldl_insert_contains]
  have he : NameHashSet.contains {} m = false := Std.HashSet.contains_empty
  simp [he]

theorem memoLookup_holdsOn (env : Environment) (p : Name → Bool) (m : Name) :
    memoLookup (holdsOn env fun _ => true) (holdsOn env p) p m = p m := by
  unfold memoLookup
  rw [holdsOn_contains, holdsOn_contains]
  cases env.header.moduleNames.contains m <;> simp

theorem Config.memo_eq (cfg : Config) (env : Environment) :
    cfg.memo env =
      { cfg with trustedTable := some (holdsOn env fun _ => true, holdsOn env cfg.trustedRaw) } := by
  have h : ∀ p : Name → Bool, memoLookup (holdsOn env fun _ => true) (holdsOn env p) p = p :=
    fun p => funext (memoLookup_holdsOn env p)
  unfold Config.memo
  simp only [h]

theorem Config.trusted_memo (cfg : Config) (env : Environment) :
    (cfg.memo env).trusted = cfg.trustedRaw := by
  funext m
  rw [Config.memo_eq]
  exact memoLookup_holdsOn env cfg.trustedRaw m

/-- `Config.resolve` gives a configuration without table, whatever the table of `cfg` (track
    compile-perf/checkfix: formerly only for `cfg` without table). -/
theorem Config.resolve_table (cfg : Config) (env : Environment) :
    (cfg.resolve env).trustedTable = none := by
  unfold Config.resolve
  split <;> rfl

/-- `Config.trustedRaw` does not read the table. -/
theorem Config.trustedRaw_irrel (cfg : Config) (t : Option (NameHashSet × NameHashSet)) :
    ({ cfg with trustedTable := t } : Config).trustedRaw = cfg.trustedRaw := rfl

/-- **The table of an instance's configuration is never used** by `Config.resolve` (track
    compile-perf/checkfix; review A of the compile-perf merge, should-fix 3): `cfg` with any value of
    `trustedTable` resolves to the configuration `cfg` resolves to. -/
theorem Config.resolve_irrel (cfg : Config) (env : Environment)
    (t : Option (NameHashSet × NameHashSet)) :
    ({ cfg with trustedTable := t } : Config).resolve env = cfg.resolve env := by
  unfold Config.resolve
  rfl

/-- `Config.trustedIn` is `Config.trustedRaw` of the resolved configuration (no table read). -/
theorem Config.trustedIn_eq (cfg : Config) (env : Environment) :
    cfg.trustedIn env = (cfg.resolve env).trustedRaw :=
  Config.trusted_of_none _ (Config.resolve_table cfg env)

/-- `Config.resolvedExtra` does not depend on the table of `cfg`. -/
theorem Config.resolvedExtra_irrel (cfg : Config) (env : Environment)
    (t : Option (NameHashSet × NameHashSet)) :
    ({ cfg with trustedTable := t } : Config).resolvedExtra env = cfg.resolvedExtra env := by
  unfold Config.resolvedExtra
  rw [Config.resolve_irrel, Config.trustedRaw_irrel]

/-- For a configuration without table (every instance's), `Config.resolve` is its former definition
    (merged tree `34719a2b9`, and the base `6ac7bc07e` where `Config.trusted` was `Config.trustedRaw`):
    the decision through `Config.trusted`, `cfg` itself otherwise. -/
theorem Config.resolve_of_none (cfg : Config) (env : Environment) (h : cfg.trustedTable = none) :
    cfg.resolve env =
      if env.header.moduleNames.contains anyWFModule && cfg.trusted anyWFModule then
        { cfg with trustedPred := fun m => cfg.trustedPred m || anyWFVocab.contains m, trustedTable := none }
      else cfg := by
  rw [Config.trusted_of_none cfg h]
  unfold Config.resolve
  split
  · rfl
  · cases cfg
    simp only at h
    subst h
    rfl

/-- For a configuration without table, `Config.resolvedExtra` is its former definition (base `6ac7bc07e`). -/
theorem Config.resolvedExtra_of_none (cfg : Config) (env : Environment) (h : cfg.trustedTable = none) :
    cfg.resolvedExtra env =
      env.header.moduleNames.toList.filter fun m => cfg.trustedIn env m && !cfg.trusted m := by
  unfold Config.resolvedExtra Config.trustedIn
  rw [Config.trusted_of_none cfg h]

/-- Modules allowed as a whole (the CallDag programs `algs` are imported). -/
def Config.allowedWhole (cfg : Config) (algs : List String) (m : Name) : Bool :=
  let s := m.toString
  cfg.trusted m || s.startsWith "SafeCompCert.Libc" || cfg.allowedModule m ||
  algs.any (fun a => s == testing ++ a ++ "Src")

/-- Individually allowed constants (the CallDag programs `algs` are imported). -/
def Config.allowedAll (cfg : Config) (algs : List String) : List (Name × Name) :=
  cfg.allowedConsts ++ algs.flatMap fun a => programConsts (testing ++ a).toName

/-! ## Internal names in trusted modules

The checks on statements (shapes, pairs, correspondences, witnesses) skip compiler-generated
auxiliaries, recognised by their internal names (a component starting with `_`).  So that a
hand-written constant cannot hide behind such a name (`theorem _sneaky …`, `def Foo._aux …`, a
`private` declaration), every internal name declared in a trusted module must be a generated
auxiliary: `c ++ s` where `c` is a non-internal constant declared in the same module and `s` one of
the suffixes Lean generates (`_proof_N`, `_eq_N`, `_sizeOf_N`, `_sizeOf_inst`, `_sparseCasesOn_N`,
`_f`, `_sunfold`, `_unfold`, `_unsafe_rec`, `_default`, `_flat_ctor`, …), or the theorem
`I._sizeOf_N_eq` that Lean generates next to `I._sizeOf_N` for an auxiliary type of a nested
inductive `I` (`inductive Json | arr : List Json → Json …`; `isNestedSizeOfEq`: a theorem of the
exact generated type, `N ≥ 2` with the auxiliary recursor `I.rec_{N-1}`).  Private declarations
(`_private.…`) are rejected. -/

/-- The last components of the compiler-generated auxiliaries accepted in trusted modules. -/
def generatedSuffix (s : String) : Bool :=
  let fixed := ["_f", "_sunfold", "_unfold", "_unsafe_rec", "_default", "_flat_ctor",
    "_sizeOf_inst", "_rarg", "_redArg", "_cstage1", "_cstage2", "_neutral"]
  let numbered := ["_proof_", "_eq_", "_sizeOf_", "_sparseCasesOn_", "_closed_", "_lambda_",
    "_spec_", "_simp_", "_auxLemma_", "_cases_on_"]
  fixed.contains s || s == "_autoParam" || numbered.any fun pfx =>
    s.startsWith pfx && (s.drop pfx.length).toString.length > 0 &&
      -- digits, possibly in several groups (`_proof_1_1` from `decide +kernel`)
      (s.drop pfx.length).toString.all (fun c => c.isDigit || c == '_') &&
      ((s.drop pfx.length).toString.get 0).isDigit

/-- The constants of the module declaring `n`. -/
def sameModuleConsts (env : Environment) (n : Name) : Array Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleData[i.toNat]!.constNames
  | none => env.constants.map₂.foldl (fun acc c _ => acc.push c) #[]

/-- Is `n = pre ++ s` the theorem `I._sizeOf_N_eq` that Lean generates for a nested inductive
    `I = pre` (`numNested > 0`) of the module of `n`?  Required: `N ≥ 2` with the auxiliary
    recursor `I.rec_{N-1}` present (so `I._sizeOf_N` is the generated size function of the
    `(N-1)`-th auxiliary type, a name that cannot be declared by hand next to it), `n` a theorem,
    and its type exactly `∀ x : T, I._sizeOf_N x = @SizeOf.sizeOf T _ x`. -/
def isNestedSizeOfEq (env : Environment) (n pre : Name) (s : String) : Bool :=
  let mid := ((s.drop "_sizeOf_".length).dropEnd "_eq".length).toString
  let anchor := pre.str ("_sizeOf_" ++ mid)
  let shapeOk : Bool := match env.find? n with
    | some (.thmInfo t) => match t.type with
      | .forallE _ ty body _ =>
        body.isAppOfArity ``Eq 3 && body.appFn!.appFn!.appArg!.isConstOf ``Nat &&
        (match body.appFn!.appArg! with
          | .app f (.bvar 0) => f.isConst && f.constName! == anchor
          | _ => false) &&
        (let r := body.appArg!
         r.isAppOfArity ``SizeOf.sizeOf 3 && r.appArg! == .bvar 0 &&
           r.appFn!.appFn!.appArg! == ty)
      | _ => false
    | _ => false
  s.startsWith "_sizeOf_" && s.endsWith "_eq" && s.length > "_sizeOf__eq".length &&
    mid.all Char.isDigit && mid.toNat! ≥ 2 &&
    (match env.find? pre with
      | some (.inductInfo i) => i.numNested > 0
      | _ => false) &&
    (env.find? (pre.str s!"rec_{mid.toNat! - 1}") matches some (.recInfo _)) &&
    env.getModuleIdxFor? pre == env.getModuleIdxFor? n &&
    (env.find? anchor matches some (.defnInfo _)) &&
    env.getModuleIdxFor? anchor == env.getModuleIdxFor? n &&
    shapeOk

/-- Is `n = pre.eq` the theorem `I.brecOn.eq`/`I.brecOn_N.eq` that Lean generates for the
    structural recursor `pre = I.brecOn[_N]` of an inductive type `I` of the module of `n`?
    Required: `pre` an auxiliary recursor (`isAuxRecursor`: tagged when Lean generates it, not
    for a hand-written definition), `n` a theorem whose conclusion is an equation with
    left-hand side headed by `pre`. -/
def isBrecOnEq (env : Environment) (n pre : Name) (s : String) : Bool :=
  s == "eq" &&
  (match pre with
    | .str i b =>
      (b == "brecOn" || (b.startsWith "brecOn_" && b.length > "brecOn_".length &&
        (b.drop "brecOn_".length).toString.all Char.isDigit)) &&
      (env.find? i matches some (.inductInfo _)) &&
      env.getModuleIdxFor? i == env.getModuleIdxFor? n
    | _ => false) &&
  isAuxRecursor env pre && (env.find? pre matches some (.defnInfo _)) &&
  env.getModuleIdxFor? pre == env.getModuleIdxFor? n &&
  (match env.find? n with
    | some (.thmInfo t) =>
      let c := t.type.getForallBody
      c.isAppOfArity ``Eq 3 && c.appFn!.appArg!.getAppFn.isConstOf pre
    | _ => false)

/-- Is `n` a compiler-generated auxiliary of a constant declared in the same module?  A
    `_proof_…` auxiliary must moreover be used by its parent or by another auxiliary of the
    parent (a hand-written `c._proof_80` that nothing uses is not generated). -/
def isGeneratedAux (env : Environment) (n : Name) : Bool :=
  match n with
  | .str pre s =>
    isNestedSizeOfEq env n pre s ||
    generatedSuffix s && !pre.isAnonymous && !pre.isInternal && env.contains pre &&
      env.getModuleIdxFor? pre == env.getModuleIdxFor? n &&
      (!s.startsWith "_proof_" ||
        (sameModuleConsts env n).any fun c => c != n && pre.isPrefixOf c &&
          match env.find? c with
          | some ci => (ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants)).getD #[]).contains n
          | none => false)
  | _ => false

/-- The internal names of the modules satisfying `trusted` that are not generated auxiliaries. -/
def internalNameErrors (env : Environment) (trusted : Name → Bool) : Array String := Id.run do
  let mods := env.header.moduleNames
  let mut errs := #[]
  for i in [0:mods.size] do
    unless trusted mods[i]! do continue
    for n in env.header.moduleData[i]!.constNames do
      if n.isInternal && !isGeneratedAux env n then
        errs := errs.push s!"{n} in trusted module {mods[i]!}: an internal (or private) name that is \
          not a compiler-generated auxiliary"
  return errs

/-! ## Definitions-only trusted modules

The trusted vocabulary and specification files (`CsemTCBMem`, `NameIdent`, the `CD*Spec`, the
compression `*Spec` files, …) hold definitions only, so that a reader reviews definitions, not
proofs.  On the elaborated constants (whatever the modifiers or attributes of the source:
`private`, `protected`, `@[simp]`, …), every constant of such a module must be a definition, an
inductive type (with its constructors and recursors), or a theorem that Lean generates: a
projection of a `Prop` structure, `C.inj`/`C.injEq`/`C.sizeOf_spec` of a constructor `C`,
`I.brecOn`/`I.binductionOn` of an inductive predicate `I`, an equation lemma `d.eq_N`/`d.eq_def`
of a definition `d`, the unfolding lemma `I.brecOn.eq`/`I.brecOn_N.eq` of the structural recursor
of an inductive type `I` (generated for nested inductives; `isBrecOnEq`: `I.brecOn[_N]` an
auxiliary recursor, the theorem an equation headed by it), or a generated auxiliary (`internalNameErrors`); all of the same module.  No
other theorem, no axiom, no opaque constant. -/

/-- Is the inductive type of the constructor `c` a family of propositions? -/
def ctorOfPropType (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.ctorInfo d) => match env.find? d.induct with
    | some (.inductInfo i) => i.type.getForallBody.isProp
    | _ => false
  | _ => false

/-- Is `n` registered as a projection *and* the projection of a field of its structure (the
    registration alone can be forged by a metaprogram that adds projection information)? -/
def isRealProjection (env : Environment) (n : Name) : Bool :=
  match env.getProjectionFnInfo? n with
  | some info => match env.find? info.ctorName with
    | some (.ctorInfo c) =>
      env.getModuleIdxFor? c.induct == env.getModuleIdxFor? n &&
      match getStructureInfo? env c.induct with
      | some si => si.fieldInfo.any fun f => f.projFn == n
      | none => false
    | _ => false
  | none => false

/-- Is the theorem `n` one that Lean generates for a declaration of the same module? -/
def isGeneratedTheorem (env : Environment) (n : Name) : Bool :=
  isRealProjection env n || isGeneratedAux env n ||
  match n with
  | .str pre s =>
    let sameMod := env.getModuleIdxFor? pre == env.getModuleIdxFor? n
    sameMod && match env.find? pre with
      -- Lean generates none of these for a constructor of a family of propositions
      | some (.ctorInfo _) => !ctorOfPropType env pre && ["inj", "injEq", "sizeOf_spec"].contains s
      | some (.inductInfo _) => ["brecOn", "binductionOn", "ofNat_ctorIdx"].contains s
      | some (.defnInfo _) => s == "eq_def" || s == "eq_unfold" ||
          -- `I.brecOn.eq`, `I.brecOn_N.eq` of an inductive type `I` of the same module
          isBrecOnEq env n pre s ||
          (s.startsWith "eq_" && (s.drop 3).toString.length > 0 && (s.drop 3).toString.all Char.isDigit)
      | _ => false
  | _ => false

/-- The violations of the definitions-only rule in the modules satisfying `defOnly`. -/
def definitionsOnlyErrors (env : Environment) (defOnly : Name → Bool) : Array String := Id.run do
  let mods := env.header.moduleNames
  let mut errs := #[]
  for i in [0:mods.size] do
    unless defOnly mods[i]! do continue
    for n in env.header.moduleData[i]!.constNames do
      match env.find? n with
      | some (.thmInfo _) =>
        unless isGeneratedTheorem env n do
          errs := errs.push s!"theorem {n} in the definitions-only trusted module {mods[i]!}"
      | some (.axiomInfo _) => errs := errs.push s!"axiom {n} in the definitions-only trusted module {mods[i]!}"
      | some (.opaqueInfo _) => errs := errs.push s!"opaque {n} in the definitions-only trusted module {mods[i]!}"
      | _ => pure ()
  return errs

/-- Definitions of the modules satisfying `trusted` whose type is a proposition: a proof
    disguised as a definition (`def foo : 1 = 1 := rfl`).  Rejected in every trusted module. -/
def propDefErrors (trusted : Name → Bool) : MetaM (Array String) := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut errs := #[]
  for i in [0:mods.size] do
    unless trusted mods[i]! do continue
    for n in env.header.moduleData[i]!.constNames do
      if let some (.defnInfo d) := env.find? n then
        -- generated: `C._flat_ctor` of a `Prop` structure, the auxiliary recursors (`casesOn`,
        -- `recOn`, `below.casesOn`, …) of an inductive predicate of the same module
        let generated := isGeneratedAux env n ||
          (isAuxRecursor env n && env.getModuleIdxFor? n.getPrefix == env.getModuleIdxFor? n &&
            (env.find? n.getPrefix matches some (.inductInfo _)))
        if !generated && (← Meta.isProp d.type) then
          errs := errs.push s!"definition {n} in trusted module {mods[i]!} has a proposition as \
            type (a proof disguised as a definition)"
  return errs

/-! ## The traversal -/

structure Result where
  roots : Array Name
  trustedMods : Array Name
  algs : List String
  seen : Std.HashSet Name
  /-- Individually allowed constants reached. -/
  reached : Std.HashSet Name
  /-- Scope constants reached (not traversed). -/
  scopeReached : Std.HashSet Name
  /-- Axioms/opaque constants of trusted modules, missing extra roots. -/
  badDecl : Array String
  /-- (constant, module, mentioned by). -/
  bad : Array (Name × Name × Name)
  scopeErrs : Array String
  /-- `children env ci` of the constants the traversal expanded (for the scope check and the may-fail
      check, which need them again: track compile-perf/checks). -/
  children : Std.HashMap Name (Array Name) := {}

def run (env : Environment) (cfg : Config) : Result := Id.run do
  let mods := env.header.moduleNames
  let algs := mods.toList.filterMap cdAlgOfCsem
  let consts := cfg.allowedAll algs
  let okConst (m : Name) (n : Name) : Bool :=
    consts.any fun (m', c) => m == m' && c.isPrefixOf n
  -- `cfg.allowedWhole algs` of the modules met so far (it builds the module's name as a string and
  -- compares it with the `CD<Alg>Src` of every program): the same function, evaluated once per module
  let mut wholeMemo : NameMap Bool := {}
  -- roots: every constant of a trusted module
  let mut roots : Array Name := #[]
  let mut badDecl : Array String := #[]
  for i in [0:mods.size] do
    if cfg.trusted mods[i]! then
      for n in env.header.moduleData[i]!.constNames do
        roots := roots.push n
        match env.find? n with
        | some (.axiomInfo _) => badDecl := badDecl.push s!"axiom {n} in {mods[i]!}"
        | some (.opaqueInfo _) => badDecl := badDecl.push s!"opaque {n} in {mods[i]!}"
        | _ => pure ()
  -- internal names: only compiler-generated auxiliaries (the statement checks skip them)
  badDecl := badDecl ++ internalNameErrors env cfg.trusted
  -- definitions-only trusted modules
  badDecl := badDecl ++ definitionsOnlyErrors env (fun m => cfg.trusted m && defaultDefinitionsOnly m)
  -- every explicitly listed trusted module must be imported (otherwise it would be skipped)
  for m in cfg.trustedModules do
    unless mods.contains m do badDecl := badDecl.push s!"trusted module {m} is not imported"
  -- the constants of the statements outside the trusted modules
  for n in cfg.extraRoots do
    if env.contains n then roots := roots.push n
    else badDecl := badDecl.push s!"statement constant {n} not found"
  -- traversal
  let mut via : Std.HashMap Name Name := {}
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := roots
  let mut bad : Array (Name × Name × Name) := #[]
  let mut reached : Std.HashSet Name := {}
  let mut scopeReached : Std.HashSet Name := {}
  let mut kids : Std.HashMap Name (Array Name) := {}
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some m := modOf env n | continue  -- not imported: built-in
    if cfg.stop m then continue
    if scopeConsts.contains (m, n) then scopeReached := scopeReached.insert n; continue
    let whole ← match wholeMemo.find? m with
      | some b => pure b
      | none => do
        let b := cfg.allowedWhole algs m
        wholeMemo := wholeMemo.insert m b
        pure b
    if whole then pure ()
    else if okConst m n then reached := reached.insert n
    else
      bad := bad.push (n, m, via.getD n .anonymous)
      continue
    let some ci := env.find? n | continue
    let cs := children env ci
    kids := kids.insert n cs
    for c in cs do
      unless seen.contains c || via.contains c do via := via.insert c n
      unless seen.contains c do todo := todo.push c
  let trustedMods := mods.filter cfg.trusted
  let scopeErrs := scopeCheck env (children env) cfg.stop seen kids
  return { roots, trustedMods, algs, seen, reached, scopeReached, badDecl, bad, scopeErrs,
           children := kids }

/-- Logs the summary and the violations of the provenance traversal. -/
def report (cfg : Config) (r : Result) : CommandElabM Unit := do
  let scopeLine : MessageData := if cfg.reportScope then
      m!"\nScope constants reached (not traversed): \
        {(r.scopeReached.toList.map toString).mergeSort}; \
        premise position of {scopePremiseNames} checked"
    else m!""
  logInfo (m!"TcbProvenance: {r.roots.size} roots in {r.trustedMods.size} trusted modules \
    ({r.algs.length} programs{cfg.summaryExtra r.trustedMods}), {r.seen.size} constants visited.\n\
    Individually allowed constants reached: {(r.reached.toList.map toString).mergeSort}" ++ scopeLine)
  for d in r.badDecl do logError m!"TCB PROVENANCE VIOLATION: {d}"
  for (n, m, w) in r.bad do
    logError m!"TCB PROVENANCE VIOLATION: {n} (module {m}) is mentioned by {w}"
  for e in r.scopeErrs do logError m!"TCB SCOPE VIOLATION: {e}"

/-! ## Allocation that may fail (track malloc-mayfail, decision D5) -/

/-- The may-fail combinator of the trusted `LibcMallocMay` (below `LibcSpecMay.libcMay` and every
    `LibcSpecMay.withMayFail S`). -/
def mayFailConst : Name := `SafeCompCert.LibcMallocMay.MayFail

/-- The port's builtin `malloc`, whose semantics (`ExtcallMallocSem`) never fails. -/
def efMallocConst : Name := `CompCert.ExternalFunction.EF_malloc

/-- Does the type `e` end, after its `∀` binders, in an application of a bound variable (the
    motive of an eliminator: `motive t`)? -/
def resultHeadIsBound : Expr → Bool
  | .forallE _ _ b _ => resultHeadIsBound b
  | .mdata _ b => resultHeadIsBound b
  | b => b.getAppFn.isBVar

/-- The modules of the SafeC acceptance check (`SafeCAccept.accepts`, under the trusted
    `CsemTCB.SafeCAccepted`, premise of the any-client statements of `CsemTCBAny`; and, since track
    csd-r0, `VerifierWF.checkProgram`, `VerifierWF.Diagnostic`, under the trusted
    `CsemTCBAnyWF.SafeCAcceptedWF`, premise of the any-client statements): the WF
    checker and the front-end translation.  Module names come from the .olean headers. -/
def acceptanceModules : List Name :=
  [`SafeCompCert.VerifierWF, `SafeCompCert.VerifierWFCore, `SafeCompCert.SafeCAccept,
   `SafeCompCert.SafeSimplExpr, `SafeCompCert.SafeSimplLocals, `SafeCompCert.SafeCshmgen]

/-- The case-analysis auxiliaries that the may-fail check (`mallocMayErrors`) does not traverse:
    constants **declared in one of the `acceptanceModules`** that are recursors `I.rec`
    (`recInfo`), or registered by Lean as auxiliary recursors (`I.casesOn`, `I.recOn`, `I.brecOn`,
    `I.binductionOn`) or sparse case analyses (`f._sparseCasesOn_N`), with an eliminator's type
    (its result is the motive applied to arguments, `resultHeadIsBound`) and declared in the
    module of their prefix (`I`, `f`).  Matchers (`f.match_N`: the matcher extension accepts an
    entry for any name of that form from any module) and `noConfusion` are always traversed.

    Why a forged registration cannot hide a statement's program.  The registrations (Lean's
    `auxRecExt` and sparse-case-analysis tag extensions) are environment extensions that a
    metaprogram can write (reviews mallocmay-recheck1/2), by spellings the textual guard
    `tests/check_kernel_bypass.sh` does not cover (`#eval`, `elab`, `initialize`, state writes).
    Two facts carry the argument, not the guard: (1) the module of declaration of a constant is
    read from the .olean header and cannot be forged, so a registration outside the acceptance
    modules is ignored here; (2) the acceptance modules are not trusted code (they hold theorems
    and are edited by proof tracks), but the provenance traversal (`run`) admits from them only
    scope constants, not traversed and allowed only in premise position
    (`TcbScopeCheck.scopeCheck`, per premise): `SafeCAccept.accepts` (module `SafeCAccept`), under
    the scope premise `SafeCAccepted`, and `VerifierWF.checkProgram` (module `VerifierWF`) and
    `VerifierWF.Diagnostic` (module `VerifierWFCore`), under the scope premise `SafeCAcceptedWF`
    (track csd-r0; the third scope constant of that premise, `CsemDirect.LocalStore.checkProgram`,
    is declared outside the acceptance modules and gets no exemption here).  So the may-fail check
    reaches their constants only under one of the two scope premises, never through the program or
    library of a statement, and a skip there can only remove `EF_malloc` occurrences of the
    acceptance checks themselves. -/
def isCaseAnalysisAux (env : Environment) (n : Name) : Bool :=
  match modOf env n with
  | some m =>
    acceptanceModules.contains m &&
    match env.find? n with
    | some (.recInfo _) => true
    | some ci =>
      (isAuxRecursor env n || isCasesOnLike env n) && resultHeadIsBound ci.type &&
        (modOf env n.getPrefix == some m)
    | none => false
  | none => false

/-- The port's type of external specifications (a structure). -/
def extSpecConst : Name := `CompCert.ExtSpec

/-- The may-fail combinator (`LibcSpecMay.libcMay := withMayFail LibcSpec.libc`). -/
def withMayFailConst : Name := `SafeCompCert.LibcSpecMay.withMayFail

/-- Check R: the closed allowlist of trusted specification constructors whose full application is
    exempt as the specification argument of `withMayFail` (`rScan`), each with the module that must
    declare it (module-pinned, as the legacy names of `MallocLegacy`): the OID registry
    specification `OpenSSL.ObjRegistry.libcReg R` of `OpenSSL.ObjRegistrySpec` (track
    malloc-mayfail-oa; reviews oamay-review2 S1, oamay-recheck1 N1).  Adding a constructor is a gate
    change (coordinator's approval). -/
def mayCtorAllow : List (Name × Name) :=
  [(`SafeCompCert.OpenSSL.ObjRegistry.libcReg, `SafeCompCert.OpenSSL.ObjRegistrySpec)]

/-- The trusted libc specification modules, a closed list (check R does not count the allocation
    declarations they write to specify `malloc`, `calloc`, `realloc`). -/
def isLibcModule (m : Name) : Bool := SafeCompCert.Testing.MallocLegacy.libcModules.contains m

/-- The modules whose allocation declarations check R does not count: the libc specification
    (`isLibcModule`) and the modules of the SafeC acceptance check (`acceptanceModules`: their
    matchers on external functions, e.g. `VerifierWF.isStdPrintfDecl.match_1`, take `EF_external`
    of a pattern variable; reached only under the scope premises `SafeCAccepted` (through
    `SafeCAccept.accepts`) and `SafeCAcceptedWF` (through `VerifierWF.checkProgram`), see
    `isCaseAnalysisAux`).  Legacy code is exempted per constant (`mallocMayErrors`), not by module. -/
def allocExempt (m : Name) : Bool :=
  isLibcModule m || acceptanceModules.contains m

/-- The port's external-function constructors that take a name and a signature and whose
    semantics, for a name the port does not know, is the specification's
    (`builtinOrExternalSem`): `EF_external`, `EF_builtin`, `EF_runtime`. -/
def namedExtCtors : List Name :=
  [`CompCert.ExternalFunction.EF_external, `CompCert.ExternalFunction.EF_builtin,
   `CompCert.ExternalFunction.EF_runtime]

/-- The constants at which the traversal of `allocDeclIn` can answer `true`: `EF_malloc` and the
    `namedExtCtors`. -/
def isAllocHead (c : Name) : Bool := c == efMallocConst || namedExtCtors.contains c

/-- The traversal of `allocDeclIn` (the former body of `allocDeclIn`, unchanged). -/
def allocDeclInWalk (e : Expr) : Bool := Id.run do
  let mut todo : Array Expr := #[e]
  let mut seen : Std.HashSet Expr := {}
  while h : todo.size > 0 do
    let x := todo.back
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    match x with
    | .const c _ => if c == efMallocConst || namedExtCtors.contains c then return true
    | .app f a =>
      match f with
      | .app (.const c _) (.lit (.strVal s)) =>
        if namedExtCtors.contains c then
          if s == "malloc" || s == "calloc" || s == "realloc" then return true
          todo := todo.push a
        else todo := (todo.push f).push a
      | _ => todo := (todo.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | .mdata _ b => todo := todo.push b
    | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return false

/-- Does `e` contain an allocation declaration (check R): the builtin `EF_malloc`, or
    `EF_external`/`EF_builtin`/`EF_runtime` applied to the string literal `"malloc"`, `"calloc"`
    or `"realloc"`, or to anything but a string literal (a name not written as a literal is
    taken as an allocation)?  The traversal `allocDeclInWalk` answers `true` only at a node
    `.const c _` of `e` with `isAllocHead c` (alone, or as the head of `c "<literal>"`), so it is
    run only when some constant of `e` (`getUsedConstants`, which lists every `.const` of `e`) is
    one: otherwise its answer is `false` (track compile-perf/checks: an exact prefilter, the
    traversal is interpreted and most definition bodies hold no external function). -/
def allocDeclIn (e : Expr) : Bool :=
  e.getUsedConstants.any isAllocHead && allocDeclInWalk e

/-- Is the type `t`, up to the unfolding of definitions at its head, an application of one of the
    constants `cs`? -/
def typeHeadIn (env : Environment) (cs : List Name) (t : Expr) : Bool := Id.run do
  let mut t := t
  for _ in [0:16] do
    t := t.consumeMData.headBeta
    match t.getAppFn with
    | .const c ls =>
      if cs.contains c then return true
      match env.find? c with
      | some (.defnInfo d) => t := (d.value.instantiateLevelParams d.levelParams ls).beta t.getAppArgs
      | _ => return false
    | _ => return false
  return false

/-- Is the type `t` the external specification type `CompCert.ExtSpec`? -/
def isExtSpecType (env : Environment) (t : Expr) : Bool := typeHeadIn env [extSpecConst] t

/-- The program-like types of check R: C programs, environments, function definitions,
    functions, global definitions, and the libraries of the any-client statements. -/
def progTypeConsts : List Name :=
  [`CompCert.CProgram, `CompCert.CsyntaxProgram, `CompCert.CGenv, `CompCert.CFundef,
   `CompCert.CFundefC, `CompCert.Function, `CompCert.Program, `CompCert.Genv, `CompCert.Globdef,
   `SafeCompCert.CsemTCB.CLib, `SafeCompCert.CsemTCB.CFunDef, `SafeCompCert.CsemTCB.CGlobDef]

/-- Does the type `t` mention a program-like type (`progTypeConsts`)? -/
def mentionsProgType (t : Expr) : Bool :=
  (t.find? fun x => match x with | .const c _ => progTypeConsts.contains c | _ => false).isSome

/-- Is the type `t` a type of C code values (check R): after its `∀` binders, a program-like type
    (`progTypeConsts`, up to head unfolding), or a `List`, `Option`, `Array` or product of such?
    (A structure that only mentions a program-like type in a field, a law family, a predicate,
    is not.) -/
partial def isCodeType (env : Environment) (t : Expr) : Bool := Id.run do
  let mut r := t
  while true do
    match r.consumeMData with
    | .forallE _ _ b _ => r := b
    | _ => break
  let r' := r.consumeMData.headBeta
  if typeHeadIn env progTypeConsts r' then return true
  match r'.getAppFn with
  | .const c _ =>
    if [``List, ``Option, ``Array, ``Prod].contains c then
      return r'.getAppArgs.any (isCodeType env)
    return false
  | _ => return false

/-- The constructors of C code: a function definition with a body, a function.  An argument that
    writes them holds new code, whatever the constants it uses. -/
def codeCtors : List Name := [`CompCert.CFundef.Internal, `CompCert.Function.mk]

/-- Is the binder type `t` a *data* type (check R): neither a sort (a type argument) nor a type
    whose codomain, after its `∀` binders, is `Prop` (a predicate: a precondition, a
    postcondition)? -/
def isDataBinder (t : Expr) : Bool := Id.run do
  let t := t.consumeMData
  if t.isSort then return false
  let mut r := t
  while true do
    match r.consumeMData with
    | .forallE _ _ b _ => r := b
    | _ => break
  return !(r.consumeMData.isProp)

/-- The arity of the constant `c` (number of leading `∀` binders of its type). -/
def constArity (env : Environment) (c : Name) : Nat := Id.run do
  let some ci := env.find? c | return 0
  let mut t := ci.type
  let mut n := 0
  while true do
    match t.consumeMData with
    | .forallE _ _ b _ => n := n + 1; t := b
    | _ => break
  return n

/-- Does the specification `e` reduce syntactically to `LibcSpecMay.withMayFail _`, by unfolding
    the definitions at its head and beta-reduction only (check R)?  `LibcSpecMay.libcMay` and an
    alias of it do; `LibcSpec.libc`, a bound variable, an `if` whatever its branches, do not. -/
def isMaySpec (env : Environment) (e : Expr) : Bool := Id.run do
  let mut e := e
  for _ in [0:64] do
    e := e.consumeMData.headBeta
    match e.getAppFn with
    | .const c ls =>
      if c == withMayFailConst then return e.getAppNumArgs ≥ 1
      match env.find? c with
      | some (.defnInfo d) => e := (d.value.instantiateLevelParams d.levelParams ls).beta e.getAppArgs
      | _ => return false
    | _ => return false
  return false

/-- The positions of the arguments of the application `c args` whose binder type, instantiated
    with the previous arguments, satisfies `p`. -/
def argPositionsWhere (env : Environment) (p : Expr → Bool) (c : Name) (ls : List Level)
    (args : Array Expr) : Array Nat := Id.run do
  let some ci := env.find? c | return #[]
  let mut ty := ci.type.instantiateLevelParams ci.levelParams ls
  let mut out : Array Nat := #[]
  for h : i in [0:args.size] do
    match ty.consumeMData with
    | .forallE _ t b _ =>
      if p t then out := out.push i
      ty := b.instantiate1 args[i]
    | _ => return out
  return out

/-- Zeta- and beta-reduction of `e` (check R): `let` values and `letFun` (`have`) are
    instantiated, and every application whose head is a `fun` is beta-reduced, so a program or a
    specification bound by a `let` or passed to a `fun` is seen at its statement head. -/
partial def zetaBeta (fuel : Nat) (e : Expr) : Expr :=
  if fuel = 0 then e else
  e.replace fun x => match x with
    | .letE _ _ v b _ => some (zetaBeta (fuel - 1) (b.instantiate1 v))
    | .app .. =>
      let f := x.getAppFn
      if f.isLambda then some (zetaBeta (fuel - 1) x.headBeta)
      else if f.isConstOf ``letFun && x.getAppNumArgs == 4 then
        let args := x.getAppArgs
        some (zetaBeta (fuel - 1) ((Expr.app args[3]! args[2]!).headBeta))
      else none
    | _ => none

/-- The context of the occurrence scan of check R. -/
structure RCtx where
  env : Environment
  /-- constants whose type mentions `ExtSpec` -/
  specy : Std.HashSet Name
  /-- definitions that fix, compute or constrain a never-fail specification over a parameter -/
  nf : Std.HashSet Name
  /-- the program arguments of an occurrence count (`mallocMayErrors`) -/
  countsArgs : Array Expr → Bool
  /-- the scanned item (type and body) counts -/
  itemCounts : Bool

/-- The occurrence scan of check R in the expression `v` (zeta- and beta-reduced by the caller);
    for a definition body (`isDef`), its outer `fun` binders are its parameters.  Each
    application is taken as a whole (head and arguments; its partial spines are not visited).
    At an application `c args` (depth `d` under the binders of the body):
    * the *specification arguments*: binder type `ExtSpec` (instantiated with the previous
      arguments, so `Prod.mk`, `id` and structure constructors count); the *program arguments*:
      every other argument whose binder type is a data type (`isDataBinder`: not a type argument,
      not a predicate);
    * violation (i): a specification argument that does not reduce to `withMayFail _` while the
      program arguments count (`countsArgs`); (ii) `c` in `nf` and the program arguments count;
      (iii) a specification argument that does not reduce to `withMayFail _` and is not a
      parameter of type `ExtSpec` of the definition (or `c` in `nf`), a program argument bound
      inside the item (by a `∀`, `∃`, `fun`), and the item counts; (iv) the same specification
      condition on a partial application (fewer arguments than the arity of `c`: a never-fail
      statement head passed unapplied, `allOf (CSem_* LibcSpec.libc) ls`), or a constant of `nf`
      passed as an argument (`id stmtOf L`), when the item counts;
    * mark (the definition is a statement head that fixes, computes or constrains a never-fail
      specification): a specification argument as in (iii), or `c` in `nf`, with a program
      argument that refers to a parameter of the definition or in a partial application
      (`def stmtLibc := CSem_fun_safe_any LibcSpec.libc`), or a constant of `nf` unapplied.
    **Exemption (track malloc-mayfail-oa, coordinator-approved fix of review oamay-review1 M1,
    module-pinned after oamay-review2 S1 / oamay-recheck1 N1):** the specification argument of
    `LibcSpecMay.withMayFail` is not itself an occurrence *only* when it is a full application of a
    constructor of the closed allowlist `mayCtorAllow` declared in its expected module (the trusted
    specification constructor `OpenSSL.ObjRegistry.libcReg` of `OpenSSL.ObjRegistrySpec`); that head neither violates nor marks,
    and its arguments are scanned as every other expression (rules (i)–(iv) included, so a program
    or a never-fail statement among them is still reported).  `withMayFail S` gives `malloc`,
    `calloc`, `realloc` their may-fail semantics whatever `S` (`ofTable mayTable S`), so
    `withMayFail (libcReg R)` with `R` bound in the statement is a may-fail specification.  Every
    other specification argument of `withMayFail` (a definition of `nf`, an application computing a
    specification from a program, inline or through a named constant) is checked as anywhere else.
    Returns `(violation, mark)`. -/
def rScan (c : RCtx) (v : Expr) (isDef : Bool) : Bool × Bool := Id.run do
  -- the exempt argument of `withMayFail`: a full application of an allowlisted constructor
  let allowedArg (a : Expr) : Bool :=
    let a := a.consumeMData
    match a.getAppFn with
    | .const h _ => mayCtorAllow.any (fun (n, m) => n == h && modOf c.env h == some m) &&
        a.getAppNumArgs == constArity c.env h
    | _ => false
  let env := c.env
  let mut body := v
  let mut outer : Array Bool := #[]
  if isDef then
    while true do
      match body with
      | .lam _ t b _ => outer := outer.push (isExtSpecType env t); body := b
      | .mdata _ b => body := b
      | _ => break
  let k := outer.size
  let mut viol := false
  let mut mark := false
  -- `prot`: the exempt specification argument of `withMayFail` (an allowlisted constructor applied)
  let mut todo : Array (Expr × Nat × Bool) := #[(body, 0, false)]
  let mut seen : Std.HashSet (Expr × Nat × Bool) := {}
  while h : todo.size > 0 do
    let (x, d, prot) := todo.back
    todo := todo.pop
    if seen.contains (x, d, prot) then continue
    seen := seen.insert (x, d, prot)
    match x with
    | .app .. =>
      let fn := x.getAppFn
      let args := x.getAppArgs
      let underMay := fn.isConstOf withMayFailConst
      unless fn.isConst do todo := todo.push (fn, d, false)
      for a in args do
        todo := todo.push (a, d, underMay && allowedArg a)
        -- (iv) a constant of `nf` passed as an argument
        if let .const ac _ := a.consumeMData then
          if c.nf.contains ac && c.itemCounts then viol := true
      if prot then continue
      let .const h ls := fn | continue
      let isNf := c.nf.contains h
      let quick := c.specy.contains h || args.any (·.isConstOf extSpecConst)
      if !quick && !isNf then continue
      let pos := if quick then argPositionsWhere env (isExtSpecType env) h ls args else #[]
      if pos.isEmpty && !isNf then continue
      let pp := (argPositionsWhere env isDataBinder h ls args).filter (!pos.contains ·)
      let prog : Array Expr := pp.map (args[·]!)
      let isParam (e : Expr) : Bool := match e.consumeMData with
        | .bvar i => d ≤ i && i - d < k && outer[k - 1 - (i - d)]!
        | _ => false
      let inner (e : Expr) : Bool := (List.range d).any (e.hasLooseBVar ·)
      let outerRef (e : Expr) : Bool := e.looseBVarRange > d
      let notMay := pos.filter fun i => !isMaySpec env args[i]!
      let fixed := notMay.any (fun i => !isParam args[i]!) || isNf
      if (!notMay.isEmpty || isNf) && c.countsArgs prog then viol := true
      if fixed && c.itemCounts && prog.any inner then viol := true
      let partialApp := args.size < constArity env h
      if fixed && c.itemCounts && partialApp then viol := true
      if fixed && (partialApp || prog.any outerRef) then mark := true
      if viol && mark then break
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push (t, d, false)).push (b, d + 1, false)
    | .letE _ t w b _ => todo := ((todo.push (t, d, false)).push (w, d, false)).push (b, d + 1, false)
    | .mdata _ b => todo := todo.push (b, d, prot)
    | .proj _ _ b => todo := todo.push (b, d, false)
    -- a constant of `nf` unapplied (an argument, or the whole body: `def stmt2 := stmtOf`)
    | .const cc _ => if c.nf.contains cc then mark := true
    | _ => pure ()
  return (viol, mark)

/-- The may-fail check: no theorem of a trusted module (and no extra root) states a property over
    an external specification with allocation that may fail (`LibcSpecMay.libcMay`,
    `LibcSpecMay.withMayFail S`, any constant whose definition reaches `LibcMallocMay.MayFail`) of
    a program that contains the builtin `EF_malloc` (a program extracted without
    `--malloc-may-fail`, whose `malloc` calls never fail whatever the specification).  One forward
    traversal from the roots (the types of the roots; the types and, for definitions, the bodies
    of the reached constants; inductive types: the types of their constructors; stopping at
    `defaultStop`, whatever the instance's `stop`; the case-analysis auxiliaries that Lean
    generates, `isCaseAnalysisAux`, are not traversed), then the constants that reach `MayFail`
    and those that reach `EF_malloc`, by two backward searches; a root in both sets is a
    violation.  The skipped case-analysis auxiliaries (`isCaseAnalysisAux`: recursors, `casesOn`
    and the like, sparse case analyses, each with an eliminator's type, declared in the modules of
    the SafeC acceptance check; recognised by Lean's registrations *and* by their module and type,
    since a registration alone can be forged by a metaprogram) enumerate the constructors of the
    type they analyse, `EF_malloc` among them for
    `ExternalFunction`, without holding a program: the SafeC acceptance check under
    `SafeCAccepted` (premise of every any-client statement) case-splits on external functions
    (`VerifierWF.isStdPrintfDecl._sparseCasesOn_2`, `checkExternal._sparseCasesOn_1`).

    **What the check relies on (a discipline, not a guarantee).**  The trusted programs and
    libraries are constructor data in definitions outside `CompCert.*`: an `EF_malloc` is written
    as the constructor in a definition body, which the traversal reaches.  The generated
    `<Mod>Src` modules satisfy this by construction (checked byte for byte by
    `tests/extract/check_generated.sh`); a trusted text that denotes its program otherwise is the
    reviewers' to reject.  **Limits** (not seen by the check):
    * B2: an `EF_malloc` computed by a function of the port: the traversal does not enter
      `CompCert.*` (`defaultStop`; e.g. a program obtained in the statement by running the port's
      s-expression loader `CompCert.Load.decExtFun`);
    * B3: an `EF_malloc` denoted without the constructor being written: the traversal does not
      enter theorem values (proofs) and stops at `Init`, `Std`, `Lean` too, so
      `Classical.epsilon` over a predicate that excludes every other constructor, or
      `Classical.choose` of a theorem whose proof uses `EF_malloc`, is not seen (review
      mallocmay-recheck2-1).
    Conservative: a statement that mentions a may-fail specification and, elsewhere, an
    `EF_malloc` program is rejected too.

    **Check R** (track malloc-default: allocation may fail by default since 2026-10-30), per
    occurrence.  An *allocation declaration* is an `EF_malloc`, or an `EF_external`,
    `EF_builtin` or `EF_runtime` of `"malloc"`, `"calloc"`, `"realloc"` or of a name that is not a
    string literal (`allocDeclIn`), written in the body of a definition or of an opaque constant,
    except in the libc specification modules (`MallocLegacy.libcModules`, a closed list) and the
    acceptance modules (`allocExempt`).  *Legacy code* is exempted per constant, not by module:
    the constants of `MallocLegacy.legacyConsts` (the program `<Mod>.p` of every legacy program,
    the hand-built legacy libraries `legacyLibs`), each only when declared in its expected module
    (read from the .olean header), everything they reach (a legacy constant makes all the code it
    reaches legacy for the whole environment; their content is pinned by the gate), and the
    program-like definitions that alias them (write no allocation declaration and use only legacy
    code, the vocabulary, theorems and constants that reach no new code).  The in-flight
    placeholders (`inFlightConsts`) confer no exemption: such a constant, if present, is a
    violation.  *New code* is a code constructor (`CFundef.Internal`, `Function.mk`), a
    definition, opaque constant or constructor whose type is a type of C code values
    (`isCodeType`) outside legacy code and the vocabulary (`CompCert.*`, `Init`, `Std`, `Lean`,
    `CsemTCB`, the libc and acceptance modules), or a constant that reaches one (not through
    theorems).  The program arguments of an occurrence *count* when one writes an allocation
    declaration, or when one reaches an allocation declaration (legacy or not) and one holds new
    code; so a library or program built from a legacy one and new code, named or written in the
    statement (`{ HSLib with funs := HSLib.funs ++ [f] }`, `withFuns [f]`,
    `{ HS.p with progDefs := … }`, a new function run in a legacy program), counts.  The types of
    the roots and of the reached constants and the bodies of the reached definitions are zeta- and
    beta-reduced (`zetaBeta`) and scanned (`rScan`).  At an application whose head has arguments
    of type `CompCert.ExtSpec` (binder type instantiated with the previous arguments: the
    statement heads `CSem_*` of `CsemTCB`, the port's semantics, a wrapper with an `ExtSpec`
    parameter, `Prod.mk`, `id`, a structure constructor), if its program arguments (every other
    argument of a data type: not a type argument, not a predicate) count, every specification
    argument must reduce syntactically to `LibcSpecMay.withMayFail _` (`isMaySpec`: head unfolding
    and beta only), else the root that contains or reaches the occurrence is a violation.  So
    `CSem_* libcMay P ∧ CSem_* LibcSpec.libc P`, `libcMay = libcMay → CSem_* LibcSpec.libc P`, a
    specification `if c then LibcSpec.libc else withMayFail S`, a program bound by a `let` or a
    beta-redex, a decoy legacy program argument next to the new code, are rejected.  A program
    bound inside the statement (`∀ q, q = P → CSem_* … q`, `∃ q, q = P ∧ …`) with a specification
    that does not reduce to `withMayFail _` is rejected when the statement counts; so is a
    never-fail statement head passed unapplied (`allOf stmtOf ls`, `id stmtOf L`).  A definition
    that fixes, computes or constrains a never-fail specification over a program parameter (`def
    stmt (q) := CSem_fun_safe LibcSpec.libc q …`, a partial application of a statement head, and
    transitively its wrappers) is a statement head too (`nf`).  A definition that fixes the program
    and takes the specification as a parameter is rejected whatever its argument (state over the
    specification directly).
    Limit R1 (not seen by check R): (a) an allocation declaration or a specification computed by a function of the CompCert port (the traversal does not enter `CompCert.*`; e.g. an `ExternalFunction` decoded by the port's s-expression loader `CompCert.Load.decExtFun`), or denoted without its constructor being written in a definition or opaque body (theorem statements and proofs are not read as declarations; e.g. `Classical.choice` of a theorem proved from `EF_malloc`); (b) a never-fail statement obtained by combining roots (check R reads each root alone), e.g. a generic `∀ q, Good q → CSem_* LibcSpec.libc q …` whose hypothesis `Good` mentions no code, together with another root proving `Good P` for a non-legacy program. These cases are known-limit controls, accepted, of `tests/calldag/malloc_may_negative.lean` (`limit_port`, `limit_hidden`, `limit_generic` with `limit_good`).
    Returns the violations and the number of roots and of constants visited. -/
def mallocMayErrors (env : Environment) (trusted : Name → Bool) (extra : List Name)
    (known : Std.HashMap Name (Array Name) := {}) : Array String × Nat × Nat := Id.run do
  let mods := env.header.moduleNames
  let mut roots : Array (Name × Name) := #[]
  for i in [0:mods.size] do
    if trusted mods[i]! then
      for n in env.header.moduleData[i]!.constNames do
        if let some (.thmInfo _) := env.find? n then roots := roots.push (n, mods[i]!)
  for n in extra do
    if env.contains n then roots := roots.push (n, (modOf env n).getD env.mainModule)
  -- forward traversal, recording the reverse edges
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := roots.map (·.1)
  let mut rev : Std.HashMap Name (Array Name) := {}
  -- check R: the traversed constants (type, and body of definitions and opaque constants), the
  -- definitions that write a counted allocation declaration, the constants whose type mentions
  -- `ExtSpec`
  let mut items : Std.HashMap Name (Array Expr) := {}
  let mut allocDefs : Array Name := #[]
  let mut specy : Std.HashSet Name := {}
  -- `allocDeclIn` of the bodies computed here, reused by `progDefs` (the same bodies)
  let mut allocMemo : Std.HashMap Name Bool := {}
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    -- (exact prefilter: the `find?` holds only if `extSpecConst` is a constant of the type)
    if ci.type.getUsedConstants.contains extSpecConst &&
        (ci.type.find? (·.isConstOf extSpecConst)).isSome then specy := specy.insert n
    let m := (modOf env n).getD env.mainModule
    if defaultStop m then continue
    if isCaseAnalysisAux env n then continue
    let value? : Option Expr := match ci with
      | .defnInfo d => some d.value
      | .opaqueInfo d => some d.value
      | _ => none
    match value? with
    | some v =>
      items := items.insert n #[ci.type, v]
      if !allocExempt m then
        let a := allocDeclIn v
        allocMemo := allocMemo.insert n a
        if a then allocDefs := allocDefs.push n
    | none => items := items.insert n #[ci.type]
    -- (`known`: `children env ci` computed by the provenance traversal, `Result.children`)
    let cs := match known.get? n with
      | some ks => ks
      | none => children env ci
    for c in cs do
      rev := rev.insert c ((rev.getD c #[]).push n)
      unless seen.contains c do todo := todo.push c
  -- backward searches
  let backFrom (ts : Array Name) : Std.HashSet Name := Id.run do
    let mut out : Std.HashSet Name := {}
    let mut todo : Array Name := ts
    while h : todo.size > 0 do
      let n := todo.back
      todo := todo.pop
      if out.contains n then continue
      out := out.insert n
      for c in rev.getD n #[] do
        unless out.contains c do todo := todo.push c
    return out
  let toMay := backFrom #[mayFailConst]
  let toMalloc := backFrom #[efMallocConst]
  let toAlloc := backFrom allocDefs
  -- check R, legacy code: the listed legacy constants (`MallocLegacy.legacyConsts`), each only
  -- when declared in its expected module (read from the .olean header), everything they reach,
  -- and the program-like definitions that write no allocation declaration and use no new code
  -- (fixpoint).  The in-flight placeholders confer no exemption.
  let vocab (c : Name) : Bool := match modOf env c with
    | some m => defaultStop m || m == `SafeCompCert.CsemTCB || m == `SafeCompCert.CsemTCBAny ||
        m == `SafeCompCert.CsemTCBAnyWF ||
        acceptanceModules.contains m ||
        isLibcModule m
    | none => false
  let mut legacy : Std.HashSet Name := {}
  let mut lq : Array Name := (SafeCompCert.Testing.MallocLegacy.legacyConsts.filter fun (c, m) =>
    env.contains c && modOf env c == some m).toArray.map (·.1)
  while h : lq.size > 0 do
    let n := lq.back
    lq := lq.pop
    if legacy.contains n || vocab n then continue
    legacy := legacy.insert n
    if let some ci := env.find? n then
      for c in children env ci do
        unless legacy.contains c do lq := lq.push c
  -- new code (base): a code constructor (`codeCtors`), or a definition, opaque constant or
  -- constructor outside `L` and the vocabulary whose type mentions a program-like type
  let isThm (c : Name) : Bool := match env.find? c with | some (.thmInfo _) => true | _ => false
  let progTyped (c : Name) : Bool := match env.find? c with
    | some (.defnInfo d) => isCodeType env d.type
    | some (.opaqueInfo d) => isCodeType env d.type
    | some (.ctorInfo d) => isCodeType env d.type
    | _ => false
  -- (the part of the test that does not depend on `L`, evaluated once: `codeCtors c || (!L c && !vocab c &&
  -- progTyped c)` is `(codeCtors c || (!vocab c && progTyped c)) && (codeCtors c || !L c)`, so `newBase L` has the
  -- same elements in the same order as the filter of `seen.toArray` by the whole test)
  let baseCands : Array Name := seen.toArray.filter fun c =>
    codeCtors.contains c || (!vocab c && progTyped c)
  let newBase (L : Std.HashSet Name) : Array Name := baseCands.filter fun c =>
    codeCtors.contains c || !L.contains c
  -- the constants that reach one of `ts` through types and bodies, not through theorems (proofs
  -- and statements are not code) nor through `L`
  let reachingSkip (L : Std.HashSet Name) (ts : Array Name) : Std.HashSet Name := Id.run do
    let mut out : Std.HashSet Name := {}
    let mut todo : Array Name := ts
    while h : todo.size > 0 do
      let n := todo.back
      todo := todo.pop
      if out.contains n then continue
      out := out.insert n
      for c in rev.getD n #[] do
        unless out.contains c || isThm c || L.contains c || vocab c do todo := todo.push c
    return out
  let r0 := reachingSkip legacy (newBase legacy)
  -- the program-like definitions that alias legacy code (`def ge := globalenv tp`, an alias of a
  -- legacy library): no allocation declaration written, and every constant used is legacy, of
  -- the vocabulary (not a code constructor), a theorem, or reaches no new code
  let progDefs : Array (Name × Expr) := items.toArray.filterMap fun (n, _) =>
    match env.find? n with
    | some (.defnInfo d) =>
      -- `allocDeclIn d.value`, read from `allocMemo` when the forward traversal computed it (same body)
      let a := match allocMemo.get? n with
        | some a => a
        | none => allocDeclIn d.value
      if isCodeType env d.type && !a then some (n, d.value) else none
    | _ => none
  let mut changed := true
  while changed do
    changed := false
    for (n, v) in progDefs do
      if legacy.contains n then continue
      if v.getUsedConstants.all fun c => legacy.contains c || isThm c || !r0.contains c ||
          (vocab c && !codeCtors.contains c) then
        legacy := legacy.insert n
        changed := true
  let newR := reachingSkip legacy (newBase legacy)
  let reachesAlloc (e : Expr) : Bool := e.getUsedConstants.any toAlloc.contains
  let isNewCode (c : Name) : Bool := codeCtors.contains c || newR.contains c
  let newCodeIn (e : Expr) : Bool := e.getUsedConstants.any isNewCode
  -- the program arguments of an occurrence count when one writes an allocation declaration, or
  -- when one reaches an allocation declaration (legacy or not) and one holds new code
  let countsArgs (as : Array Expr) : Bool :=
    as.any allocDeclIn || (as.any reachesAlloc && as.any newCodeIn)
  -- an item counts when it writes an allocation declaration, or reaches one and holds new code
  let counts (e : Expr) : Bool := allocDeclIn e || (reachesAlloc e && newCodeIn e)
  -- the zeta- and beta-reduced items, computed when an item is scanned (`normMemo` below), not for every
  -- item: `normalized n = (items.get? n).map (·.map (zetaBeta 64))` (`zetaBeta` is a pure function)
  let normalized (n : Name) : Option (Array Expr) := (items.get? n).map (·.map (zetaBeta 64))
  let mentions (nf : Std.HashSet Name) (n : Name) : Bool :=
    match items.get? n with
    | none => false
    | some es => es.any fun e =>
      -- (exact prefilter: the `find?` holds only at a `.const c` of `e`, listed by `getUsedConstants`)
      e.getUsedConstants.any (fun c => c == extSpecConst || specy.contains c || nf.contains c) &&
      (e.find? fun x => match x with
        | .const c _ => c == extSpecConst || specy.contains c || nf.contains c
        | _ => false).isSome
  let scanItem (nf : Std.HashSet Name) (n : Name) (norm : Option (Array Expr)) : Bool × Bool :=
    match norm with
    | none => (false, false)
    | some es =>
      let ctx : RCtx := { env, specy, nf, countsArgs, itemCounts := es.any counts }
      let isDef := match env.find? n with | some (.defnInfo _) => true | _ => false
      -- the type is scanned as a statement; the body of a definition with its parameters
      let r1 := rScan ctx es[0]! false
      let r2 := if h : 1 < es.size then rScan ctx es[1] isDef else (false, false)
      (r1.1 || r2.1, isDef && r2.2)
  -- the definitions that fix, compute or constrain a never-fail specification (fixpoint)
  let mut nf : Std.HashSet Name := {}
  let mut work : Array Name := items.toArray.filterMap fun (n, _) =>
    if mentions {} n then some n else none
  let cands := work
  -- `normMemo`: the values of `normalized` computed so far
  let mut normMemo : Std.HashMap Name (Array Expr) := {}
  while h : work.size > 0 do
    let n := work.back
    work := work.pop
    if nf.contains n then continue
    let norm := match normMemo.get? n with
      | some es => some es
      | none => normalized n
    if let some es := norm then normMemo := normMemo.insert n es
    if (scanItem nf n norm).2 then
      nf := nf.insert n
      for c in rev.getD n #[] do work := work.push c
  -- the items with a violating occurrence
  let mut viol : Array Name := #[]
  let mut checked : Std.HashSet Name := {}
  for n in cands ++ (nf.toArray.foldl (fun acc d => acc ++ rev.getD d #[]) #[]) do
    if checked.contains n then continue
    checked := checked.insert n
    let norm := match normMemo.get? n with
      | some es => some es
      | none => normalized n
    if (scanItem nf n norm).1 then viol := viol.push n
  let toViol := backFrom viol
  let violSet : Std.HashSet Name := viol.foldl (·.insert ·) {}
  let mut errs : Array String := #[]
  for (n, m) in roots do
    if toMay.contains n && toMalloc.contains n then
      errs := errs.push s!"{n} (module {m}) states a property over an allocation that may fail \
        (it reaches {mayFailConst}) of a program containing the builtin {efMallocConst} (whose \
        calls never fail): extract the program without the never-fail encoding"
    if toViol.contains n then
      -- a violating item below the root, for the message
      let culprit := Id.run do
        let mut q : Array Name := #[n]
        let mut vis : Std.HashSet Name := {}
        while h : q.size > 0 do
          let x := q.back
          q := q.pop
          if violSet.contains x then return x
          if vis.contains x then continue
          vis := vis.insert x
          if let some ci := env.find? x then
            for c in children env ci do
              if toViol.contains c then q := q.push c
        return n
      -- the counted constants mentioned by the culprit, for the message (at most three)
      let used := (((normalized culprit).getD #[]).foldl (fun acc e => acc ++ e.getUsedConstants) #[])
      let cs := ((used.filter toAlloc.contains).toList.eraseDups.take 3)
      let ns := ((used.filter isNewCode).toList.eraseDups.take 3)
      errs := errs.push s!"{n} (module {m}) states a property over a specification that does not \
        reduce to LibcSpecMay.withMayFail _ (in {culprit}) of a program or library that declares \
        an allocation (EF_malloc, or malloc, calloc, realloc as externals) and is not legacy code \
        of MallocLegacy (allocation through {cs} or written; new code {ns}): state it over \
        LibcSpecMay.libcMay or LibcSpecMay.withMayFail S (check R)"
  -- the in-flight placeholders reserve names only: a constant under one of them is refused
  for c in SafeCompCert.Testing.MallocLegacy.inFlightConsts do
    if env.contains c then
      errs := errs.push s!"{c} (module {(modOf env c).getD env.mainModule}) is an in-flight \
        placeholder of MallocLegacy, which reserves the name only: convert its entry (pinned \
        copy, MallocLegacy.lean, coordinator's approval) before declaring it (check R)"
  return (errs, roots.size, seen.size)

/-- The trusted modules of the may-fail specification, definitions only (checked on the
    environment by `checkMallocMayOf` when they are imported; allowed as a whole as
    `SafeCompCert.Libc*` by the provenance traversal, so not covered by `definitionsOnly` of a
    configuration). -/
def mayFailSpecModules : List Name := [`SafeCompCert.LibcMallocMay, `SafeCompCert.LibcSpecMay]

/-- Logs the may-fail check of the trusted modules `trusted` and the extra roots `extra`. -/
def checkMallocMayOf (trusted : Name → Bool) (extra : List Name := [])
    (known : Std.HashMap Name (Array Name) := {}) : CommandElabM Unit := do
  let env ← getEnv
  let (errs, nRoots, nSeen) := mallocMayErrors env trusted extra known
  logInfo m!"MallocMayFail: {nRoots} trusted theorems and statement constants checked \
    ({nSeen} constants visited): {errs.size} violations."
  for e in errs do logError m!"MALLOC MAY-FAIL VIOLATION: {e}"
  -- the trusted modules of the may-fail specification hold definitions only (when imported)
  for e in definitionsOnlyErrors env (mayFailSpecModules.contains ·) do
    logError m!"TCB PROVENANCE VIOLATION: {e}"

/-- `checkProvenance` on a configuration already resolved and memoised (`check` does it once;
    review of M11, R1). -/
def checkProvenanceResolved (cfg : Config) : CommandElabM Unit := do
  let r := run (← getEnv) cfg
  report cfg r
  for e in ← liftTermElabM (propDefErrors cfg.trusted) do
    logError m!"TCB PROVENANCE VIOLATION: {e}"
  -- (the children of the constants of the traversal: the same constants of the same environment)
  checkMallocMayOf cfg.trusted cfg.extraRoots r.children

/-- The provenance traversal and the may-fail check (`checkMallocMayOf`) of the trusted modules
    and extra roots of `cfg` (`#tcb_provenance` of the CallDag trusted base; `check`). -/
def checkProvenance (cfg : Config) : CommandElabM Unit := do
  checkProvenanceResolved ((cfg.resolve (← getEnv)).memo (← getEnv))

/-! ## Axioms -/

/-- The standard axioms allowed below a trusted constant. -/
abbrev standardAxioms : List Name := AxiomCheck.standardAxioms

/-- The axiom check: every constant declared in a module satisfying `trusted` (internal and
    private names included), and every constant of `extra` that exists, depends only on
    `standardAxioms`, computed twice: `collectAxioms` per constant (transitively through proof
    and definition bodies; the axioms of imported constants are read from the lists
    precomputed when their module was exported), and `AxiomCheck.walkAxioms`, one traversal of
    the constant bodies from all the roots that ignores those lists (on a violation, per root,
    to name the culprit).  Returns the number of constants and of theorems checked, and the
    violations, and the number of constants of the body traversal. -/
def axiomErrors (trusted : Name → Bool) (extra : List Name := []) :
    CoreM (Nat × Nat × Array String × Nat) := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut roots : Array (Name × Name) := #[]
  for i in [0:mods.size] do
    if trusted mods[i]! then
      for n in env.header.moduleData[i]!.constNames do roots := roots.push (n, mods[i]!)
  for n in extra do
    if env.contains n then roots := roots.push (n, (modOf env n).getD env.mainModule)
  let mut errs : Array String := #[]
  let mut nThms : Nat := 0
  let mut reported : NameHashSet := {}
  for (n, m) in roots do
    if let some (.thmInfo _) := env.find? n then nThms := nThms + 1
    let axs ← collectAxioms n
    let bad := axs.filter (fun a => !standardAxioms.contains a)
    unless bad.isEmpty do
      errs := errs.push s!"{n} (module {m}) depends on non-standard axioms {bad.toList}"
      reported := reported.insert n
  -- independent recomputation from the constant bodies (ignores the precomputed lists); on a
  -- violation, per root, for the roots that `collectAxioms` did not already report
  let (walked, nWalked) ← AxiomCheck.walkAxiomsCached env (roots.map (·.1))
  unless walked.toList.all standardAxioms.contains do
    for (n, m) in roots do
      if reported.contains n then continue
      let (w, _) := AxiomCheck.walkAxioms env #[n]
      let bad := w.toList.filter (!standardAxioms.contains ·)
      unless bad.isEmpty do
        errs := errs.push s!"{n} (module {m}) depends on non-standard axioms {bad} \
          (found by the traversal of the constant bodies only)"
  return (roots.size, nThms, errs, nWalked)

/-- Logs the axiom check of the trusted modules `trusted` and the extra roots `extra`. -/
def checkAxiomsOf (trusted : Name → Bool) (extra : List Name := []) : CommandElabM Unit := do
  let (nConsts, nThms, errs, nWalked) ← liftCoreM (axiomErrors trusted extra)
  logInfo m!"TrustedAxioms: {nConsts} constants of trusted modules and statements checked \
    ({nThms} theorems; allowed axioms: propext, Classical.choice, Quot.sound; collectAxioms and \
    a traversal of the constant bodies, {nWalked} constants not already traversed in this file): \
    {errs.size} violations."
  for e in errs do logError m!"TRUSTED AXIOM VIOLATION: {e}"

/-- The axiom check of an instance (its trusted modules and extra roots). -/
def checkAxioms (cfg : Config) : CommandElabM Unit :=
  checkAxiomsOf cfg.trusted cfg.extraRoots

/-- The `names_canonical` check of `cfg.namesCanonical` (same messages as
    `#names_canonical_check_mods`; the theorems must use only the standard axioms). -/
def checkNamesCanonical (cfg : Config) : CommandElabM Unit := do
  let mods := cfg.namesCanonical
  let (nOk, errs) ← liftCoreM (SafeCompCert.Testing.NameIdentCheck.namesCanonicalReport mods)
  logInfo m!"NamesCanonical: {nOk} of {mods.length} programs have \
    names_canonical ({", ".intercalate (mods.map toString)})."
  for e in errs do logError m!"NAMES CANONICAL VIOLATION: {e}"

/-- The ASCII check of the string literals of `cfg.trustedModules` (same messages as
    `#ascii_strings_check_modules`). -/
def checkAscii (cfg : Config) : CommandElabM Unit := do
  let env ← getEnv
  let mods := cfg.trustedModules
  let bad := SafeCompCert.Testing.NameIdentCheck.nonAsciiInModules env mods
  logInfo m!"AsciiNames: string literals of {mods.length} modules checked."
  for (n, s) in bad do
    logError m!"NON-ASCII NAME VIOLATION: {n} contains the string literal {repr s}"

/-- The any-client statement heads of each scope premise `(premise, heads)`: the family of
    `CsemTCB` (`CsemTCBAny`, `CsemTCBLibStateAny`) and the family of `CsemTCBAnyWF`.
    The library is the second explicit argument of every head (`S F …`). -/
def anyFamilies : List (Name × List Name) :=
  [(`SafeCompCert.CsemTCB.SafeCAccepted,
     [`SafeCompCert.CsemTCB.CSem_fun_spec_holds_any, `SafeCompCert.CsemTCB.CSem_fun_safe_any,
      `SafeCompCert.CsemTCB.CSem_lib_contract_any]),
   (`SafeCompCert.CsemTCBAnyWF.SafeCAcceptedWF,
     [`SafeCompCert.CsemTCBAnyWF.CSem_fun_spec_holds_any, `SafeCompCert.CsemTCBAnyWF.CSem_fun_safe_any,
      `SafeCompCert.CsemTCBAnyWF.CSem_lib_contract_any])]

/-- Does `e` contain a head of `heads` applied (at least) to `S` and a library argument that
    mentions the constant `F` (`F` itself, `id F`, `{ F with … }`, …; review csd-r0-review1 S1: a
    syntactic match on the constant alone let a statement over `id F` hide its family)? -/
def mentionsHeadOn (heads : List Name) (F : Name) (e : Expr) : Bool :=
  (e.find? fun x => match x.getAppFn with
    | .const c _ => heads.contains c && x.getAppNumArgs ≥ 2 &&
        (x.getArg! 1).getUsedConstants.contains F
    | _ => false).isSome

/-- The theorems whose types carry the trusted any-client statements of `cfg`: the theorems of the
    modules trusted by `cfg` and the extra roots that are theorems, with their types. -/
def trustedTheoremTypes (cfg : Config) (env : Environment) : Array (Name × Expr) := Id.run do
  let mods := env.header.moduleNames
  let mut tys : Array (Name × Expr) := #[]
  for i in [0:mods.size] do
    if cfg.trusted mods[i]! then
      for n in env.header.moduleData[i]!.constNames do
        if let some (.thmInfo t) := env.find? n then tys := tys.push (n, t.type)
  for n in cfg.extraRoots do
    if let some (.thmInfo t) := env.find? n then tys := tys.push (n, t.type)
  return tys

/-- `trustedTheoremTypes cfg env`, each type with the set of its constants (`getUsedConstants`), for
    the exact prefilters of `premisesOfLibIn` and `anyHeadLibErrors`; computed once per `checkCovered`
    (track compile-perf/checks: it was recomputed for every covered client). -/
def trustedTheoremTypesC (cfg : Config) (env : Environment) : Array (Name × Expr × NameHashSet) :=
  (trustedTheoremTypes cfg env).map fun (n, ty) =>
    (n, ty, ty.getUsedConstants.foldl (·.insert ·) {})

/-- `premisesOfLib` on the types `tys` (`trustedTheoremTypesC`).  `mentionsHeadOn heads F ty` holds
    only if a head of `heads` and `F` are constants of `ty` (the head is a `.const` of `ty`, and `F`
    a constant of the library argument, a subterm of `ty`), so the test is skipped, with the same
    answer `false`, when one of them is not in the set of constants of `ty`. -/
def premisesOfLibIn (tys : Array (Name × Expr × NameHashSet)) (F : Name) : List Name :=
  anyFamilies.filterMap fun (prem, heads) =>
    if tys.any (fun (_, ty, cs) => cs.contains F && heads.any cs.contains && mentionsHeadOn heads F ty)
    then some prem else none

/-- The scope premises (`anyFamilies`) of the any-client statements over the library `F`: the
    families whose heads are applied to a library argument mentioning `F` in the type of a theorem
    of a module trusted by `cfg` or of an extra root. -/
def premisesOfLib (cfg : Config) (env : Environment) (F : Name) : List Name :=
  premisesOfLibIn (trustedTheoremTypesC cfg env) F

/-- The occurrences of the any-client heads (`anyFamilies`) in `e`: each head with its library
    argument (`none`: the head is applied to fewer than two arguments, or not applied). -/
partial def anyHeadOccs (e : Expr) : Array (Name × Option Expr) :=
  let heads := anyFamilies.flatMap (·.2)
  match e with
  | .mdata _ b => anyHeadOccs b
  | .forallE _ t b _ | .lam _ t b _ => anyHeadOccs t ++ anyHeadOccs b
  | .letE _ t v b _ => anyHeadOccs t ++ anyHeadOccs v ++ anyHeadOccs b
  | .proj _ _ b => anyHeadOccs b
  | .const c _ => if heads.contains c then #[(c, none)] else #[]
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let here : Array (Name × Option Expr) := match fn with
      | .const c _ => if heads.contains c then #[(c, args[1]?)] else #[]
      | _ => #[]
    let inFn := if fn.isConst then #[] else anyHeadOccs fn
    args.foldl (fun acc a => acc ++ anyHeadOccs a) (here ++ inFn)
  | _ => #[]

/-- The trusted theorems (`trustedTheoremTypes`) with an any-client head whose library argument is
    not a constant (fail closed: the family of a library, `premisesOfLib`, and the covered-client
    witness are decided on named libraries; review csd-r0-review1 S1). -/
def anyHeadLibErrors (cfg : Config) (env : Environment)
    (tys : Array (Name × Expr × NameHashSet) := trustedTheoremTypesC cfg env) : Array String := Id.run do
  let heads := anyFamilies.flatMap (·.2)
  let mut errs := #[]
  for (n, ty, cs) in tys do
    -- (exact prefilter: `anyHeadOccs ty` lists only occurrences of a `.const` head of `ty`)
    unless heads.any cs.contains do continue
    for (h, lib?) in anyHeadOccs ty do
      match lib? with
      | some lib => unless lib.consumeMData.isConst do
          errs := errs.push s!"{n}: the any-client head {h} is applied to the library argument \
            {lib}, which is not a constant (state the any-client statements over a named library)"
      | none => errs := errs.push s!"{n}: the any-client head {h} is not applied to a library \
          argument (state the any-client statements over a named library)"
  return errs

/-- The scope premise of the covered-client witness of the library `F`: the premise of the family
    of its trusted any-client statements (`premisesOfLib`); `CsemTCB.SafeCAccepted` when there is
    none (the form of every instance before track csd-r0); an error when they use both families (a
    library's statements use one family, M11_RESTATE §4). -/
def coveredPremiseIn (tys : Array (Name × Expr × NameHashSet)) (F : Name) : Except String Name :=
  match premisesOfLibIn tys F with
  | [] => .ok `SafeCompCert.CsemTCB.SafeCAccepted
  | [prem] => .ok prem
  | ps => .error s!"the trusted any-client statements over the library {F} use the heads of \
      several scope premises {ps}: the statements over one library use one family"

/-- `coveredPremiseIn` on the trusted theorem types of `cfg` (`trustedTheoremTypesC`). -/
def coveredPremise (cfg : Config) (env : Environment) (F : Name) : Except String Name :=
  coveredPremiseIn (trustedTheoremTypesC cfg env) F

/-- The candidate witnesses of `coveredWitness`, computed once per `checkCovered`: the theorems of
    the modules that are neither trusted nor stopped, then those of the current file
    (`AxiomCheck.theoremsOfModules`, `AxiomCheck.localTheorems`, in this order), each with its type
    without the outer metadata (the type `AxiomCheck.cleanWitness` compares). -/
def coveredCandidates (cfg : Config) (env : Environment) : Array (Name × Expr) :=
  (AxiomCheck.theoremsOfModules env (fun m => !cfg.trusted m && !cfg.stop m) ++
    AxiomCheck.localTheorems env).filterMap fun n => match env.find? n with
      | some (.thmInfo t) => some (n, t.type.consumeMData)
      | _ => none

/-- The witness `P p ∧ ContainsC p F` of a covered client, `P` the scope premise of the statements
    over `F` (`coveredPremise`): a theorem of a module that is neither trusted nor stopped, or of the
    current file (`cands`: `coveredCandidates`), with exactly this type and only the standard axioms.
    Returns the premise and the witness, or the error. -/
def coveredWitness (cfg : Config) (p F : Name) (cands : Array (Name × Expr))
    (tys? : Option (Array (Name × Expr × NameHashSet)) := none) :
    CoreM (Except String (Name × Name)) := do
  let env ← getEnv
  -- (`tys?`: `trustedTheoremTypesC cfg env`, when the caller computed it)
  let tys := match tys? with
    | some tys => tys
    | none => trustedTheoremTypesC cfg env
  let prem ← match coveredPremiseIn tys F with
    | .ok prem => pure prem
    | .error e => return .error e
  let want := mkApp2 (mkConst ``And)
    (mkApp (mkConst prem) (mkConst p))
    (mkApp2 (mkConst `SafeCompCert.CsemTCB.ContainsC) (mkConst p) (mkConst F))
  -- the candidates of this type (same order), then `cleanWitness` as before
  let matching := cands.filterMap fun (n, ty) => if ty == want then some n else none
  match ← AxiomCheck.cleanWitness matching (· == want) with
  | (some w, _) => return .ok (prem, w)
  | (none, dirty) => return .error s!"no theorem (in a non-trusted module) of type \
      {prem.getString!} {p} ∧ ContainsC {p} {F} depending only on the standard axioms (the \
      library's own program must be a covered client){AxiomCheck.dirtyMsg dirty}"

/-- The covered-client check of `cfg.coveredClients`, after the check that every any-client head of
    a trusted theorem is applied to a named library (`anyHeadLibErrors`), which decides the family of
    a library and so the premise of its witness.  The latter runs only for a configuration that
    declares covered clients: for one without (e.g. the forged statements over a bound library
    `∀ L, CSem_fun_safe_any S L …` of `tests/calldag/malloc_may_negative.lean`) no witness premise is
    decided.  Limit: a library argument that is a different constant reducing to `F` (an alias
    `def G := F`) is neither counted for `F` nor rejected; each library of an instance's statements
    is expected in its `coveredClients` (and `AnyClientCheck` requires a witness for every library of
    its module). -/
def checkCovered (cfg : Config) : CommandElabM Unit := do
  -- the trusted theorem types with their constants, once for the whole check (none without covered clients)
  let env0 ← getEnv
  let tys := if cfg.coveredClients.isEmpty then #[] else trustedTheoremTypesC cfg env0
  unless cfg.coveredClients.isEmpty do
    for e in anyHeadLibErrors cfg (← getEnv) tys do logError m!"TCB PROVENANCE VIOLATION: {e}"
  let env ← getEnv
  let cands := if cfg.coveredClients.isEmpty then #[] else coveredCandidates cfg env
  for (p, F) in cfg.coveredClients do
    match ← liftCoreM (coveredWitness cfg p F cands (some tys)) with
    | .ok (prem, w) => logInfo m!"CoveredClient: {w} : {prem.getString!} {p} ∧ ContainsC {p} {F}"
    | .error e => logError m!"TCB PROVENANCE VIOLATION: {e}"

/-- **The whole check of an instance**: provenance and allocation that may fail
    (`checkProvenance`), axioms (always), covered clients, the use of
    the termination statements (`ReturnsCheck`: the trusted `<Proj>Returns` modules of the instance
    and the rule "never a premise"), then (if
    configured) `names_canonical` of the generated programs and ASCII names of the trusted
    modules.  Every `Testing/*Provenance.lean` instance must use it (`check_tcb.sh`:
    `tests/calldag/check_provenance_instances.sh`).  Use:
    `run_cmd SafeCompCert.Testing.ProvenanceCheck.check <config>`. -/
def check (cfg : Config) : CommandElabM Unit := do
  let cfg := (cfg.resolve (← getEnv)).memo (← getEnv)
  checkProvenanceResolved cfg
  checkAxioms cfg
  checkCovered cfg
  ReturnsCheck.checkTrusted "trusted <Proj>Returns" cfg.trusted
  cfg.postChecks
  unless cfg.namesCanonical.isEmpty do checkNamesCanonical cfg
  if cfg.asciiTrusted then checkAscii cfg

/-- `check` and `checkProvenance` read their configuration only through `Config.resolve`. -/
theorem check_resolve_congr (cfg cfg' : Config) (h : ∀ env, cfg.resolve env = cfg'.resolve env) :
    check cfg = check cfg' := by
  unfold check
  simp only [h]

theorem checkProvenance_resolve_congr (cfg cfg' : Config)
    (h : ∀ env, cfg.resolve env = cfg'.resolve env) :
    checkProvenance cfg = checkProvenance cfg' := by
  unfold checkProvenance
  simp only [h]

/-- **`check` ignores the table of an instance's configuration** (track compile-perf/checkfix; review A
    of the compile-perf merge, should-fix 3): `check` of `cfg` with any `trustedTable` is `check cfg`. -/
theorem Config.check_irrel (cfg : Config) (t : Option (NameHashSet × NameHashSet)) :
    check { cfg with trustedTable := t } = check cfg :=
  check_resolve_congr _ _ fun env => Config.resolve_irrel cfg env t

theorem Config.checkProvenance_irrel (cfg : Config) (t : Option (NameHashSet × NameHashSet)) :
    checkProvenance { cfg with trustedTable := t } = checkProvenance cfg :=
  checkProvenance_resolve_congr _ _ fun env => Config.resolve_irrel cfg env t

/-- `check` of any configuration is `check` of the same configuration without table. -/
theorem Config.check_without_table (cfg : Config) :
    check cfg = check { cfg with trustedTable := none } :=
  Config.check_irrel { cfg with trustedTable := none } cfg.trustedTable

theorem Config.checkProvenance_without_table (cfg : Config) :
    checkProvenance cfg = checkProvenance { cfg with trustedTable := none } :=
  Config.checkProvenance_irrel { cfg with trustedTable := none } cfg.trustedTable

end SafeCompCert.Testing.ProvenanceCheck
