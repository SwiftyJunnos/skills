/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import Lean.Environment
import SafeCompCert.Testing.EnvModules

/-!
# Scope constants of the trusted base and the premise-position check

Used by the generic provenance checker `Testing/ProvenanceCheck.lean`, hence by every provenance
check of the trusted base (`tests/calldag/TcbProvenance.lean` and the per-project instances
`Testing/*Provenance.lean`; see `docs/TOOLCHAIN.md`, "Trusted base").

The any-client definitions of the trusted base have a **scope premise**, one per family:

* `CsemTCB.CSem_fun_spec_holds_any`, `CSem_fun_safe_any` (`CsemTCBAny`) and `CSem_lib_contract_any`
  (`CsemTCBLibStateAny`): `CsemTCB.SafeCAccepted p := SafeCAccept.accepts p = true` (the SafeC front
  end accepts the client `p`), with the **scope constant** `SafeCAccept.accepts`;
* `CsemTCBAnyWF.CSem_fun_spec_holds_any`, `CSem_fun_safe_any`, `CSem_lib_contract_any` (track
  csd-r0, M11 step R0): `CsemTCBAnyWF.SafeCAcceptedWF p := VerifierWF.checkProgram clientFirstUnused
  p = [] ∧ CsemDirect.LocalStore.checkProgram p = true`, with the scope constants
  `VerifierWF.checkProgram`, `VerifierWF.Diagnostic` (the element type of the `[]` of the body) and
  `CsemDirect.LocalStore.checkProgram`.

The scope constants are allowed when reached but **not traversed** (their bodies reach the whole
front end, resp. the well-formedness checker, which a reader of the trusted base does not read).
This is sound for the reader only if each premise restricts *which* clients a statement covers and
nothing else; `scopeCheck` checks it on the visited constants, for each premise separately:

* each scope constant is mentioned only by the definition of its own premise (`SafeCAccept.accepts`
  only by `CsemTCB.SafeCAccepted`; the three constants of `SafeCAcceptedWF` only by it);
* each premise occurs only in **premise position**: in the type of every visited
  constant and in the body of every visited definition, each occurrence is `P a` as the *domain* of a `∀`/`→` that is itself
  in positive position (the polarity flips on the left of `→`; `fun` binders keep it).  A definition
  `d` whose body contains occurrences counts, wherever it is mentioned, as occurrences composed with
  the polarity of the mention (`d` applied to arguments that do not mention the premise).  Any
  other occurrence (in a conclusion, under `¬`, inside `∧`/`∨`/`=`, as an argument, in a binder
  type of a `fun`, in the constructor types of an inductive type — even in premise position —,
  …) is a violation.

So every checked statement is *anti-monotone* in each scope premise: a narrower premise can only
make it cover fewer clients, never make it false for a covered client.  The check is syntactic and
conservative (some harmless forms, e.g. a definition with a positive occurrence used only
negatively, are rejected).
-/

open Lean

namespace SafeCompCert.Testing.TcbScopeCheck

/-- The scope premises, each with its scope constants `(module, constant)` (allowed when reached,
not traversed, mentioned only by the definition of their premise). -/
def scopePremises : List (Name × List (Name × Name)) :=
  [(`SafeCompCert.CsemTCB.SafeCAccepted,
     [(`SafeCompCert.SafeCAccept, `SafeCompCert.SafeCAccept.accepts)]),
   (`SafeCompCert.CsemTCBAnyWF.SafeCAcceptedWF,
     [(`SafeCompCert.VerifierWF, `SafeCompCert.VerifierWF.checkProgram),
      (`SafeCompCert.VerifierWFCore, `SafeCompCert.VerifierWF.Diagnostic),
      (`SafeCompCert.CsemDirect.LocalStore.Syntax, `SafeCompCert.CsemDirect.LocalStore.checkProgram)])]

/-- All the scope constants `(module, constant)`: allowed when reached, not traversed. -/
def scopeConsts : List (Name × Name) := scopePremises.flatMap (·.2)

/-- The names of the scope premises. -/
def scopePremiseNames : List Name := scopePremises.map (·.1)

/-- Polarity of an occurrence: positive, negative (left of an odd number of `→`), or neither
(any other context). -/
inductive Pol | pos | neg | other
  deriving BEq, Inhabited

def Pol.flip : Pol → Pol
  | .pos => .neg | .neg => .pos | .other => .other

/-- The polarity of an occurrence of polarity `q` inside a constant mentioned at polarity `p`. -/
def Pol.comp : Pol → Pol → Pol
  | .other, _ | _, .other => .other
  | .pos, q => q
  | .neg, q => q.flip

/-- The polarities of the occurrences of the scope premise `prem` in `e`, `e` being at polarity
`pol`.  `occ d`: the polarities of the occurrences in the body of the definition `d` (empty: `d`
does not carry the premise). -/
partial def scopeOcc (prem : Name) (occ : Name → Array Pol) (e : Expr) (pol : Pol) : Array Pol :=
  let carries (c : Name) : Bool := c == prem || !(occ c).isEmpty
  let mentions (e : Expr) : Bool := e.getUsedConstants.any carries
  match e with
  | .mdata _ b => scopeOcc prem occ b pol
  | .forallE _ a b _ => scopeOcc prem occ a pol.flip ++ scopeOcc prem occ b pol
  | .lam _ ty b _ => (if mentions ty then #[.other] else #[]) ++ scopeOcc prem occ b pol
  | _ =>
    if !mentions e then #[] else
    let argsBad : Array Pol := if e.getAppArgs.any mentions then #[.other] else #[]
    match e.getAppFn.consumeMData with
    | .const d _ =>
      if d == prem then #[pol] ++ argsBad else (occ d).map (Pol.comp pol) ++ argsBad
    | _ => #[.other]

/-- The constants the scope check looks at among the visited constants `seen`: those outside the
stopped modules (`isStop`), except the scope constants of every premise (allowed, not traversed:
their bodies are not part of the checked text; e.g. `SafeCAccept.accepts` calls
`VerifierWF.checkProgram`, whose type mentions `VerifierWF.Diagnostic`).  The same for every
premise. -/
def scopeConstsOf (env : Environment) (isStop : Name → Bool) (seen : Std.HashSet Name) :
    Array Name :=
  -- `(env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!` (`EnvModules.moduleOf?_eq`)
  let modOf (n : Name) : Option Name := EnvModules.moduleOf? env n
  let allScope := scopeConsts.map (·.2)
  seen.toArray.filter fun n =>
    !allScope.contains n &&
    match modOf n with
    | some m => !isStop m
    | none => false

/-- `children ci` of each constant `n` of `consts` declared in `env` (`ci`), computed once and shared
by the checks of every premise (track compile-perf/checks: `children` traverses the type and the
body of `ci`; it was computed twice per premise).  `known`: values of `children ci` already computed
by the caller (the provenance traversal, with the same `children` and environment), read instead of
computed again. -/
def childrenOf (env : Environment) (children : ConstantInfo → Array Name) (consts : Array Name)
    (known : Std.HashMap Name (Array Name) := {}) : Std.HashMap Name (Array Name) :=
  consts.foldl (fun acc n => match env.find? n with
    | some ci => acc.insert n (match known.get? n with
      | some ks => ks
      | none => children ci)
    | none => acc) {}

/-- `scopeCheckOne` on the constants `consts` (`scopeConstsOf`) with their children `kids`
(`childrenOf env children consts`).

Unchanged from the former `scopeCheckOne` (track compile-perf/checks), but for two points that do
not change the result: (1) `children ci` is read from `kids` (the same arrays; every constant
looked at below is in `consts` and declared in `env`); (2) in the post-order step, a constant none
of whose children carries the premise (`carries`: the premise itself, or a constant already given a
non-empty `occ`) gets `occ = #[]` and no message without calling `scopeOcc`.  Exact: `children ci`
contains every constant of `ci.type`, of the value of a definition and of the constructor types of
an inductive type (the expressions `scopeOcc` reads below, through `getUsedConstants`, as
`mentions` does), and `scopeOcc prem occ e pol` is `#[]` when no constant of `e` carries: it
returns a polarity only at a subterm `e'` with `mentions e'` (the `.lam` case: `mentions ty`; the
last case: `mentions e`), and every other case only appends the results on subterms.  Hence
`inType = inBody = #[]`: no message, and `carried = #[]` for every kind of constant. -/
def scopeCheckOneC (scopePremise : Name) (accepts : List Name) (env : Environment)
    (kids : Std.HashMap Name (Array Name)) (consts : Array Name) : Array String := Id.run do
  let children (n : Name) : Array Name := kids.getD n #[]
  let mut errs : Array String := #[]
  -- the scope constant: only in the definition of the scope premise
  for n in consts do
    if n == scopePremise then continue
    let some _ := env.find? n | continue
    for c in children n do
      if accepts.contains c then
        errs := errs.push s!"{c} is mentioned by {n} (allowed only in {scopePremise})"
  -- occurrences of the scope premise: definitions in dependency order (post-order DFS; an
  -- inductive type mentions itself in its constructor types: `visiting` cuts such cycles, a
  -- constant on the current path counts as not carrying the scope premise)
  let mut occ : Std.HashMap Name (Array Pol) := {}
  let mut visiting : Std.HashSet Name := {}
  let mut stack : Array (Name × Bool) := consts.map (·, false)
  let constSet : Std.HashSet Name := consts.foldl (·.insert ·) {}
  while h : stack.size > 0 do
    let (n, post) := stack.back
    stack := stack.pop
    if occ.contains n then continue
    if n == scopePremise then occ := occ.insert n #[]; continue
    let some ci := env.find? n | occ := occ.insert n #[]; continue
    if !post then
      if visiting.contains n then continue
      visiting := visiting.insert n
      stack := stack.push (n, true)
      for c in children n do
        if constSet.contains c && !occ.contains c && !visiting.contains c then
          stack := stack.push (c, false)
      continue
    let get (c : Name) : Array Pol := occ.getD c #[]
    -- no child carries the premise (the `carries` of `scopeOcc`): every `scopeOcc` below is `#[]`
    unless (children n).any (fun c => c == scopePremise || !(get c).isEmpty) do
      occ := occ.insert n #[]
      continue
    let inType := scopeOcc scopePremise get ci.type .pos
    let inBody : Array Pol := match ci with
      | .defnInfo d => scopeOcc scopePremise get d.value .pos
      | .inductInfo i => i.ctors.foldl (fun acc c =>
          match env.find? c with
          | some cc => acc ++ scopeOcc scopePremise get cc.type .pos
          | none => acc) #[]
      | _ => #[]
    for (where_, ps) in [("type", inType), ("definition", inBody)] do
      if ps.any (· != .neg) then
        errs := errs.push s!"{scopePremise} occurs in the {where_} of {n} outside premise position"
    if ci matches .inductInfo _ then
      unless inBody.isEmpty do
        errs := errs.push s!"{scopePremise} occurs in the constructor types of the inductive type {n}"
    let carried : Array Pol := match ci with
      | .defnInfo _ => inBody
      | .inductInfo _ => if inBody.isEmpty then #[] else #[.other]
      | _ => #[]
    occ := occ.insert n carried
  return errs

/-- The scope check of one premise `scopePremise` with its scope constants `accepts` on the visited
constants `seen` (`children ci`: the constants the provenance traversal follows from `ci`;
`isStop m`: modules trusted as a whole, not checked).  Returns the violations: a scope constant
outside the body of its premise, and occurrences of the premise (composed through definitions) that
are not negative.  (`scopeCheckOneC` on `scopeConstsOf` and `childrenOf`.) -/
def scopeCheckOne (scopePremise : Name) (accepts : List Name) (env : Environment)
    (children : ConstantInfo → Array Name) (isStop : Name → Bool)
    (seen : Std.HashSet Name) : Array String :=
  let consts := scopeConstsOf env isStop seen
  scopeCheckOneC scopePremise accepts env (childrenOf env children consts) consts

/-- The scope check (`scopeCheckOne`) of every scope premise of `scopePremises`, each with its own
scope constants; the constants and their children are computed once for all the premises (`known`:
as in `childrenOf`). -/
def scopeCheck (env : Environment) (children : ConstantInfo → Array Name) (isStop : Name → Bool)
    (seen : Std.HashSet Name) (known : Std.HashMap Name (Array Name) := {}) : Array String :=
  let consts := scopeConstsOf env isStop seen
  let kids := childrenOf env children consts known
  scopePremises.foldl (fun errs (prem, cs) =>
    errs ++ scopeCheckOneC prem (cs.map (·.2)) env kids consts) #[]

end SafeCompCert.Testing.TcbScopeCheck
