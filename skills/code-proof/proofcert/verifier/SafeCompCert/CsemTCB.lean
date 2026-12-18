/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.CsemRel
import SafeCompCert.CallRun
import SafeCompCert.NameIdent

/-!
# Trusted statements about C programs (Csem)

This module is part of the **trusted base** of the C-level results: it only
*defines* the properties that the per-program theorems state (in the files
`Testing/CD<Alg>Csem.lean`), in terms of the Csem semantics of the CompCert
port (`CompCert.Step`, `InitialState`, `FinalState`, `globalenvC`) and of
`CallRun.RunUntil` (`SafeCompCert/CallRun.lean`, also trusted: a run up to the
first state satisfying a stop predicate), and of `NameIdent.ofString`
(`SafeCompCert/NameIdent.lean`, also trusted: the identifier of a C name).  It contains no proof and mentions no
internal notion of the verification toolchain (SafeC#minor, WP, memory
injections, …), except the scope premise `SafeCAccepted` of the any-client
definitions, which only restricts which client programs they cover (see "The
scope premise" below).

* `CSem_eval_call S p fd args m t v m'` — **big-step evaluation of one C
  function call**, without a caller continuation.
* `CSem_call_returns S p fd args k m t v m'` — **one run of a C function call**,
  from its call state to its own return.
* `CSem_call_stops S p fd args k m t s` — **one run of a C function call up to
  its return or a stuck state**: from its call state to the first state that
  returns to the caller or has no Csem step.
* `CSem_spec_holds S p fd Pre Post` — **partial correctness of a C function**:
  every Csem run of a call to the function definition `fd`, made at a call
  state reachable from an initial state of the program `p`, whose arguments and
  memory satisfy `Pre`, satisfies `Post` when the call returns (to its own
  caller).  Runs that do not return (stuck or diverging) are not constrained.
* `CSem_fun_spec_holds S p f Pre Post` — the same, for the function
  **named** `f` in the program: the global whose identifier is
  `NameIdent.ofString f` (the programs are exported with name-based
  identifiers, see "What else is trusted").
* `CSem_call_safe S p fd Pre` — **absence of undefined behaviour in the calls
  of a C function**: every call to the function definition `fd`, made at a call
  state reachable from an initial state of `p`, whose arguments and memory
  satisfy `Pre`, reaches no stuck state before its own return (every
  `CSem_call_stops` run of the call ends in a return).  Termination is not
  required (a diverging call must still never be stuck); nothing is said
  after the return.
  This judgment retains the caller continuation: its stopping predicate also
  includes stuck states, whereas the existing continuation-independence results
  transport first-return runs.  A continuation-free stopping judgment would
  require an additional correspondence proof for stuck endpoints.
* `CSem_fun_safe S p f Pre` — the same, for the function **named** `f`.
* `CSem_safe S p` — **absence of undefined behaviour**: no Csem run of the
  program `p`, from any initial state and for any evaluation order, reaches a
  state that is neither final nor able to take a step.  In Csem, undefined
  behaviour is exactly such a stuck state (`Stuckstate` for expression-level
  undefined behaviour, or a state without any step), **relative to `S`**.

**Library functions in every client** (section "Any client" below; `SafeCAccepted` and the
`_any` statements are defined in `CsemTCBAny`, which imports this module, so that this module
does not import the SafeC front end):

* `CFunDef`, `CGlobDef`, `CLib` — a library: C function definitions with
  their C names, taken verbatim from the exporter's output for the library's
  own program, the composite (`struct`/`union`) definitions its code depends
  on (`comps`: tag names with their definitions in the library's program,
  `compsOf`; `none` for a tag the library mentions without defining it), and
  the global variables its code reads or writes (`vars`: C names with their
  exact definitions — type, initializer, `const` and `volatile` flags — in
  the library's program, `varsOf`).
* `ContainsC p F` — the client program `p` contains the library `F`: the
  global named `e.name` holds exactly the C definition `e.fd`, for every
  function `e` of `F`; the client's composite environment gives the
  library's composite tags the library's definitions (the client may define
  other composites; see the coverage limit in `ContainsC`); the global named
  `g.name` is a global variable with exactly the definition `g.gv`, for
  every global variable `g` of `F`; no definition of the client other than
  the library's own definitions refers to an internal global of `F`, and no
  internal global is public in the client (`Isolated`).
* `SafeCAccepted p` — the **scope premise**: the SafeC front end accepts `p`
  (`SafeCAccept.accepts`, see below).
* `CSem_fun_spec_holds_any S F f Pre Post`, `CSem_fun_safe_any S F f Pre` —
  `CSem_fun_spec_holds` / `CSem_fun_safe` for **every** client `p` that is
  accepted and contains `F`, whatever the client's `main` does before its
  calls of `f`.

**No undefined behaviour** is relative to the CompCert C semantics: e.g. signed
`int` overflow wraps in Csem, although it is undefined behaviour in ISO C.
`CSem_call_safe S p fd Pre` does not imply `CSem_safe S p`, even for the `main`
function: it covers only the calls satisfying `Pre` and accepts any returned
value, whereas a final state is a return of an `int`.  With the partial
correctness of `main` returning an `int` (`CSem_spec_holds`) and `Pre` holding
at the initial states, it does (`CsemTCBProof.cSem_safe_of_main`).

**What else is trusted.**  `S` is the specification of the external functions
(the per-program theorems use `LibcSpec.libc`): a library call outside its
specified domain is a stuck state, so a library specification whose domain is
too large, or that allows too few results, weakens `CSem_safe` and
`CSem_call_safe` (whereas allowing more
results for a call in the domain only strengthens them).  The program `p` is
produced by the C exporter (`tools/scm-extract.sh --name-ids`) from the C file
and is trusted to represent it (see `docs/TOOLCHAIN.md`, "Trusted base"),
including the **name-based identifiers**: the exporter runs CompCert's front
end with `-canonical-idents`, so every global of `p` (function, variable,
composite tag) has the identifier `NameIdent.ofString` of its C name, the
same in every program (the name after the elaborator's renaming of clashing
non-public names, see `ContainsC`; the per-program non-vacuity theorems
exhibit the binding of each specified name).  The by-name definitions below rely on it: they
designate the function named `f` by the identifier `NameIdent.ofString f`.

**Vacuity.**  All these properties hold vacuously if `p` has no initial state
(no well-typed `main`, or initialisation of the global variables fails);
`CSem_spec_holds` and `CSem_call_safe` also if `fd` is never called with
arguments satisfying `Pre`, and their by-name forms also if no function of `p`
is bound to the identifier `NameIdent.ofString f`.  The per-program files pair them with non-vacuity theorems
(`Testing/CD<Alg>CsemRun.lean`; for `CSem_call_safe`,
`Testing/CsemCallSafeReadSum.lean`).  The any-client forms also hold
vacuously for the clients that are not accepted or do not contain the
library; they are paired with client programs for which both premises are
checked by the kernel and a call satisfying `Pre` is reached
(`Testing/CD<Alg>ClientAny.lean`, e.g. `Testing/CDInsertionClientAny.lean`).

**The scope premise `SafeCAccepted`** is the only notion of this module whose
definition is not read as part of the trusted base: `SafeCAccept.accepts p`
runs the well-formedness profile and the front end of the verification
toolchain on `p`.  It occurs only as a *premise* (left of `→`) of
`CSem_fun_spec_holds_any` and `CSem_fun_safe_any`, so it can only restrict
*which* clients a statement covers; it cannot make the conclusion false for a
covered client.  Its meaning matters for coverage (vacuity), not for
soundness, and coverage of a concrete client is decided by the kernel when the
statement is instantiated.  `tests/calldag/TcbProvenance.lean` allows
`SafeCAccept.accepts` without reading its definition and checks that
`SafeCAccepted` occurs only in premise position in the trusted statements.
-/

namespace SafeCompCert
namespace CsemTCB

open CompCert
open CompCert.Smallstep
open CallRun

universe u

/-- `CSem_call_returns S p fd args k m t v m'`: **a run of one C function call.**

A Csem run (external functions `S`, program `p`) from the call state
`Callstate fd args k m` — function definition `fd` called with argument values
`args` in memory `m`, the caller's continuation being `k` — up to the **first**
state that returns to `k`, which is the return of this very call (inner calls
return to strictly longer continuations).  The run has trace `t` and ends in
`Returnstate v k m'`: the call returned the value `v` in memory `m'`.  States
after that return (the caller resuming) are not part of the run. -/
abbrev CSem_call_returns (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC) (args : List Val)
    (k : Cont) (m : Mem) (t : Trace) (v : Val) (m' : Mem) : Prop :=
  RunUntil (CompCert.Step S (globalenvC p)) (fun s => ∃ v m', s = .Returnstate v k m')
    (.Callstate fd args k m) t (.Returnstate v k m')

/-- `CSem_eval_call S p fd args m t v m'`: **big-step evaluation of one C
function call**, without a caller continuation.

The call of `fd` with arguments `args` in memory `m` evaluates, with trace
`t`, to value `v` and memory `m'`.  Defined as the Csem first-return run at
`Kstop`, it reuses the semantics directly instead of duplicating its rules
in a separate inductive big-step semantics.  It asserts a finite evaluation;
partial correctness quantifies over such evaluations and requires no termination.

For reachable call states, this is equivalent to `CSem_call_returns` at the
actual caller continuation (proved outside the trusted base in
`CsemTCBEvalCall.cSem_eval_call_iff_returns_reachable`). -/
abbrev CSem_eval_call (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC) (args : List Val)
    (m : Mem) (t : Trace) (v : Val) (m' : Mem) : Prop :=
  CSem_call_returns S p fd args .Kstop m t v m'

/-- `CSem_call_stops S p fd args k m t s`: **a run of one C function call, up
to its return or a stuck state.**

A Csem run (external functions `S`, program `p`) from the call state
`Callstate fd args k m` up to the **first** state `s` that either returns to
the caller continuation `k` (the return of this very call, as in
`CSem_call_returns`) or has no Csem step.  The run has trace `t`. -/
abbrev CSem_call_stops (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC) (args : List Val)
    (k : Cont) (m : Mem) (t : Trace) (s : CState) : Prop :=
  RunUntil (CompCert.Step S (globalenvC p))
    (fun s => (∃ v m', s = .Returnstate v k m') ∨
      ∀ (t' : Trace) (s' : CState), ¬ CompCert.Step S (globalenvC p) s t' s')
    (.Callstate fd args k m) t s

/-- **Partial correctness of the C function definition `fd` in program `p`.**

For every initial state `s₀` of `p`, every call state `Callstate fd args k m`
reachable from `s₀` (`args`: the argument values after conversion to the
parameter types; `m`: the memory at call entry, before the callee's locals are
allocated), and every logical variable `x` such that `Pre m args x` holds:
every evaluation of that call (`CSem_eval_call`: up to its own return, with trace
`t`, returned value `v` and final memory `m'`) satisfies `Post x args m t v m'`.

A statement about `fd` covers every function of `p` whose definition is equal
to `fd`; use `CSem_fun_spec_holds` to designate a function by its name. -/
def CSem_spec_holds (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC) {X : Type u}
    (Pre : Mem → List Val → X → Prop)
    (Post : X → List Val → Mem → Trace → Val → Mem → Prop) : Prop :=
  ∀ (s₀ : CState) (t₀ : Trace) (k : Cont) (m : Mem) (args : List Val) (x : X),
    CompCert.InitialState p s₀ →
    Star (CompCert.Step S (globalenvC p)) s₀ t₀ (.Callstate fd args k m) →
    Pre m args x →
    ∀ (t : Trace) (v : Val) (m' : Mem),
      CSem_eval_call S p fd args m t v m' →
      Post x args m t v m'

/-- **Partial correctness of the C function named `f` in program `p`.**

The function named `f` is the global of `p` with the identifier
`NameIdent.ofString f` (name-based identifiers): if that identifier is a
global symbol of `p` whose block holds a function definition `fd`, then
`CSem_spec_holds S p fd Pre Post`. -/
def CSem_fun_spec_holds (S : ExtSpec) (p : CsyntaxProgram) (f : String) {X : Type u}
    (Pre : Mem → List Val → X → Prop)
    (Post : X → List Val → Mem → Trace → Val → Mem → Prop) : Prop :=
  ∀ (b : Block) (fd : CFundefC),
    Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd →
    CSem_spec_holds S p fd Pre Post

/-- **No undefined behaviour in the calls of the C function definition `fd`
in program `p`** (relative to the external-function specification `S`).

For every initial state `s₀` of `p`, every call state `Callstate fd args k m`
reachable from `s₀`, and every logical variable `x` such that `Pre m args x`
holds: every run of that call up to its return or a state without a step
(`CSem_call_stops`) ends in a return to `k`.  So no state reached by the call
before its own return is stuck (`Stuckstate`, or no step), along any trace and
for any evaluation order.  Termination is not required (every state of a diverging run of the call is
still required not to be stuck); nothing is said after the return.

A statement about `fd` covers every function of `p` whose definition is equal
to `fd`; use `CSem_fun_safe` to designate a function by its name. -/
def CSem_call_safe (S : ExtSpec) (p : CsyntaxProgram) (fd : CFundefC) {X : Type u}
    (Pre : Mem → List Val → X → Prop) : Prop :=
  ∀ (s₀ : CState) (t₀ : Trace) (k : Cont) (m : Mem) (args : List Val) (x : X),
    CompCert.InitialState p s₀ →
    Star (CompCert.Step S (globalenvC p)) s₀ t₀ (.Callstate fd args k m) →
    Pre m args x →
    ∀ (t : Trace) (s : CState),
      CSem_call_stops S p fd args k m t s →
      ∃ (v : Val) (m' : Mem), s = .Returnstate v k m'

/-- **No undefined behaviour in the calls of the C function named `f` in
program `p`.**

The function named `f` is the global of `p` with the identifier
`NameIdent.ofString f` (name-based identifiers): if that identifier is a
global symbol of `p` whose block holds a function definition `fd`, then
`CSem_call_safe S p fd Pre`. -/
def CSem_fun_safe (S : ExtSpec) (p : CsyntaxProgram) (f : String) {X : Type u}
    (Pre : Mem → List Val → X → Prop) : Prop :=
  ∀ (b : Block) (fd : CFundefC),
    Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd →
    CSem_call_safe S p fd Pre

/-- **Absence of undefined behaviour in program `p`** (relative to the
external-function specification `S`).

Every state reachable (along any trace) from any initial state of `p` can
either take a Csem step or is a final state of the program. -/
def CSem_safe (S : ExtSpec) (p : CsyntaxProgram) : Prop :=
  ∀ (s₀ : CState) (t : Trace) (s : CState),
    CompCert.InitialState p s₀ →
    Star (CompCert.Step S (globalenvC p)) s₀ t s →
    (∃ (t' : Trace) (s' : CState), CompCert.Step S (globalenvC p) s t' s') ∨
      (∃ r : I32, CompCert.FinalState s r)

/-! ## Any client

The definitions above speak about the calls of a function **reachable in one
fixed program `p`** (from its own `main`, on its own data).  The definitions
below quantify over every *client* program that contains a library of C
functions instead. -/

/-- A C function definition of a library, with its C name (the definition is
taken verbatim from the exporter's output for the library's own program; its
identifier in every program is `NameIdent.ofString name`). -/
structure CFunDef where
  /-- the C name -/
  name : String
  /-- the CompCert C definition (internal: body; external: libc declaration) -/
  fd : CFundefC

/-- A global variable of a library, with its C name: the CompCert C definition
of the variable (`Globvar CType`: its type `gvarInfo`, its initializer
`gvarInit`, the flags `gvarReadonly` — the variable is `const` — and
`gvarVolatile`), taken verbatim from the exporter's output for the library's
own program; its identifier in every program is `NameIdent.ofString name`.
The initializer determines the initial contents of the variable's block
(`Genv.initMem`); `gvarReadonly`/`gvarVolatile` its permissions there (a
`const`, non-`volatile` variable is only readable). -/
structure CGlobDef where
  /-- the C name -/
  name : String
  /-- the CompCert C definition of the variable (type, initializer, `const`, `volatile`) -/
  gv : Globvar CType

/-- A library: C function definitions with their names (`funs`), the
composite (`struct`/`union`) definitions their code depends on (`comps`),
and the global variables their code uses (`vars`).  A library lists every function its functions call (internal,
or external such as libc functions, `External …` entries), so that the
callees in a client containing it are the library's.

`comps` lists tag names with the definition the library's program gives
them (`compsOf`), or `none` for a tag the library mentions (e.g. through a
pointer) without defining it; the identifier of the tag `t` is
`NameIdent.ofString t`.  Csem reads the composite environment for
`sizeof`, `alignof`, field offsets and struct copies, and CompCert gives an
undefined composite size 0 and alignment 1, so a client completing a tag
that the library leaves undefined would change the meaning of the library's
code: the `none` entry excludes it.  The list must cover the composites the
code depends on (the tags of its types, through pointers and arrays, closed
under the member types of the listed composites); that it does is checked
by the proofs, it is not part of the meaning (a list too small only makes
the theorems unprovable).

`vars` lists the global variables (C names, with their definitions) that the
library's functions use through their names, e.g. the `const` lookup tables
of a decoder.  Likewise, that it covers them is checked by the proofs (a
missing variable only makes the theorems unprovable).  Existing libraries
without globals leave it empty (the default).

`internal` lists the C names of **library-internal** global variables (names
of `vars`): no global definition of a client other than the library's own
definitions may refer to them, and they are not public in the client
(`Isolated`, fourth clause of `ContainsC`).  "Refer to" is by name: any
occurrence of the identifier `NameIdent.ofString n` in a client function
counts, including a parameter or local variable of the client that has the
same name (such a client is not covered), as does an initializer taking its
address; conservatively, so do pointer literals and run-time locations, which
the C exporter never produces (`exprRefs`).  For a `static` variable this is
what C's internal linkage guarantees to a client in another translation unit
(and such a variable is never in CompCert's `progPublic`); the clause excludes
the clients that tamper with the library's private variables.  It is a
coverage restriction only (it occurs in premise position).  Existing libraries
leave it empty (the default), and then the clause holds of every program. -/
structure CLib where
  /-- the C functions of the library -/
  funs : List CFunDef
  /-- the composites the library's code depends on (tag names), with their definitions -/
  comps : List (String × Option Composite) := []
  /-- the global variables the library's code uses, with their definitions (`CGlobDef`) -/
  vars : List CGlobDef := []
  /-- the library-internal global variables (C names, among `vars`): no client code may refer
      to them -/
  internal : List String := []

/-- The C names of a library: its functions and its global variables. -/
def libNames (F : CLib) : List String := F.funs.map (·.name) ++ F.vars.map (·.name)

/-! ### Client isolation (`ContainsC`, fourth clause)

`exprRefs g e` holds when the expression `e` refers to the global identifier
`g`: an occurrence of the variable `Evar g`, or, conservatively, a pointer
literal (`Eval (Vptr …)`) or a location `Eloc` (run-time forms that the C
exporter never produces).  `stmtRefs` lifts it to statements (every expression
they contain), `globdefRefs` to a global definition (the body of an internal
function; an initializer taking the address `Init_addrof g`). -/

mutual
/-- The expression refers to `g` (see above). -/
def exprRefs (g : Ident) : Expr → Bool
  | .Evar x _ => x == g
  | .Eval (.Vptr _ _) _ => true
  | .Eloc _ _ _ _ => true
  | .Eval _ _ | .Esizeof _ _ | .Ealignof _ _ => false
  | .Efield l _ _ | .Evalof l _ | .Ederef l _ | .Eaddrof l _ | .Eunop _ l _ | .Ecast l _
  | .Epostincr _ l _ | .Eparen l _ _ => exprRefs g l
  | .Ebinop _ a b _ | .Eseqand a b _ | .Eseqor a b _ | .Eassign a b _ | .Eassignop _ a b _ _
  | .Ecomma a b _ => exprRefs g a || exprRefs g b
  | .Econdition a b c _ => exprRefs g a || exprRefs g b || exprRefs g c
  | .Ecall a l _ => exprRefs g a || exprlistRefs g l
  | .Ebuiltin _ _ l _ => exprlistRefs g l
/-- Some expression of the list refers to `g`. -/
def exprlistRefs (g : Ident) : Exprlist → Bool
  | .Enil => false
  | .Econs a l => exprRefs g a || exprlistRefs g l
end

mutual
/-- Some expression of the statement refers to `g`. -/
def stmtRefs (g : Ident) : Statement → Bool
  | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => false
  | .Sdo e | .Sreturn (some e) => exprRefs g e
  | .Ssequence a b => stmtRefs g a || stmtRefs g b
  | .Sifthenelse e a b => exprRefs g e || stmtRefs g a || stmtRefs g b
  | .Swhile e s | .Sdowhile e s => exprRefs g e || stmtRefs g s
  | .Sfor a e b c => stmtRefs g a || exprRefs g e || stmtRefs g b || stmtRefs g c
  | .Sswitch e ls => exprRefs g e || lsRefs g ls
  | .Slabel _ s => stmtRefs g s
/-- Some statement of the cases refers to `g`. -/
def lsRefs (g : Ident) : LabeledStatements → Bool
  | .LSnil => false
  | .LScons _ s ls => stmtRefs g s || lsRefs g ls
end

/-- The global definition refers to `g`: the body of an internal function, or an initializer
datum `Init_addrof g` of a variable (external functions refer to nothing). -/
def globdefRefs (g : Ident) : Globdef CFundefC CType → Bool
  | .Gfun (.Internal f) => stmtRefs g f.fnBody
  | .Gfun (.External ..) => false
  | .Gvar v => v.gvarInit.any fun | .Init_addrof x _ => x == g | _ => false

/-- `d` is one of the library's own definitions: the definition `e.fd` of a function `e` of
`F` under the identifier of its name, or the definition `g.gv` of a variable `g` of `F` under the
identifier of its name.  (A client definition that merely has a library name, e.g. a shadowed
duplicate, is not one.) -/
def LibDef (F : CLib) (d : Ident × Globdef CFundefC CType) : Prop :=
  (∃ e ∈ F.funs, d = (NameIdent.ofString e.name, .Gfun e.fd)) ∨
  (∃ g ∈ F.vars, d = (NameIdent.ofString g.name, .Gvar g.gv))

/-- **Client isolation**: for every name `n` in `internal`, the identifier of `n` is not public
in `p` (`progPublic`), and every global definition of `p` that is not one of the library's own
definitions (`LibDef`) does not refer to it (`globdefRefs`). -/
def Isolated (p : CsyntaxProgram) (F : CLib) (internal : List String) : Prop :=
  ∀ n ∈ internal, NameIdent.ofString n ∉ p.progPublic ∧
    ∀ d ∈ p.progDefs, LibDef F d ∨ globdefRefs (NameIdent.ofString n) d.2 = false

/-- The definitions of the tags named `tags` in the program `q` (the library's
own program): the composite list of a library. -/
def compsOf (q : CsyntaxProgram) (tags : List String) : List (String × Option Composite) :=
  tags.map fun t => (t, q.progCompEnv.get (NameIdent.ofString t))

/-- The definitions of the global variables named `names` in the program `q`
(the library's own program): the variable list of a library.  (A name that
is not a global variable of `q` gets a placeholder definition; then `q`
itself does not contain the library, which the coverage check of the
any-client files rejects.) -/
def varsOf (q : CsyntaxProgram) (names : List String) : List CGlobDef :=
  names.map fun n => ⟨n, ((Genv.findSymbol (globalenvC q).genvGenv (NameIdent.ofString n)).bind
    (Genv.findVarInfo (globalenvC q).genvGenv)).getD default⟩

/-- **The client `p` contains the library `F`**: for every function `e` of
`F`, the global symbol `NameIdent.ofString e.name` (the global named
`e.name`) of `p` is bound to a block holding exactly the definition `e.fd`
(same Csyntax: same body, same identifiers for parameters, locals and
callees, same types); for every composite `(t, c)` of `F`, the client's
composite environment gives the tag named `t` exactly the definition `c`
(same members with the same field identifiers and types, size, alignment,
rank), or no definition if `c = none`; the client may define any other tag;
for every global variable `g` of `F`, the global symbol
`NameIdent.ofString g.name` of `p` is bound to a block holding a global
variable with exactly the definition `g.gv` (same type, same initializer —
hence the same initial contents, up to the blocks of the symbols whose
addresses the initializer stores —, same `const` and `volatile` flags): the
client defines the variable identically.  (What the client's code may do to
the variable afterwards is not restricted by this clause; only the internal
variables are protected, by the isolation clause below.  A `const`, non-`volatile`
variable is only readable in every program, from `Genv.initMem`, so it keeps
its initial contents in every reachable state — a consequence of the
semantics proved outside the trusted base, not part of this definition.  The
contents of a writable variable at a call depend on the client (unless it is
internal and the library never writes it), and a
precondition cannot designate the variable's block, which differs from
client to client: a library whose specification depends on them is out of
the scope of this form.  Not compared, because not part of `Globvar`
(`gvarInfo` (the type), `gvarInit`, `gvarReadonly`, `gvarVolatile`):
whether the variable is `static` or public (`progPublic`), and its section
or visibility attributes (kept by the C front end outside the Csyntax
program).  That this is harmless is an argument, not a check: in the
single-program model they matter for linking several compilation units, and
publicity enters the semantics only through `Senv.publicSymbol`, that is
through events — volatile accesses to a global (excluded for the library's
variables: `gvarVolatile` is compared, and is `false` for every current
library) and event values that are pointers to a global
(`EventvalMatch.ev_match_ptr`, for external calls that record their
arguments).)
Identifiers are compared as they are (no renaming); with name-based
identifiers they depend only on the names, not on the position of the
library in the client or on the client's other declarations.  Decidable by
the kernel for a concrete client.

**Coverage limit (renaming by the C front end)**: CompCert's elaborator
(`cparser/Rename.ml`) keeps the names of the public globals but renames a
parameter, local variable, static global or composite tag whose name is
already taken (`key` becomes `key__1`): taken by a public global of the
client (a function or variable it defines or uses, wherever it is declared),
or by a name the client declares before the library and uses (a static
global, including a `static` local of a client function, a composite tag, a
typedef, an enumeration or an enumeration constant).  The renamed library
function then has another definition and the client does not contain the
library: it is not covered (no renaming clause).  The same holds for a
`static` global variable of the library whose name is taken by a public
global of the client (or declared before by the client): it is renamed,
and not covered.  Parameters and non-static
locals of the client's own functions, unused declarations and `#include`s,
names declared after the library, and composites of the client with other
tags (whatever their field names) do not rename anything.

**Isolation** (fourth clause): no global definition of `p` other than the
library's own definitions (`LibDef`: the exact definition of a function or
variable of `F` under its name) refers to an internal global of `F`
(`F.internal`, see `CLib`): no occurrence of its name in a client function
(a client local of the same name counts), no client initializer taking its
address; and no internal global is public in `p` (`Isolated`).  A volatile read
can return the address of any public global (`EventvalMatch.ev_match_ptr`), so
a public internal global would be reachable by the client.  With
`internal = []` (every library without internal globals) the clause always
holds.  **Coverage limit**: a client that refers to a library-internal
variable, or declares it public, is not covered. -/
def ContainsC (p : CsyntaxProgram) (F : CLib) : Prop :=
  (∀ e ∈ F.funs,
    (Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString e.name)).bind
      (Genv.findFunctPtr (globalenvC p).genvGenv) = some e.fd) ∧
  (∀ c ∈ F.comps, p.progCompEnv.get (NameIdent.ofString c.1) = c.2) ∧
  (∀ g ∈ F.vars,
    (Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString g.name)).bind
      (Genv.findVarInfo (globalenvC p).genvGenv) = some g.gv) ∧
  Isolated p F F.internal

end CsemTCB
end SafeCompCert
