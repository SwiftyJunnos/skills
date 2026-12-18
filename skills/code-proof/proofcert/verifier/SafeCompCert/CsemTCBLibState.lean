/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemTCBNonVacuity
import SafeCompCert.CsemTCBPreCover

/-!
# Library APIs with internal state (trusted vocabulary)

Part of the **trusted base** (`docs/TOOLCHAIN.md`, "Trusted base"), definitions only.  Track
LIBGLOBALS, milestone G6 (design `docs/LIBGLOBALS_DESIGN.md` §3.2–3.5 and §4, maintainer decision
L6; journal `docs/libglobals/JOURNAL.md`).

The per-function statements of `CsemTCB` give each function a precondition
`Pre : Mem → List Val → X → Prop`, which cannot name the state a library keeps between calls in
its own global variables (it sits at blocks that differ from client to client) and should not
transcribe its private layout.  A **library contract** states the functions of an API together,
relative to a *representation* `r : R` of the library state that is **existentially quantified
per program** and constrained by trusted **laws**:

* `LibView`, `libView p F` — the blocks of the library's globals (functions and variables) in `p`,
  by C name (`none` for any name that is not one of `F`'s);
* `LawFamily R σ` — the laws of a kind of representation: `laws p V r` (what the statement
  asserts of `r` in program `p`), `cov V r` (what a coverage set-up may assume of `r`), `holds r m
  s` ("in memory `m` the library is in the abstract state `s`"), `prot V r m s` (the locations of
  the blocks of `m` that a coverage set-up from `m`, for a call in state `s`, must not write);
* `libStateLaws st σ₀` — the laws of **library-global state**: `r = Rep : Mem → σ → Prop`
  depends only on the locations of the state variables named `st` (`RepFrame`: unchanged contents
  and permissions there preserve `Rep`), and the initial memory of `p` represents the initial
  abstract state `σ₀` (`LibRepLaws`); a set-up writes no block of `m` (`prot`: every location of
  an old block);
* `FunContract R` — one function of the API (C name `f`, logical variables `X`) with a
  precondition and a postcondition that may read the view and the representation;
* `CSem_lib_contract S p F L C` — some representation `r` satisfies `L.laws p (libView p F)`, and
  every function of the list `C` is safe (`CSem_fun_safe`) and satisfies its contract
  (`CSem_fun_spec_holds`) relative to that `r`;
* `CSem_lib_contract_any S F L C` — the same for every accepted client containing `F` (`r` may
  depend on the client; defined in `CsemTCBLibStateAny`, which imports this module);
* `CSem_lib_contract_reached S p F L C` — **non-vacuity** (mandatory): one `r` satisfies the laws
  and the contracts, and for every function of `C` a real Csem run of `p` reaches a call of it
  satisfying its precondition (for that same `r`), which returns (`CSem_fun_pre_reached`);
* `AllocStoreP prot m0 m` — an honest call set-up that may also store into the blocks of `m0`,
  at locations outside `prot` (with `prot` = every location of an old block: exactly
  `CsemTCB.AllocStore`, fresh blocks only);
* `SetupPreserves L` — the set-ups of `L` keep the represented state (the checker requires a
  proof of it for every law family it accepts);
* `ViewOK`, `PreCoversLib p F f L Pre Reach stOf D abs` — **coverage** of a state-dependent
  precondition: for every abstract state of the domain `Reach` and every input of `D s`, an honest
  call set-up (`AllocStoreP (L.prot V r m0 s)`: fresh blocks, and the old locations the family does
  not protect, e.g. the public fields of a client-held object) from a memory in which the library
  is in state `s` satisfies the precondition, for **every** well-formed view and **every** representation satisfying
  `L.cov` (so the precondition can neither pin block numbers nor rely on a particular
  representation); conversely everything the precondition accepts is in the domain.

**What a client may conclude** (`libStateLaws`): at program start the library is in state `σ₀`;
across the client's own code it stays in its state as long as the client does not modify the state
variables (`RepFrame`); after a returning call of a function of `C`, it is in the state that
function's postcondition names; at a call of a function of `C` in a state its precondition accepts,
no undefined behaviour and the postcondition holds when the call returns.  Partial correctness only.
A function of the library that is not in `C` is not specified (a client calling it no longer knows
the library state); the bundle should contain every function that may write a state variable
(maintainer decision L4: checked by review).

**Vacuity.**  The statement asserts the existence of *some* lawful representation, chosen per
program.  The non-vacuity witness `CSem_lib_contract_reached` (enforced by the checker of the
provenance instances) constrains **only the fixed program** it is stated for: there, the chosen
representation holds at real calls of every function of `C`.  It says nothing about the
representation chosen for another client, so the any-client form `CSem_lib_contract_any` is
non-vacuous only if the law family itself rules out degenerate representations (e.g. `Rep :=
False`, which makes every precondition false) **in every client**.  `libStateLaws` does so by its
initial-memory law (`Rep m₀ σ₀` in the initial memory of every program that has one); a family for
client-held objects typically does so by a constructor entry of the bundle whose postcondition
asserts the representation while its precondition does not.  This is why the checker accepts only
the law families of an explicit allowlist (`LibContractCheck`, default: `libStateLaws`); adding a
family (e.g. zlib's client-held stream objects, decision D1) is a reviewed change of that list,
and the family is a trusted definition of the project that uses it, reviewed like this module.
-/

namespace SafeCompCert
namespace CsemTCB

open CompCert

universe u

/-- A view of the library's globals: a block for (some of) the C names. -/
abbrev LibView := String → Option Block

/-- **The library view of a program**: the block of each global (function or variable) of `F`, by
C name, in `p` (the global with the identifier `NameIdent.ofString n`); `none` for any name that
is not one of `F`'s. -/
def libView (p : CsyntaxProgram) (F : CLib) : LibView := fun n =>
  if n ∈ libNames F then Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString n) else none

/-- Location `(b, o)` belongs to one of the library globals named in `st` (the state variables;
every offset of their blocks). -/
def InLibState (V : LibView) (st : List String) : Mem.LocPred := fun b _ =>
  ∃ n ∈ st, V n = some b

/-- **Frame law**: the representation depends only on the state variables' locations — any change
of memory that keeps their contents and permissions (and no block disappears) keeps it. -/
def RepFrame (V : LibView) (st : List String) {σ : Type} (Rep : Mem → σ → Prop) : Prop :=
  ∀ m m' s, Rep m s → Mem.UnchangedOn (InLibState V st) m m' → Rep m' s

/-- **Laws of a representation of library-global state in program `p`**: the frame law over the
state variables `st`, and the initial memory of `p` (`Genv.initMem`) represents `σ₀`. -/
structure LibRepLaws (p : CsyntaxProgram) (V : LibView) (st : List String) {σ : Type} (σ₀ : σ)
    (Rep : Mem → σ → Prop) : Prop where
  frame : RepFrame V st Rep
  init : ∀ m₀, Genv.initMem p.toProgram = some m₀ → Rep m₀ σ₀

/-- **A family of laws for representations `r : R` of a library state with abstract states `σ`**:
`laws p V r` is what a library contract asserts of its representation in program `p` (view `V`);
`cov V r` is what a coverage set-up may assume of a representation (no initial memory: a set-up
starts from an arbitrary memory); `holds r m s`: in memory `m`, the library is in state `s`;
`prot V r m s`: the locations of the blocks of `m` that a coverage set-up from `m` for a call in
state `s` must leave alone (`PreCoversLib`, `AllocStoreP`).  Coverage is a claim that *some*
set-up reaches the precondition, so a smaller `prot` makes it a weaker claim: `prot` must contain
every location the state `s` depends on (otherwise a set-up could forge the state), and should
contain everything a client cannot be expected to write before a call. -/
structure LawFamily (R σ : Type) : Type 1 where
  laws : CsyntaxProgram → LibView → R → Prop
  cov : LibView → R → Prop
  holds : R → Mem → σ → Prop
  prot : LibView → R → Mem → σ → Mem.LocPred

/-- **The laws of library-global state** (state variables `st`, initial abstract state `σ₀`): the
representation is a predicate `Rep : Mem → σ → Prop` obeying `LibRepLaws`; a coverage set-up may
assume the frame law only; the library is in state `s` in `m` iff `Rep m s`; a coverage set-up
writes no block of the memory it starts from (every location of an old block is protected: the
set-ups are exactly `AllocStore`'s). -/
def libStateLaws (st : List String) {σ : Type} (σ₀ : σ) : LawFamily (Mem → σ → Prop) σ where
  laws p V Rep := LibRepLaws p V st σ₀ Rep
  cov V Rep := RepFrame V st Rep
  holds Rep m s := Rep m s
  prot _ _ m0 _ := fun b _ => b < m0.nextblock

/-- **One function of a library API**: its C name `f`, the type `X` of the logical variables, a
precondition and a postcondition that may read the library view and the representation of the
library state (`R`). -/
structure FunContract (R : Type) : Type 1 where
  f : String
  X : Type
  Pre : LibView → R → Mem → List Val → X → Prop
  Post : LibView → R → X → List Val → Mem → Trace → Val → Mem → Prop

/-- **A library API with internal state, in program `p`**: some representation `r` of the library
state satisfies the laws `L.laws p (libView p F)`, and every function of `C` is safe and satisfies
its contract, both relative to `r` (at every reachable call of the function named `c.f` in `p`). -/
def CSem_lib_contract (S : ExtSpec) (p : CsyntaxProgram) (F : CLib) {R σ : Type}
    (L : LawFamily R σ) (C : List (FunContract R)) : Prop :=
  ∃ r : R, L.laws p (libView p F) r ∧
    ∀ c ∈ C, CSem_fun_safe S p c.f (c.Pre (libView p F) r) ∧
      CSem_fun_spec_holds S p c.f (c.Pre (libView p F) r) (c.Post (libView p F) r)

/-- **Non-vacuity of a library contract**: one representation `r` satisfies the laws and the
contracts, and for every function of `C`, a reachable call of it satisfies its precondition for
that `r` and returns (`CSem_fun_pre_reached`). -/
def CSem_lib_contract_reached (S : ExtSpec) (p : CsyntaxProgram) (F : CLib) {R σ : Type}
    (L : LawFamily R σ) (C : List (FunContract R)) : Prop :=
  ∃ r : R, L.laws p (libView p F) r ∧
    ∀ c ∈ C, CSem_fun_safe S p c.f (c.Pre (libView p F) r) ∧
      CSem_fun_spec_holds S p c.f (c.Pre (libView p F) r) (c.Post (libView p F) r) ∧
      CSem_fun_pre_reached S p c.f (c.Pre (libView p F) r)

/-- **A well-formed view for `F` in memory `m0`**: every name of `F` has a block valid in `m0`, and
distinct names have distinct blocks. -/
def ViewOK (F : CLib) (V : LibView) (m0 : Mem) : Prop :=
  (∀ n ∈ libNames F, ∃ b, V n = some b ∧ Mem.validBlock m0 b = true) ∧
  ∀ n₁ ∈ libNames F, ∀ n₂ ∈ libNames F, ∀ b, V n₁ = some b → V n₂ = some b → n₁ = n₂

/-- **A set-up of `m0` that leaves the locations `prot` alone**: the steps of `AllocStore` (fresh
blocks of realistic size, `malloc`, stores of C-creatable values at non-negative offsets into
fresh blocks), and stores of C-creatable values at non-negative offsets into blocks of `m0`, at
locations none of which satisfies `prot` (and which must be writable for `Mem.store` to succeed).
With `prot := fun b _ => b < m0.nextblock` it is exactly `AllocStore m0`
(`CsemLibStateFacts.allocStoreP_iff`). -/
inductive AllocStoreP (prot : Mem.LocPred) (m0 : Mem) : Mem → Prop where
  | refl : AllocStoreP prot m0 m0
  | alloc {m m' : Mem} {b : Block} (hi : Int) :
      AllocStoreP prot m0 m → 0 ≤ hi → hi ≤ 2 ^ 64 → Mem.alloc m 0 hi = (m', b) →
        AllocStoreP prot m0 m'
  | malloc {m m' : Mem} (ge : Senv) (sz : Ptrofs) (v : Val) :
      AllocStoreP prot m0 m → ExtcallMallocSem ge [Val.Vptrofs sz] m E0 v m' →
        AllocStoreP prot m0 m'
  | store {m m' : Mem} (chunk : MemoryChunk) (b : Block) (ofs : Int) (v : Val) :
      AllocStoreP prot m0 m →
        (m0.nextblock ≤ b ∨ ∀ i, ofs ≤ i → i < ofs + chunk.size → ¬ prot b i) → 0 ≤ ofs →
        ValIn m v → Mem.store chunk m b ofs v = some m' → AllocStoreP prot m0 m'

/-- **The set-ups of a law family keep the represented state**: from a well-formed memory `m0` in
which the library is in state `s` (for a representation allowed by `L.cov`), every set-up
respecting `L.prot V r m0 s` leads to a memory in which it is still in state `s`.  Together with
`PreCoversLib`, this is what makes `prot` large enough: a set-up cannot forge the state.  The
checker `LibContractCheck` requires, for the law family of every library contract, a registered
non-trusted theorem of this type (`libStateLaws`: `CsemLibStateFacts.libStateLaws_setup`). -/
def SetupPreserves {R σ : Type} (L : LawFamily R σ) : Prop :=
  ∀ (V : LibView) (r : R) (m0 m : Mem) (s : σ), L.cov V r → Mem.Wf m0 → L.holds r m0 s →
    AllocStoreP (L.prot V r m0 s) m0 m → L.holds r m s

/-- **Coverage of a state-dependent precondition** of the function named `f` of `p` (library `F`,
law family `L`): the precondition accepts exactly the pairs (abstract state, input) of the domain
— the states `Reach` (plain mathematics: the states the API produces) and, in state `s`, the
inputs `D s`, through the state component `stOf` and the abstraction `abs` of the logical
variables.

* `covers` — for every well-formed view `V`, every representation `r` satisfying `L.cov V`, every
  well-formed memory `m0` in which the library is in a state `s ∈ Reach` (`L.holds r m0 s`) and
  every `d ∈ D s`: a memory `m` set up from `m0` (`AllocStoreP (L.prot V r m0 s)`: fresh blocks,
  and stores into old locations the family does not protect; for `libStateLaws`, fresh blocks only)
  and arguments as in `PreCovers` satisfy the precondition with `stOf x = s` and `abs x = d`;
* `exact` — whatever the precondition accepts lies in the domain;
* `determined` — given the state, the abstracted input is determined by the memory and the
  arguments. -/
structure PreCoversLib (p : CsyntaxProgram) (F : CLib) (f : String) {R σ X α : Type}
    (L : LawFamily R σ) (Pre : LibView → R → Mem → List Val → X → Prop) (Reach : σ → Prop)
    (stOf : X → σ) (D : σ → α → Prop) (abs : X → α) : Prop where
  /-- Every pair of the domain is accepted at an honest call set-up, from a memory in that
  state, for every view and every representation a set-up may assume. -/
  covers : ∀ (V : LibView) (r : R), L.cov V r →
    ∀ (m0 : Mem), Mem.Wf m0 → ViewOK F V m0 → ∀ s, Reach s → L.holds r m0 s → ∀ d, D s d →
      ∃ (m : Mem) (args : List Val) (x : X), AllocStoreP (L.prot V r m0 s) m0 m ∧
        (∀ v ∈ args, v ≠ .Vundef ∧ ValIn m v) ∧ ArgsTyped p f args ∧ Pre V r m args x ∧
        stOf x = s ∧ abs x = d
  /-- The domain contains everything the precondition accepts. -/
  exact : ∀ (V : LibView) (r : R) (m : Mem) (args : List Val) (x : X), Pre V r m args x →
    Reach (stOf x) ∧ D (stOf x) (abs x)
  /-- Given the state, the abstracted input is a function of the call. -/
  determined : ∀ (V : LibView) (r : R) (m : Mem) (args : List Val) (x x' : X),
    Pre V r m args x → Pre V r m args x' → stOf x = stOf x' → abs x = abs x'

end CsemTCB
end SafeCompCert
