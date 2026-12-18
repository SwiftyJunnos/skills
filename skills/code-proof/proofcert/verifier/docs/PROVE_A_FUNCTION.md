# Prove a new C function

This guide takes a C function from a `.c` file to Lean theorems about CompCert's C semantics (`Csem`). It follows
the stack in this tree: `tools/csem-extract.sh` for extraction, the weakest-precondition calculus over `Csem`
(`SafeCompCert/CsemDirect/WP/`) for the proof, and the trusted statement vocabulary `CsemTCB*`. The worked example
throughout is the CallDag program `tests/calldag/insertion_sort.c` (`CDInsertionSort`), whose files are all in
the tree (table in [section 10](#10-worked-example-insertion_sortc)).

Scope: Linux x86_64 and C only. The exporter is hard-wired to `x86_64-linux` and preprocesses with the host's
`gcc -m64`. Paths are relative to `verifier/` unless they start with `compcert-port/`.

Contents: [1 What you get](#1-what-you-get) · [2 Setup](#2-setup) · [3 The C file](#3-the-c-file) ·
[4 Extraction](#4-extraction) · [5 The trusted files you write](#5-the-trusted-files-you-write) ·
[6 The WP proof](#6-the-wp-proof) · [7 From the proof to the statements](#7-from-the-proof-to-the-statements) ·
[8 Non-vacuity](#8-non-vacuity) · [9 Provenance instance, axioms, gates](#9-provenance-instance-axioms-gates) ·
[10 Worked example](#10-worked-example-insertion_sortc)

## 1. What you get

The statements of record are written in the trusted vocabulary of `SafeCompCert/CsemTCB.lean` and
`SafeCompCert/CsemTCBAnyWF.lean`. `p` is the program extracted from your C file, and `S` is the external
specification: `LibcSpecMay.libcMay` (`LibcSpecMay.lean`: `withMayFail LibcSpec.libc`, libc whose `malloc`, `calloc`
and `realloc` entries may return `NULL`), or `LibcSpecMay.withMayFail S'` for a library whose statements need an
extension `S'` of `LibcSpec.libc` (cJSON: `LibcStrtod.libcStrtod`, `LibcPrint.libcCJ`; OpenSSL:
`OpenSSL.ObjRegistry.libcReg R`; CPython: `CPython.LibcPy.libcPy R K`). Allocation can fail in such a statement only through these
entries: a program whose `malloc` is the builtin `EF_malloc`
never fails in `malloc`, even under `libcMay` (module doc of `LibcSpecMay`).

| shape | statement | meaning |
|---|---|---|
| closed program, partial correctness | `CSem_fun_spec_holds S p "f" Pre Post` (`CsemTCB`) | for every call state of `f` reachable from an initial state of `p` and every `x` with `Pre m args x`: every run of that call up to its own return (`CSem_eval_call`) satisfies `Post x args m t v m'` (trace, result, final memory) |
| closed program, call safety | `CSem_fun_safe S p "f" Pre` (`CsemTCB`) | for the same calls: every run of the call up to its return or a state without a `Csem` step ends in a return (`CSem_call_safe`): no stuck state before the return, along any trace; no termination claim |
| closed program, whole-program safety | `CSem_safe S p` (`CsemTCB`) | every state reachable from an initial state of `p` can take a `Csem` step or is a final state; no `Pre` |
| any client | `CsemTCBAnyWF.CSem_fun_spec_holds_any S F "f" Pre Post`, `CsemTCBAnyWF.CSem_fun_safe_any S F "f" Pre` | `∀ q, SafeCAcceptedWF q → ContainsC q F →` the fixed-program statement for `q`, for a library `F : CLib` (no fixed `p`) |
| optional: may-termination | `CSem_fun_returns S p "f" Pre`, `CSem_fun_returns_any S F "f" Pre` (`CsemTCBReturns`) | for **every** reachable call of `f` and every `x` with `Pre m args x`, **some** run of the call returns; vacuous if no reachable call satisfies `Pre`; never a premise |
| stateful APIs | `CSem_lib_contract S p F L C` (`CsemTCBLibState`), `CsemTCBAnyWF.CSem_lib_contract_any S F L C` | some representation `r` satisfies the laws `L.laws p (libView p F)`, and every contract `c ∈ C` gives `CSem_fun_safe` and `CSem_fun_spec_holds` of `c.f` with `c.Pre`, `c.Post` read relative to `r`; see the zlib, miniz and cJSON contracts |

Non-vacuity ([section 8](#8-non-vacuity)) is required per form, by the provenance checkers:

- each `CSem_fun_spec_holds`/`CSem_fun_safe` statement needs a witness `CSem_fun_pre_reached S p "f" Pre` with the
  same arguments (`CsemTCBNonVacuity`: **there exists** one reachable call of `f` with some `x` satisfying `Pre`, and
  one run of it that returns; `Testing/PreReachedCheck.lean`) and a coverage theorem `PreCovers p "f" Pre D abs`
  (`CsemTCBPreCover`, `D` and `abs` in plain mathematics; `Testing/PreCoversCheck.lean`). `CSem_safe S p` has no
  `Pre` and needs neither (`PreReachedCheck.selectStmts` leaves it out);
- each `CSem_lib_contract S p F L C` needs `CSem_lib_contract_reached S p F L C` (one representation `r` for which the
  laws, every contract and a reached, returning call of every function hold) and a `PreCoversLib` theorem per function
  (`Testing/LibContractCheck.lean`);
- the any-client statements have no witness of their own: each must match a fixed-program statement with the same
  `S`, name, variable type, `Pre` (and `Post`) on the library's own program, which carries the witnesses above, and
  conversely; and a non-trusted theorem `SafeCAcceptedWF p ∧ ContainsC p F` shows that this program is a covered
  client (`Testing/AnyClientCheck.lean`, `ProvenanceCheck` field `coveredClients`).

The axioms of every statement of record are `propext`, `Classical.choice` and `Quot.sound`, nothing else.
A `CSem_fun_pre_reached` witness may add the one configured `native_decide` axiom of its execution
check, and nothing else may depend on that axiom ([section 8](#8-non-vacuity)).

What you trust when you read such a theorem: the trusted vocabulary (`CsemTCB`, `CsemTCBMem` with
`CsemTCBMemDefs`, `CallRun`, `NameIdent`, `CsemTCBNonVacuity`, `CsemTCBPreCover`, `CsemTCBReturns`,
`CsemTCBLibState`, `CsemTCBAnyWF`), the libc specification (`LibcSpec`, `LibcSpecMay`), your own trusted files
([section 5](#5-the-trusted-files-you-write)), the port's `Csem` and memory model, the C front end that produced
`<Mod>Src.lean` (CompCert's parser and elaborator, the exporter, the printer `tests/csyntax2lean.lean`), and the
Lean kernel. Everything else is kernel-checked and not trusted, except a native `PreReached`
execution check, which also trusts the Lean compiler and runtime for that one Boolean (section 8).
Inventory: [TOOLCHAIN.md](TOOLCHAIN.md#trusted-base).

## 2. Setup

**Lean.** Both Lake projects pin the toolchain in `lean-toolchain`; `elan` installs it on first use. No Mathlib, no
external Lean dependency.

**Default Rust exporter.** `tools/csem-extract.sh` defaults to `--exporter rust`, using the std-only Cargo crate
in `compcert-port/tools/csyntax2sexp-rs/` with no external crate dependencies. Install Rust/Cargo and the host
`gcc`; the extraction driver also uses `flock` to serialize exporter preparation. With no `--exporter ocaml` flag
and no `CSYNTAX2SEXP_LGPL` override, the driver builds `target/release/csyntax2sexp-rs` on demand when it is absent
or older than the crate's sources. This default does **not** require opam, OCaml, Coq or menhir.

**Optional OCaml/Coq exporter.** Users who want CompCert 3.17's own OCaml/Coq front end (or want to cross-check
the Rust exporter on their C files) can build `csyntax2sexp-lgpl` and select it with
`tools/csem-extract.sh --exporter ocaml`. The shipped `exporter/` directory contains the LGPL-dual CompCert 3.17
front-end files verbatim (`exporter/compcert-3.17/`, no CompCert archive or `./configure` step needed), our
driver and initializer translator, and the reproducible build script `exporter/build.sh` (which verifies every
shipped file against `exporter/COMPCERT-3.17.sha256` and runs a link gate refusing any non-LGPL unit; see
`exporter/README.md`). Tested opam switch versions: **OCaml 4.14.0**, **Coq 8.20.1**, **menhir 20240715**,
**coq-flocq 4.2.1**, **coq-menhirlib 20240715**, plus `bash`, `python3`, `make`, `diff` and `gcc`:

```sh
opam switch create exporter 4.14.0 && eval "$(opam env --switch=exporter)"
opam repo add coq-released https://coq.inria.fr/opam/released
opam install -y coq.8.20.1 menhir.20240715 coq-flocq.4.2.1 coq-menhirlib.20240715
(cd exporter && ./build.sh --opam-switch "$OPAM_SWITCH_PREFIX")
```

This builds `exporter/_build/csyntax2sexp-lgpl`, which `tools/csem-extract.sh --exporter ocaml` picks up
automatically (or set `CSYNTAX2SEXP_LGPL=/path/to/csyntax2sexp-lgpl`). `exporter/build.sh --check-sources` checks
the shipped CompCert 3.17 files and LGPL provenance without needing opam.

**Differential check.** Once both exporters are built, `tools/check-exporters.sh` runs both on the same C file(s)
with identical flags and checks that their s-expressions match byte-for-byte:

```sh
verifier/tools/check-exporters.sh --name-ids verifier/tests/calldag/insertion_sort.c
```


**Lean builds.** From the repository root (avoid `lake clean` once caches are warm):

```sh
(cd compcert-port && lake build)                 # CompCert port modules
(cd verifier && LEAN_NUM_THREADS=4 lake build)   # verifier core (or name a specific module)
```


## 3. The C file

Put the program under `tests/<area>/` (the CallDag programs are in `tests/calldag/`). It must:

- define `int main(void)`. The closed-program statements are about calls reachable from this `main`, and the
  non-vacuity witness runs it, so `main` must call the function with concrete inputs that satisfy the
  precondition. A library is proved through a small harness program that includes it;
- pass the SafeC discipline `VerifierWF.Wf` (`SafeCompCert/VerifierWF.lean`): no unspecified evaluation order
  between an effect and another access (write one side effect per statement), no `volatile`, no inline assembly,
  `main : int (void)`, and so on. What each diagnostic code means and how to rewrite the code:
  [WF_USER_GUIDE.md](WF_USER_GUIDE.md);
- pass the local-store check `LocalStore.checkProgram` (`CsemDirect/LocalStore/Syntax.lean`), which only rejects
  run-time forms that C source never produces.

For code you did not write (a library), record every edit in
[C_MODIFICATIONS.md](../templates/project/C_MODIFICATIONS.md): only evaluation-order rewrites, CompCert-model
workarounds and real bug fixes.

## 4. Extraction

From the repository root:

```sh
verifier/tools/csem-extract.sh --name-ids --first-unused 100000 --prog-module verifier/tests/calldag/insertion_sort.c CDInsertionSort
```

It writes and builds, in `verifier/SafeCompCert/Testing/` (namespace prefix `SafeCompCert.Testing`; `--ns` changes
it):

| file | content | trusted |
|---|---|---|
| `<Mod>Src.lean` | the CompCert C program (`types defs pub mainId firstUnused`, one `fn_<f>` per function, one `T<n>` per type, the identifier table `names`) | yes: it stands for the C file |
| `<Mod>Prog.lean` (`--prog-module`) | `mk_ok`, `p : CsyntaxProgram` (`makeProgram` of `<Mod>Src`, checked by `decide +kernel`) | yes: the `p` of your statements |
| `<Mod>Names.lean` (`--prog-module --name-ids`) | `names_canonical`: every identifier is `NameIdent.ofString` of its C name | checked, not trusted |

Steps: `gcc -m64 -E` preprocesses the file (`__FILE__` is made relative to the checkout), the selected exporter prints the `Csyntax` AST as an s-expression, and `tests/csyntax2lean.lean` turns it into Lean. Options:

- `--exporter rust|ocaml` selects the C → s-expression exporter (`rust`, default: `csyntax2sexp-rs`; `ocaml`:
  `csyntax2sexp-lgpl`, built from `exporter/`). Use `tools/check-exporters.sh` to check that both agree
  byte-for-byte on your C file;
- `--name-ids` gives name-based identifiers, so a statement can name a function by its C name
  (`NameIdent.ofString "insertion_sort"`). `--first-unused 100000` (`CsemTCBAnyWF.clientFirstUnused`) is required
  by the any-client form. Use both for every program with statements;
- `--cflags "..."` passes extra exporter options (`-I`, `-D`);
- allocation may fail by default: `malloc` is exported as the external call `EF_external "malloc"`, which may
  return `NULL` under `LibcSpecMay.libcMay` and `withMayFail S'` (and has no transition under `LibcSpec.libc`
  alone: `LibcSpecMay` module doc);
- `-h` lists the rest.

Never edit the generated files.


**`Wf` diagnostics.** The proofs need `VerifierWF.Wf firstUnused p`, proved by `decide +kernel`. When that fails,
print the diagnostics in a scratch file outside the repository (`lake env lean /tmp/wf.lean` from `verifier/`):

```lean
import SafeCompCert.VerifierWF
import SafeCompCert.Testing.CDInsertionSortProg
open SafeCompCert in
#eval VerifierWF.checkProgram Testing.CDInsertionSortSrc.firstUnused Testing.CDInsertionSort.p   -- [] when Wf
```

## 5. The trusted files you write

The trusted files hold only definitions and statements. A reader of your result reads these and nothing else of
yours, so write the pre- and postcondition from the intended behaviour (the standard, the API documentation), not
from the C code.


| file | content | example |
|---|---|---|
| spec module (`Testing/<Mod>CsemSpec.lean` or `Testing/<Mod>MemSpec.lean`) | the logical variables `…VarsC`, the precondition `…PreC m args x` and the postcondition `…PostC x args m t v m'`, over the trusted memory vocabulary (`ArrayAt`, `ArrayRO`, `IsInt`, `locRange`, `Modifies` of `CsemTCBMem`) and your own mathematical definitions | `Testing/CDInsertionSortCsemSpec.lean` (`InsertionSortPreC`, `InsertionSortPostC`), `Testing/CDSortsSpec.lean` (`Sorted`) |
| statements (`Testing/<Mod>Csem.lean`) | the closed-program theorems, each proved by one term, the record theorem ([section 7](#7-from-the-proof-to-the-statements)) | `Testing/CDInsertionSortCsem.lean` |
| any-client statements (`Testing/<Mod>AnyClient.lean`), optional | the library `F : CLib` (the functions, composites and globals it owns) and the `_any` theorems | `Testing/CDInsertionSortAnyClientSpec.lean` (`InsertionSortLib`), `Testing/CDInsertionSortAnyClient.lean` |
| input domain (`Testing/<Mod>Dom.lean` or `Testing/<Mod>DomSpec.lean`) | the domain `D` and the abstraction `abs` of the coverage statement, in plain mathematics | `Testing/CDInsertionSortDom.lean` |
| optional: `Testing/<Mod>Returns.lean` | may-termination statements | `Testing/CDInsertionSortReturns.lean` |

The precondition of `insertion_sort(a, n)` (`CDInsertionSortCsemSpec`):

```lean
structure InsertionSortPreC (m : Mem) (args : List Val) (x : InsertionSortVarsC) : Prop where
  args_eq : args = [.Vptr x.b x.ofs, .Vint (Wrd.repr 32 x.l.length)]
  arr : ArrayAt m x.b (Ptrofs.unsigned x.ofs) x.l
  nowrap : Ptrofs.unsigned x.ofs + 4 * x.l.length ≤ Ptrofs.maxUnsigned + 1
  len_int : x.l.length ≤ 2147483647

def InsertionSortPostC (x : InsertionSortVarsC) (_args : List Val) (m : Mem) (t : Trace) (v : Val)
    (m' : Mem) : Prop :=
  t = E0 ∧ v = .Vundef ∧ ∃ l', ArrayAt m' x.b (Ptrofs.unsigned x.ofs) l' ∧ Sorted l' ∧
    l'.Perm x.l ∧
    Modifies (locRange x.b (Ptrofs.unsigned x.ofs) (Ptrofs.unsigned x.ofs + 4 * x.l.length)) m m'
```

and the statements (`CDInsertionSortCsem`):

```lean
theorem insertionSort_spec :
    CSem_fun_spec_holds LibcSpecMay.libcMay p "insertion_sort" InsertionSortPreC InsertionSortPostC :=
  CsemDirect.Record.CDInsertionSort.insertionSort_spec
theorem insertionSort_fun_safe : CSem_fun_safe LibcSpecMay.libcMay p "insertion_sort" InsertionSortPreC :=
  CsemDirect.Record.CDInsertionSort.insertionSort_fun_safe
theorem insertionSort_safe : CSem_safe LibcSpecMay.libcMay p :=
  CsemDirect.Record.CDInsertionSort.insertionSort_safe
```

Ask of every postcondition: which useless implementation would satisfy it? A postcondition must constrain the
result. Every hypothesis you add must be shown satisfiable.

The CallDag and library files keep their statements in a section `Stmt` of the spec module as
`abbrev <name> : Prop := …` ("held" statements), and the record theorems are stated as `Stmt.<name>`; a provenance
instance can then check that each proved theorem has literally the held type (e.g. `heldPairs` in
`Testing/LZ4DecProvenance.lean`). A new program may do the same, which lets you commit and review the statements
before the proof, or it may write the theorems directly.

## 6. The WP proof

None of this is trusted. The proofs live under `SafeCompCert/CsemDirect/` (the CallDag pilots in
`CsemDirect/Pilot/`, libraries in `CsemDirect/<Lib>/`). The judgement is `WP.Wp ctx Q n t s` on `Cstrategy` states
(`CsemDirect/WP/Core.lean`): if the callee hypotheses `ctx.E n` and the invariant `Inv` of `s` hold, then every state
`s'` reached from `s` in `j < n` steps (trace `t'`) has a `Cstrategy` step or is a return to `Kstop` whose value and
memory satisfy `Q (t ++ t')` (`Fin`, `Guard`). A reached state that still has a step need not satisfy `Q`: `Q` is
required only of a return to `Kstop`, and the judgement claims neither progress nor termination. The calculus is
`CsemDirect/WP.lean` (its module doc lists the parts) with `WP/Triple.lean` for statements, `WP/Loc.lean` for the
local state of a body and the `csp_*` tactics of `WP/Tactics.lean`.

**Program view.** A module that names the pieces of `p` the proofs use: the internal functions `fdC_<f>`, the blocks
`<g>_blk`, `symb_<g>`/`fptr_<f>` (symbol and function-pointer lookups), the whole-program checks
`check_p : LocalStore.checkProgram p = true` and `wf_p : VerifierWF.Wf firstUnused p`, the entry and frame checks
`entry_<f>`, `frame_<f>`, the `csp_fact` rules and the proof context `ctx S hS`. For a program named `CD<X>`,
`tools/csd-wp/gen_wp.py` writes it as `CsemDirect/Pilot/<P>Prog.lean` from an entry of its table `PROGRAMS`
(example: `Pilot/CDInsProg.lean`). Library proofs write their own (e.g. `CsemDirect/LZ4/Base.lean`).

**Specifications.** One `WP.Spec` per function (`CsemDirect/WP/Call.lean`: fields `X`, `Pre`, `Post`), the
trusted pre/postcondition or a restatement with the same fields in the same order
(`Pilot/CDInsSpec.lean`), and a `mainSpec` with `X := Unit` for whole-program safety.

**Body proofs.** For each function, the body judgement, then `SpecOK` by `specOK_of_wp`
(`Pilot/CDInsSort.lean`):

```lean
theorem insertion_sort_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    ∀ m args x, insertionSortSpec.Pre m args x → Flat ge fdC_insertion_sort m args → ∀ n,
      Wp (ctx S hS) (insertionSortSpec.Post x args m) n E0
        (.Callstate fdC_insertion_sort args .Kstop m) := by
  rintro m args ⟨b, ofs, l⟩ ⟨rfl, hA, hb, hn⟩ hflat n
  unfold fdC_insertion_sort
  refine wp_entry_loc (f := fn_insertion_sort) entry_insertion_sort frame_insertion_sort rfl
    hflat.1 fun e m₂ hL => ?_
  -- the loop invariant, then triple_run, triple_for, triple_for_loop, csp_set', …

theorem insertion_sort_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_insertion_sort (insertionSortSpec.full ge fdC_insertion_sort) :=
  specOK_of_wp (c := ctx S hS) (fun _ => trivial) (insertion_sort_body S hS)
```

- Enter the body with `wp_entry_loc`, or `wp_entry_locA` (`WP/LocalMem.lean`) when the function has local arrays,
  local structures or address-taken locals. Loops use `triple_for`/`triple_while` with an invariant. Calls use the
  callee's `SpecOK`, which `csp_fact` finds.
- Helpers for memory: `WP/Array.lean` (`int` arrays), `WP/Bytes.lean` (byte buffers), `WP/Field.lean`
  (structures), `WP/Heap.lean` (`malloc`/`free`), the libc rules under `CsemDirect/Libc/`.
- A stronger internal specification is fine: `WP.specOK_imp` (`WP/SpecImp.lean`) weakens it to the trusted shape.
- Facts from the context: `csp_eval` (and `csp_side`, `csp_simple`, …) first look for a hypothesis matching the goal
  (`csp_assumption`, the last matching one). Each unification is bounded by the option
  `csp.assumption.maxHeartbeats` (thousands of heartbeats, default 10000; a hypothesis that exceeds it counts as not
  matching, and the error `no hypothesis matches the goal` then names it). If a fact you know is in the context is not
  found, try `set_option csp.assumption.maxHeartbeats 0 in` (no bound), or `set_option trace.csp.assumption true`.
- **For the any-client form**, write the body generic in the client (`AnyClient/CDInsSort.lean`): the context
  `AnyClient.Ctx.ofClient S hS p hp` for any `p` with `hp : LocalStore.checkProgram p = true`, the entry rule
  `wp_entry_loc_client`, and one hypothesis `AnyClient.LibCallee p "<g>" fdC_<g>` per library function it calls.
  The fixed-program judgement is then that theorem applied to your program.

CompCert sources: use, read or port only the CompCert 3.17 files on the LGPL-dual list in its `LICENSE`
(and their ports), plus this repository's own text (see `NOTICE`).


## 7. From the proof to the statements

1. **Transport** (`CsemDirect/Transport/Theorems.lean`): `fun_spec_holds_of_callSpecS_inv`,
   `fun_safe_of_callSafeS_inv` and `safe_of_main` turn the `SpecOK` judgements into `CSem_fun_spec_holds`,
   `CSem_fun_safe` and `CSem_safe` for every `S` with `LocalStore.ExtHides S`, with the entry invariant
   `EntryInv.reachCallInv_kstop`. Whole-program safety also needs `main`'s precondition at the initial memory
   (`mainPre_init`, by one kernel evaluation). Example: `Pilot/CDInsTop.lean`, generated by `gen_wp.py` from the
   hand-written `Pilot/CDInsFns.lean`.
2. **Record module** (`CsemDirect/Record/<Mod>.lean`): each statement at the trusted libc (`libcMay_hides`) and
   with the trusted pre/postcondition, converted from the pilot's (`Record/CDCommon.lean`: `spec_conv`,
   `safe_conv`, tactics `csd_cv`, `csd_post`). Example: `Record/CDInsertionSort.lean`, generated.
3. **Trusted statements**: each theorem of `Testing/<Mod>Csem.lean` is the record theorem.
4. **Any client**: `AnyClient.fun_spec_holds_any_of_specOK`, `AnyClient.fun_safe_any_of_specOK`
   (`CsemDirect/AnyClient/Wrappers.lean`) from the client-generic bodies, and a covered client: your program
   contains the library and is accepted (`SafeCAcceptedWF p ∧ ContainsC p F`, by `CDStmt.containsC_own`). Example:
   `Record/CDInsertionSortAny.lean` (`covered_InsertionSortLib`), generated by `tools/cdp/gen_stmt.py any`.


## 8. Non-vacuity

Both checks are mandatory for every `CSem_fun_spec_holds`/`CSem_fun_safe` statement; what the other forms need is in
[section 1](#1-what-you-get).


**Reached** (`CSem_fun_pre_reached S p "f" Pre`, `CsemTCBNonVacuity`): there exist a call of `f` reachable from an
initial state, logical variables `x` with `Pre m args x`, and a run of that call that returns. The witness is one evaluation of the executable `Cstrategy` (`CsemDirect/Exec/`), by `native_decide` unless kernel evaluation is cheap (authorised and recommended for this check only, below):
`Exec.checkPreReachedId Exec.noExt p (NameIdent.ofString "f") chk fuel₁ fuel₂` runs `main` to the call, and `chk`
decides each field of `Pre` at logical variables read from the call; then `CDStmt.pre_reached_of_check`. Example:
`Testing/CDInsertionSortCsemRun.lean`, generated by `python3 -I tools/cdp/gen_stmt.py reach InsertionSort` (table
`REACH`). The fuels of `InsertionSort` are read from the existing `CsemDirect/Exec/CD/InsertionSort.lean`; a new
program has no such file, so its entry gives them (`fuel₁` bounds the steps from the initial state to the call,
`fuel₂` the steps from the call to its return; `Exec/Run.lean`, `runToCall`, `runUntil`), e.g.

```python
REACH["MyAlg"] = {"fns": {"myFn": {"fuel": (100, 5000)}}}   # stem of myFn_spec; add "xf"/"x" if gen_stmt asks
```

then run `python3 -I tools/cdp/gen_stmt.py reach MyAlg`, and at the end `python3 -I tools/cdp/gen_stmt.py` without
arguments (it also regenerates the umbrellas `Testing/CDStmtReach.lean`, `Testing/CDStmtAny.lean`). With
allocation, use `Exec.checkPreReachedIdMay fuel inp choices p id chk fuel₁ fuel₂` (`Exec/LibcMay.lean`) and its
bridge `Exec.preReachedMay_of_check` (by C name; `preReachedIdMay_of_check` by identifier), which gives the
witness under every `S` with `LibcMayCovers S`. A kernel run too long for one evaluation
is cut into checkpoints (`Exec/Checkpoint.lean`, plans in `tools/csd-exec/ckpt_plans/`, generator
`tools/csd-exec/gen_ckpt.py`). Keep the inputs small: these evaluations are the usual memory hogs.

**The native execution check.** A reached-call witness is one concrete run, not a specification:
evaluating it in the kernel can cost hours and gigabytes, and buys nothing about the statement it
instantiates. `native_decide` is therefore authorised, and recommended, for the Boolean execution
check of a `CSem_fun_pre_reached` witness — and for nothing else. Kernel evaluation (`decide +kernel`,
checkpoints) remains allowed when it is cheap. The exception is exactly this:

- the only thing proved natively is `<execution check> = true`, in a non-trusted witness module, for a
  head of the closed list `PreReachedCheck.nativeExecutionChecks` (the generic chain and single
  reached-call checks; not a project-local check or an alias). The soundness of the interpreter against
  `Csem`, the bridges from the check to `Pre`, and the assembly of the witness stay kernel-checked;
- nothing else may depend on it: no trusted module, specification or statement of record, and no
  `PreCovers`, `Returns`, covered-client or `names_canonical` witness. A native witness is never a
  premise of another statement, and it is not an entry of a standalone project's `statements.txt`,
  whose theorems stay standard-only; the provenance instance and the textual gate below are what check
  it;
- for that one Boolean, the trusted base gains the Lean compiler and runtime, the C compiler, the shared
  libraries, and the `@[implemented_by]` / `@[csimp]` of the evaluated closure. The kernel replay
  accepts the generated axiom and does not rerun the computation.

Configuration is explicit, never a name pattern, and has two halves that are reviewed together. First,
the provenance instance names the exact axiom Lean generated (read it with `#print axioms` on the
witness theorem) in `nativePreReachedAxioms`, which defaults to `[]` in
`PreReachedCheck.check`/`report` and is forwarded by `HeldStmtCheck.check`:

```lean
SafeCompCert.Testing.PreReachedCheck.report "Foo Csem" ss cs
  (nativePreReachedAxioms :=
    [`Foo.ReachedChain.chain_ok._native.native_decide.ax_1_1])
```

The checker requires each listed name to exist, to be an axiom of that generated name shape, and to
have literally the type `decide (<execution check> = true) = true` — syntactic, no unfolding, the
canonical `instDecidableEqBool` — for a listed head at its exact arity; a witness then carries at most
one admissible listed axiom and no other non-standard axiom.

Second, the textual gate confines the tactic to the witness module. Its allowlist has one module per
line, `<path relative to the tree being checked> <exact number of uses>`:

```text
Foo/ReachedChain.lean 1
```

In this tree that file is `verifier/tests/native_decide_allow.txt`, with paths relative to the tree
root, and the gate is `python3 -I verifier/tests/check_native_decide.py`. A standalone project keeps
`native_decide_allow.txt` at its root, with project-relative paths as above, and its `check.sh` runs
`check_native_decide.py <project root> --allow native_decide_allow.txt`, failing when the script or the
file is missing. A missing module, a missing use and an extra use all fail, so the list cannot go
stale; no `axiom` token is allowed in any Lean source, which is what keeps a hand-written axiom of the
generated name out, and no other usual native spelling is accepted. An allowlist with no module at all
is the kernel-only case.

Precompiling the evaluated closure (the interpreter chain and the generated program) is an optional
speed measure for a long run, which otherwise goes through Lean's IR interpreter; no statement, axiom
or check depends on it.

**Covers** (`PreCovers p "f" Pre D abs`, `CsemTCBPreCover`): `Pre` accepts exactly the inputs of the trusted domain
`D`, each at an honest call set-up. Example: `Testing/CDInsertionSortPreCover.lean` over
`Testing/CDInsertionSortDom.lean`, with the helpers `CsemDirect/CDStmt/PreCover*.lean`.

**Optional, may-termination**: `CSem_fun_returns` statements (`Testing/CDInsertionSortReturns.lean`, proved from
`CsemDirect/Term/CDIns.lean`).

## 9. Provenance instance, axioms, gates

**Provenance instance.** A Lean file that runs `Testing/ProvenanceCheck.lean` on your statements: the trusted
modules are exactly the ones you list, the allowed constants are those of `<Mod>Src` and the program, the
identifiers are canonical, the any-client statements match the fixed ones (`AnyClientCheck`), and each statement
has its `PreReached` and `PreCovers` witnesses.


**Axioms**, in a scratch file outside the repository, `lake env lean /tmp/ax.lean` from `verifier/`:

```lean
import SafeCompCert.Testing.CDInsertionSortCsem
#print axioms SafeCompCert.Testing.CDInsertionSortCsem.insertionSort_spec
-- 'SafeCompCert.Testing.CDInsertionSortCsem.insertionSort_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Checks.** From `verifier/`:

```sh
LEAN_NUM_THREADS=4 lake build                            # builds the verifier and your provenance instance
python3 -I tests/licence/check_nosorry.py <your files>   # no sorry/admit/axiom/bypass
(cd .. && tools/replay.sh -j 8)                          # kernel replay of every built module
```


## 10. Worked example: `insertion_sort.c`

`tests/calldag/insertion_sort.c`: `insert_at(a, i)`, `insertion_sort(a, n)` and a `main` that sorts a static array
of six `int`s. Program `CDInsertionSort`, pilot prefix `CDIns`. Modules under `verifier/SafeCompCert/`:

| module | role | trusted | written by |
|---|---|---|---|
| `Testing/CDInsertionSortSrc` | the program | yes (C front end) | `csem-extract.sh` |
| `Testing/CDInsertionSortProg`, `Testing/CDInsertionSortNames` | `p`; canonical names | `Prog` yes | `csem-extract.sh --prog-module --name-ids` |
| `Testing/CDInsertionSortCsemSpec` | `InsertionSortVarsC/PreC/PostC`, `InsertAt…`, held statements `Stmt.*` | yes | hand |
| `Testing/CDSortsSpec` | `Sorted` and the shared sorting vocabulary | yes | hand |
| `CsemDirect/Pilot/CDInsProg` | program view | no | `gen_wp.py` |
| `CsemDirect/Pilot/CDInsSpec` | `insertAtSpec`, `insertionSortSpec`, `mainSpec` | no | hand |
| `CsemDirect/Pilot/CDInsAt`, `CDInsSort`, `CDInsMain`, `CDInsList` | body proofs and `SpecOK` of `insert_at`, `insertion_sort`, `main`; list lemmas | no | hand |
| `CsemDirect/Pilot/CDInsFns` | `mainPre_init` (initial memory) | no | hand |
| `CsemDirect/Pilot/CDInsTop`, `CsemDirect/Record/CDInsertionSort` | transport, conversion to the trusted text | no | `gen_wp.py` |
| `Testing/CDInsertionSortCsem` | the five statements of record | yes | `gen_wp.py` (from the held text) |
| `CsemDirect/AnyClient/CDInsAt`, `CDInsSort` | client-generic bodies | no | hand |
| `Testing/CDInsertionSortAnyClientSpec`, `Testing/CDInsertionSortAnyClient` | libraries `InsertAtLib`, `InsertionSortLib`; four `_any` statements | yes | hand; `gen_stmt.py any` |
| `CsemDirect/Record/CDInsertionSortAny` | any-client proofs, covered client | no | `gen_stmt.py any` |
| `Testing/CDInsertionSortCsemRun` | `insertionSort_pre_reached`, `insertAt_pre_reached` | no | `gen_stmt.py reach` |
| `Testing/CDInsertionSortDom`, `Testing/CDInsertionSortPreCover` | domains; `insertionSort_pre_covers`, `insertAt_pre_covers` | `Dom` yes | hand |
| `Testing/CDInsertionSortReturns`, `CsemDirect/Record/CDInsertionSortRet`, `CsemDirect/Term/CDIns` | may-termination | `Returns` yes | hand |
| `Testing/CDProvenance` | provenance instance of all CallDag programs | checker | `gen_wp.py` |

Hand-written proof size: about 600 lines for the fixed-program pilot (`Pilot/CDInsSpec`, `CDInsAt`, `CDInsSort`,
`CDInsMain`, `CDInsList`, `CDInsFns`) and about 330 more for the client-generic bodies (`AnyClient/CDInsAt`, `CDInsSort`).

