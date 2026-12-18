# The semantics and the frontend

Common semantics live in `semantics/` within this skill's directory, and every subsequent path naming a semantics file is interpreted relative to that location.
Before altering anything there, consult `semantics/AGENTS.md`, which controls all modifications. The present document explains consumption by a verification project and the notion of compiler-grade testing. Examples use C and C++ (`Languages/C`, `Languages/Cpp`); `new-language.md` describes the same procedure for adding another language.

## Shape

Semantics here use a **deep embedding**: the frontend produces syntax types (`Program`, `Func`, `Stmt`, `Expr`), and an interpreter consuming fuel assigns them denotation. Accepted as a trusted definition, the model stays compact, explicit, and executable. Executability lets the Lean kernel compute with it, turning a counterexample into a theorem.

- **Outcomes:**
  - `ok`;
  - `fault`: an exception, abort, or violated check;
  - `ub`: behaviour the language leaves undefined, hence a failed proof obligation;
  - `stuck`: constructs outside the modelled subset;
  - `outOfFuel`.
  Fuel monotonicity follows as a metatheorem: termination at one fuel level implies identical results at any greater fuel.
- **Values** mirror the abstraction level of source code:
  - integers of fixed width, together with explicit conversions;
  - byte sequences ordered lexicographically;
  - records: Thrift optional fields as a set bit plus a value;
  - vectors, options, ordered maps;
  - unordered containers, whose nondeterministic iteration order is an oracle argument;
  - f64 represented as IEEE bits, with each operation delegated to a certified library routine (FloatLib).
- **Library models** (the C library, `std::`): each entry is either a Lean function or a contract (`std::sort` = some sorted permutation), validated against the actual implementation.
- **Environment contracts** cover calls out of the translated world (RPCs, storage, flags). A sound over-approximation must capture pertinent results, faults, and effects; return-only havoc requires evidence for a frame asserting unchanged state and effects, otherwise nondeterministic state transitions require modelling too. Weaken contracts to determine what the proof needs, without claiming to establish their truth. Where callees are accessible, translate them (`assumptions.md`, "Trust minimisation"); dependencies needing stronger guarantees receive explicit reviewed models (`environment-models.md`).
- **Purity and droppable calls.** Dropping a call requires evidence that the skipped portion cannot affect relevant state or effects, introduce a fault or UB, or alter termination. Apply an appropriate body checker or translate the callee; a whitelist based only on names stays as `TRUST.md` debt. Operand evaluation must always remain. Document the abstraction's observable behaviour and applicable domain. A proof-required stronger environment contract is a human trust decision, not an inferred fact.
- **Project overlay:** everything that belongs to this project and not to the language: its own APIs, logging and check macros, opaque classes, flags, markers, source roots. Two parts:
  - `.code-proof/flight/overlay.json`, read by a frontend that takes one (`--overlay`);
  - `Overlay/` in the project's Lean, the models and contracts behind those entries.
  Project-specific material never belongs in the shared repository.

## The frontend is mechanical and fail-closed

1. Parsing must be tool-driven with production flags, never manual or LLM-produced. For C++ (`Languages/Cpp`): `python3 <skill>/semantics/Languages/Cpp/Frontend/cpp2lhl.py --src File.cpp --module Proj.File`, using the pinned clang++ declared in `Languages/Cpp/oracle.toml` (`$LEANSEM_CPP`, `toolchain.py`) together with its flags; divergence in a production flag (`-std=c++17`, `-funsigned-char`) demands a STOP (`oracle-pin.md`).
   C sources (`.c` files, plus `.h` where a project has no C++ sources) require a separate frontend and must not go through the C++ one: `python3 <skill>/semantics/Languages/C/Frontend/c2lhl.py --src File.c --module Proj.File`, using the pinned clang declared in `Languages/C/oracle.toml` (`$LEANSEM_C`, `toolchain.py`) together with its flags; divergence in a production flag (`-std=gnu99`, `-funsigned-char`) demands a STOP (`oracle-pin.md`). Additional languages are covered in `new-language.md`, including compiler-AST and tree-sitter approaches.
2. Each language feature must either produce an error naming that feature or receive a model agreeing with all conformance suites and differential tests. Classification of every AST node kind and cast kind lives in `semantics/Languages/<Lang>/Frontend/FEATURES.md`, with unclassified constructs treated as errors.
3. Each rejected near-miss requires a rejection program carrying an `expect-reject: <reason>` line.
4. Checked-in translations under `Translated/` act as a lockfile, and `check.sh` regenerates them and fails upon any discrepancy. Caching keys on a hash spanning frontend sources, compiler, flags, and every included file.
5. Each module emits per-function lookup lemmas (`lookup_f = some f := rfl`), preventing proofs from unfolding the complete program.

**Frontend near-misses.** Probe narrowing conversions, qualified types, and any construct where accepted syntax might discard behaviour. A missing conversion may alter a returned value; each suspected gap needs a minimal program that is either correctly modelled or rejected.

**Dropped calls still evaluate their operands.** Even when a frontend drops a statistics or logging call, its arguments must still be evaluated because they can read freed or null state, overflow, or invoke effectful functions. Such a correction counts as a soundness fix: the translation grows, and the proofs are re-established (`properties-and-pinning.md`, "The fingerprint"). Other silent losses to test for: `emplace_back` appending its arguments unconverted; a qualified type compared with its whitespace dropped (`const ns::T` as `constns::T`).

## Test it like a compiler

**Criterion, per program:** the frontend rejects it, or the Lean run agrees with the pinned compiler on output and final state. Every function the properties need must be accepted.

1. **Oracle:** execute each program against the pinned reference implementation under modes exposing undefined behaviour. For C and C++: `semantics/tools/langdriver.py --lang C` (or `--lang Cpp`) with `Languages/<Lang>/Conformance/oracle/hooks.py` (O0, O2, and a sanitized O0, using the clang or clang++ of its `oracle.toml`). Project programs use `.code-proof/flight/oracle/oracle-modes.sh` with production flags; set `ORACLE_LINK_FLAGS` to the profile's `link_flags` where the platform requires them for linking.
   - A disagreement between `-O0` and `-O2` must not count as a passing value comparison; preserve both outcomes and investigate them. UB in C/C++ source identified by UBSan must correspond to Lean `ub`; separately specified non-UB failures use their appropriate fault/exception outcome. Optimizer disagreement alone does not prove UB and cannot be silently discarded.
   - For nondeterministic programs, verify the compiler's output belongs to the set permitted by the semantics.
2. **Corpora, in order:**
   1. Handwritten programs: cover each modelled feature once, and likewise include the rejection programs;
   2. Programs produced by generators (`Languages/<Lang>/Conformance/generators/`), shaped according to the idioms the code uses (integers at type boundaries, containers, control flow);
   3. Trusted third-party suites that the human has approved:
      - C++: `g++.dg/torture` from GCC, YARPGen, and the `libc++` tests (candidates for `Languages/Cpp` until it adopts them; the human approves them first);
      - C: GCC `gcc.c-torture/execute`, plus c-testsuite (these remain candidates until the C semantics adopts them: see `semantics/Languages/C/README.md`, "Gaps"; the human must approve them beforehand);
      - Another language: the test suite shipped by its implementers (`new-language.md`).

      Adopted suites are pinned in `semantics/corpora/manifest.toml` and fetched into `$LEANSEM_CORPORA`, never copied, because of their licences.
   4. **A held-out portion** drawn from the generated corpora: it stays unseen throughout development and runs only once for each milestone.
   The drivers live under `semantics/tools/` (`README.md` there defines the interface): `langdriver.py --lang <Lang>` runs the frontend, oracle, and interpreter on each program's cases for every language with a plug-in (`Languages/<Lang>/Conformance/oracle/hooks.py`), and the language's `Conformance/features_test.py` checks `FEATURES.md` together with the rejection programs. Outputs are cached under `$LEANSEM_RESULTS`, with a key covering every input.
3. **Corpus power.** Apply mutation to both the semantics and the frontend (`semantics/tools/langmutate.py --lang <Lang>` over the language's `Conformance/mutants.py`); every mutant must be killed.
4. **What the proofs use:** identify the rules, syntax features, and library entries reachable from the proved theorems and compare that set against the language's rule-coverage evidence. Direct new testing toward used rules still lacking evidence. When a proof begins relying on something never measured, `check.sh` fails. The project-side tool for this remains to be written (a pending step in `check.sh`). C and C++ (`Languages/Cpp`) have no rule-coverage data yet: for those projects `check.sh` marks the step N/A based on the pin's `source`, while `TRUST.md` continues to list the used-subset row as a gap.
5. **End to end.** Run every translated function against its real compiled counterpart: build a harness binary that links the real code (a target of the production build) and feed it random and boundary inputs, in every `check.sh`. Exercise library models against the real classes in the same manner. Express the cases as data rather than code: a `static const` table holding inputs and expected outputs, iterated from inside `main()`, instead of a separate source-code call for each case. Derive compile/run bounds from measured small-case cost through the runner's timeout facility (or `timeout` where that is available), keep the output, and let the runner manage completion. An incomplete check arising from a timeout belongs in `LOG.md` as such, never as agreement. Native comparisons and library tests need the same approved isolation as replays (`findings-and-trust.md`), including verified scratch state and no production/shared-state effects.
6. **Divergences** go into `semantics/Languages/<Lang>/DIVERGENCES.md` with the program, both outputs, the cause, and the fix.

## Contributing back

Do the work on the `dev` branch of the checkout behind `semantics/`, honouring its `AGENTS.md` ("Workflow"):

- One construct per commit, shipping its evidence alongside it;
- `semantics/ci/check.sh <Lang>` passes on each commit;
- Ahead of review, and ahead of any project pin moving to it: run the full `semantics/ci/check.sh` (covering every language the change touches), unsharded, on that exact commit, with every optional test profile installed (headers, libraries), and name each step it skipped in the request;
- Follow the pull-request scope/review instructions in its `AGENTS.md` ("Workflow"); publication, outreach, and merge still require explicit authorization from the user.

Parallel tracks (`new-language.md`) stay on disjoint files; you integrate and commit.

When expanding the semantics, update the project's `lakefile.toml` to point at the local clone (`path = "<skill>/semantics"`, as the comment in the template shows), at `dev`. Return to a pinned `git`/`rev` once the project reaches a milestone.
