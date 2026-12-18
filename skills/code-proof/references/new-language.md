# A new or lacking language

Preflight reports which language subsets the semantics currently supports. Adding a missing language, porting to another compiler version, and expanding an existing subset each constitute a separate scope. Observe the semantics' `AGENTS.md`, which mandates fail-closed translation, construct evidence, and no weakened tests; its "Adding a language" section specifies the components a complete addition requires. The present guide addresses only the project-side coordination for such work.

## Before you start: the cost, and the trusted suite (STOP)

Even a small target may demand several days to build a new interpreter or frontend together with its supporting evidence. Base the estimate on which components are missing rather than how many lines the target contains. First explore reusing an existing supported subset or adopting a narrow, effects-aware contract, and avoid constructing a full language implementation when either option is adequate. When an extension remains unavoidable, put the consequential option to the human:

- **extend flight support**: fits cases requiring a reusable mechanical translation;
- **use breeze** (`breeze/BREEZE.md`): fits an immediate investigation of an agent-written encoding, supported by a ledger and native replay while preserving its narrower source-fidelity claim.

Outline how the work breaks down and suggest a route, waiting for agreement whenever the choice would alter the agreed scope. Mutual agreement established by testing bolsters confidence in the semantics without proving fidelity. Present the following to the human as a single numbered set:

- **the reference implementation and its pin:** the compiler or runtime production actually uses, its precise version, meaning-changing flags, and target, as captured by step 2's pin;
- **the trusted suite:** a suite maintained by the language's implementers themselves, pinned at that same version, together with the portions exercising constructs identified during the survey. Examples:
  - Go: the Go compiler repository at the production tag, its `test/` directory;
  - Python: the reference interpreter's repository at the production tag, `Lib/test`;
  - Java: the OpenJDK `test/langtools` and `test/jdk` suites;
  - JavaScript: test262.
- **how the oracle runs a program:** compilation followed by execution, or interpretation, along with modes that surface undefined or implementation-defined behaviour, such as the race detector, sanitizers, and debug builds;
- **whether a lower-level reference can be proved against, and at what price:** an ISA, bytecode, or virtual-machine model, or the language's own interpreter when it is written in a language we already model and the evaluator and runtime subset it uses fit that semantics (`assembly-refinement.md`). Pricing it here is what makes it a choice rather than a discovery in step 6.

Before putting a suite selection forward, inspect every file and module within the fetched tag, because a module recalled from memory might be absent at that tag. Enumerate the tools the work will fetch or install, including the suite's repository, the toolchain, and any tree-sitter grammar, so approval encompasses them. Begin only after the human approves. Log the approval in `NOTES.md` as an owner ruling, and pin the suite in `semantics/corpora/manifest.toml`, fetching rather than copying it for licence reasons. Tooling beyond the approved list triggers a fresh STOP.

## Does the language fit `Core/`?

`Core/` serves as the interpreter for the C++ slice, under namespace `Cxx`, and is shared between C and C++. Its values are tree-shaped with value semantics, integers carry kinds together with ranges, and undefined behaviour appears as an outcome. A language granting identity and aliasing to values, such as Python lists and Java objects, employing unbounded integers, or lacking undefined behaviour cannot fit that design without altering it for all languages. In that situation, place its own interpreter under `Languages/<Lang>/Semantics/`, constructed in the same style as an executable that recurses structurally on fuel, and explain the reasoning in `Languages/<Lang>/README.md` so reviewers recognize a considered decision rather than a departure from the layout the README prescribes.

The kernel has to be able to evaluate the interpreter: counterexamples should rely on kernel computation through `decide +kernel`, never `native_decide`. Exercise equality and reduction over the language's value types, and where generated equality fails to reduce sufficiently, provide structurally recursive `beq` functions. Include a small `decide +kernel` execution test starting with the first commit.

## Wiring a new language into the semantics

The initial commit for a language enables `semantics/ci/check.sh <Lang>` to execute at all, and every subsequent commit must build and pass independently from a clean export: run `scripts/commit-check.sh <semantics> origin/main -- ci/check.sh <Lang>` before publishing. Building in the working checkout proves nothing: its `.lake` contains builds from later commits, and empty directories (a `lean_lib` glob over `Lang/Proofs/` with no file yet) exist there but not in git. The first commit includes:

- a `lean_lib` for it in `lakefile.toml`, with its root added to the axiom check's roots in `ci/check.sh`;
- a `<lang>_gates` function and its arm in `ci/check.sh`'s language `case` (unit tests first, conformance once the harness exists);
- the language in the CI configuration, where the checkout has one.

These files require closer review, so submit this commit upstream as a standalone pull request (`semantics/AGENTS.md`, "Workflow").

## Work tracks

Run substantial independent tracks in parallel where the measured memory budget permits, using isolated worktrees and build directories. Keep dependent stages ordered and use fewer tracks for small extensions. `memguard.sh` shares admission slots; it caps memory only with a working systemd scope. On macOS or another host without that scope, heavy jobs run serially under a tested process-tree watchdog. Independent lightweight tracks may remain parallel. Integrate onto the agreed project branch; each track reports evidence for its constructs or primitives.

| Track | Builds | Done for a construct when |
|---|---|---|
| semantics | interpreter rules under `Core/` or `Languages/<Lang>/Semantics/`, with library models in `Languages/<Lang>/Lib/` | handwritten programs agree with the oracle, and a mutant targeting its rule is killed |
| translator | AST export and frontend in `Languages/<Lang>/Frontend/`, alongside `FEATURES.md` | the construct is listed in `FEATURES.md`, then translated or rejected with a reason, never dropped silently |
| primitives | the language and OS primitives identified by the survey (goroutines and channels, files, clocks, threads, allocation, panics), each as a Lean model or an environment contract | every primitive the code calls is modelled or contracted, and the contract is the weakest that works |
| conformance | `Languages/<Lang>/oracle.toml`, the oracle harness, the language drivers (difftest, suite runner, mutation, a program generator), plus handwritten and rejection programs | selected suite tests run through the drivers each yielding a verdict; the generator corpus agrees; every mutant is killed |

Begin with integers and control flow, then proceed through the constructs the survey lists, prioritising the most frequently used.

### Conformance evidence

- **Drivers are per language.** A language with a plug-in (`Languages/<Lang>/Conformance/oracle/hooks.py`) runs through the shared `semantics/tools/langdriver.py` and `langmutate.py`, as C and C++ (`Languages/Cpp`) do. A language that does not fit them writes its own, reading and writing the results store (`semantics/tools/README.md`): index every layer by all of its inputs.
- **A generator and mutants from the first construct.** Agreement on handwritten programs alone is weak evidence: run mutation testing on them and a type-directed random generator alongside them. Measure the generator's outcome mix (a corpus mostly ending in the same runtime error tests little) and steer it.
- **Model the implementation's limits**, or the oracle and the interpreter will disagree there: call depth (pin the oracle's recursion limit and model it), index and size limits (the implementation's index type), memory (cap the oracle's address space).
- **Never discard one-sidedly.** Drop a case only when both sides fail to decide it in the same way (the interpreter out of fuel and the oracle timed out). An interpreter ending in out-of-fuel where the oracle returns a value is a divergence: discarding it lets a wrong rule pass.
- **Mutation testing needs a passing baseline**, and an infrastructure error never counts as a kill.
- **Frontend: compile first.** Run the implementation's own compile step on the program before translating it, so compile-time errors (`break` outside a loop, duplicate parameters) become rejections rather than translations. Reject any definition shadowing a name the translator treats specially (a builtin, an exception class).
- **Reuse the shared emitter** (`Core/Frontend/lean_module.py`), parameterised by imports and namespace: it carries fixes (`maxRecDepth`) that a copy loses.

Brief each track following `working-loop.md`, and notify a running track when another track's result changes its work (a new syntax node, a new primitive).

## The translator: pick a route per language

The translator must remain fully mechanical. The source parsing is done by a tool, never by an LLM. Choose the route and record the choice and its rationale in `NOTES.md`:

1. **The compiler's own AST or IR** applies when the compiler can export one: clang `-ast-dump=json`, `go/ast` and `go/types` through a small Go program, Python's `ast` module, and the `javac` tree API. This is the best route because it sees what the compiler sees, including types and implicit conversions.
2. **A tree-sitter grammar** can be used, extended, or written when the compiler exports nothing usable. It provides syntax only. The translator must therefore resolve types and implicit conversions itself, and that logic must be tested hard. Every inferred rule counts as a construct with its own evidence.
3. **Another maintained parser library** for the language applies under the same conditions as route 2.

Whichever route is chosen, the parser and its version belong to the trust base. Add a row to `TRUST.md` for it. The translator must be fail-closed: classify every node kind in `FEATURES.md`, and treat an unclassified one as an error. Check its output in as a lockfile.

## Upstreaming

Work inside `semantics/` on its `dev` branch. Create one commit per construct, library entry, or primitive, with its evidence included. Ensure that `semantics/ci/check.sh <Lang>` passes on each commit. The project builds against it there via `path =` in `.code-proof/flight/lakefile.toml`.

Upstreaming is a separate phase with a dedicated stop rule, agreed with the human before it starts. The agreement covers the PR's scope, the review it receives from a panel of fresh reviewer agents with every finding refuted before acting, and what "ready" means. Without such an agreement, review rounds and fixes expand without end. Before publishing:

- Ensure that `scripts/commit-check.sh` passes on the whole range, with the language's gate.
- Ensure that the evidence in every commit message comes from a command run at that commit. Delete any claim that was not run instead of softening it.
- Ensure that `gh` and an `origin` remote exist on the semantics checkout, and the preflight reports both. If they do not exist, the human pushes, and the agent says so before the phase starts.

Follow the pull-request scope described in the "Workflow" section of `semantics/AGENTS.md` when a batch is tested. Publish or contact maintainers only with the user's explicit authorization. A local commit or green CI does not grant that authorization. Project-specific APIs, macros, and markers stay in the project overlay.


Before a milestone, change the project pin back to a published semantics commit.
