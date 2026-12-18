# Flight lane (mechanical translation and a tested semantics)

This guide is the destination reached after `SKILL.md` routes to the **flight** lane, read together with the shared ground rules for all lanes in `SKILL.md`. It hunts for defects and targets properties that span functions, shared state, and protocols: source is mechanically translated into a Lean semantics that is itself tested against the language implementation, and the property is then proved or refuted over that translation. Its reports carry the label `flight lane`.

Skill scripts and references (`scripts/`, `references/`, `templates/`) are relative to the skill's folder, the parent of this file's directory. Project paths such as `.code-proof/flight/` and `.code-proof/drafts/` are relative to the target repository (the working directory).

## Ground rules

- **The human owns:**
  - the properties and their chosen readings;
  - the pinned statements (`pinned/`);
  - the abstract model and the abstraction map (α) used to justify refinement;
  - each policy decision;
  - all contact with the owners of the code.

  You produce drafts; the owner authors `Props/` and `pinned/Pinned/Challenge.lean`.
- **Draft pull requests** may be opened and refreshed without limit: a single logical change per commit, and each commit builds and runs `check.sh --allow-pending` cleanly (exit 0 when all steps pass, exit 2 when only pending steps remain, never exit 1; plain `check.sh` exits 1 while any step is still pending). Publishing a branch or PR externally needs the user's explicit authorization (`references/new-language.md`); a local commit does not grant it.
- **The shipped semantics and frontends are bootstrapped examples, not complete.** They exist to help you start. Expect gaps and verify coverage before relying on any construct.
- **Extend the semantics** when it cannot express what the code does, or create one where the language has none. Leave the code under check untouched.
- **Trust minimisation.** Translate the callee first, then fall back to a sound over-approximation, then to a mechanically enforced assumption. Fix gaps a frontend change or the translation itself can close. A narrow, owner-approved temporary concurrency premise stays explicitly unproven (`references/assumptions.md`); that is not enforcement. Repeat this policy inside every subagent brief.
- **Prove in modules, against contracts.** Pick helpful code and API boundaries and export only the guarantees clients need, backed by justified preconditions plus explicit safety and frames. Prove providers on their own; clients rely on the contract theorems. Contracts still unproven inside remain obligations, never settled trust. Adopt the acyclic Lean layout and measured incremental build rules in `references/proofs.md`; hard proofs need diagnosis before they become findings.
- **Close gaps where you meet them.** Frontend work, translation, tooling, and proofs matter equally. A proof agent blocked by a gap fixes that blocking gap, with its tests, rather than parking it as a TODO; the fix must pass step 4's conformance gate to count. Ask only when a gap cannot be solved, or closing it would alter the semantics core, a pinned statement, or a policy.
- **Replays are network-isolated**: a network namespace with no outbound connection (`references/findings-and-trust.md`).
- **Heavy commands** go through `scripts/memguard.sh`; no more than `MEMGUARD_SLOTS` jobs may build at once, and fewer when measured headroom demands it. Slots are not a hard memory cap. If preflight cannot verify a capped systemd user scope, stop heavy work until the backend is usable (`references/working-loop.md`). Log and diagnose a cap kill before retrying.
- **Keep three files current:**
  - `NOTES.md`: design, owner rulings, TODO, findings;
  - `LOG.md`: one line per event;
  - `DECISIONS.md`: the queue of open questions for the human.
- **STOP** signifies: write the question into `DECISIONS.md`, report it, and block only the work that needs the answer. "Keep working on everything else" means this lane's own unblocked work, never another lane's method under the `flight lane` label. A subagent that reaches a STOP which blocks the lane's core (translation, the reference pin) finishes its run with a report instead of drifting to whatever is technically unblocked. End the loop and wait when nothing remains unblocked. Never act on your own answer to a question about something the human owns.

## How the flight lane works

LHL stands for **Leanified Hoare Logic**: program logic expressed as Lean definitions and proved sound against an executable semantics, so each proof bottoms out in the Lean kernel. The default path below uses no explicit Hoare rules; they are an optional intermediate layer (`references/hoare-logic.md`).

A Lean proof settles *Model ⊨ Property*. Joining that result back to the source program also relies on the translation and on the semantics. The model is checked against the translation; the rest of the trusted components and their evidence are recorded separately:

1. **Translate mechanically.** A frontend, the translator, parses the source with a tool rather than an LLM, ideally the compiler's own AST, and emits Lean syntax. The output is checked in like a lockfile and regenerated on each check.
2. **Interpret it with a shared semantics.** The semantics is trusted as a definition and validated like a compiler, against the pinned reference implementation that production itself uses (but using modes that expose undefined behaviour, such as sanitizers), plus a trusted test suite.
3. **Write a proof-oriented model** per function: plain, efficient, idiomatic Lean. Its correspondence to the translation must be proved; the model itself is not trusted.
4. **Prove the translation computes the model** (simplified: `run P f args = .ok (model args)`), bottom-up through the call graph.
5. **Prove the property over the models,** then compose upward to the statement the human has approved.

After a source change, regenerate the translation and recheck that its model correspondence still holds. The changed behaviour may invalidate the proof; an equivalent implementation may still satisfy it.

**Status at any time:** `scripts/status.sh [.code-proof/flight]` prints, in seconds and without Lean, the size of the survey, functions translated, theorems proved at the last probe, open decisions, the heavy jobs running and since when, and the tail of `LOG.md`. The human may run it whenever; the agent prints one status line on every timer wake while work runs (the working loop).

**Progress visuals and proof graphs:** Instead of running a live web UI, the agent proactively reads `STATUS.json` and `STATUS.md` (which are derived from the Lean build), `obligations.toml`, `TRUST.md`, and `NOTES.md` and generates and refreshes static Markdown summaries, rendered progress graphics (always deriving obligation progress, pinned headline theorems, and open external/TCB assumptions from `STATUS.json`, `obligations.toml`, and `TRUST.md`, plus optional findings, severity, and broken-contract panels only when structured findings exist and showing `"not recorded"` otherwise), and modular assume/guarantee proof-dependency graphs at milestones and status updates without waiting for the user to ask (`references/progress-visuals.md`).

`semantics/` holds the shared semantics; the skill reads it only through that path. Pins and links live in `config.env`.

**Language support.** The semantics ships subsets of 15 languages, with preflight reporting their implementation and testing status; C (a C17 slice with its own frontend `c2lhl.py`) is among the most complete; C++ is `Languages/Cpp`, a C++20 slice at about C's depth plus function templates (frontend `cpp2lhl.py`); C is `Languages/C`, never C++'s frontend. A language it lacks, or only partly covers, is work rather than a stop: build the semantics and the translator for it, as needed, inside `semantics/`, test them against the pinned implementation according to step 4, and offer them upstream (`references/new-language.md`).

## Steps

### 1. Preflight

```bash
bash scripts/preflight.sh --lane flight <source paths under check>
```

(`CODE_PROOF_LANE=flight` also works.) Flight omits the Breeze launcher check but still runs the shared Lean checks. It additionally checks the shared semantics and its toolchain, and reports each language of the target as one of:

- **ready**: `Languages/<Lang>/` has an `oracle.toml`, a frontend, and its `FEATURES.md`;
- **lacking**: `Languages/<Lang>/` exists but some of those parts are missing;
- **missing**: there is no `Languages/<Lang>/` at all.

"Ready" says nothing about the code under check. Where the frontend can report it (Python today), preflight also counts the functions that translate. A rejection is step 4's gate, asked now: a **STOP** for building the semantics (days, for the subset the code requires), breeze now, or park. Once the human approves building, rerun with `CODE_PROOF_BUILD_APPROVED=1`.

When the default `python3` is not the pinned interpreter, preflight looks for one (`python3.12`, `uv python find`, uv-managed installs) and prints `export LEANSEM_PYTHON=...`: run that export in your shell before the later steps, which read `LEANSEM_PYTHON`. Without a pinned build it STOPs with the `uv python install` remedy.

Lacking and missing languages are warnings: they become step 4's work. Disk space, jq and buck2 are warnings too. An unusable memory-guard backend is a STOP.

**Done when** it prints `PREFLIGHT OK`. Record each language's status in `NOTES.md` once step 2 creates it. Any `STOP` line is a **STOP**.

### 2. Scaffold the project and pin the reference implementation

```bash
bash scripts/init-project.sh <Name> .code-proof/flight
```

The project depends on semantics through the filesystem path form (`path =`), so it functions offline and gives step 4 its extension point. When sitting behind a proxy, set `HTTPS_PROXY` ahead of `lake update` (`config.env`).

Pin the compiler or runtime that production actually runs: the precise version, the flags that change meaning, the target, and the build mode. Derive those from the build configuration, never from recollection. Confirm with the human which mode production ships (for C++ the debug and release variants differ in `-O`, `NDEBUG`, and sanitizers) and note it in `NOTES.md`; the value of the pin depends on that answer. For C and C++, derive it with `scripts/cdb-oracle-pin.sh` from your build's compilation database (`compile_commands.json`: CMake, Bear, or the build system's export):

```bash
bash scripts/cdb-oracle-pin.sh --mode <production mode> --label <target> --out .code-proof/flight/oracle compile_commands.json [source file]
```

This produces `oracle.overlay.toml` together with the compilation database, every `directory` made absolute. A pin script specific to the build system can generate the database and invoke it.
For C (`.c` files, with the pin in `semantics/Languages/C/oracle.toml`), plus other languages and their pitfalls, see `references/oracle-pin.md`.

**Done when** all of these hold:

- `lake build` succeeds inside `.code-proof/flight/`;
- `NOTES.md` records the mode with the human's confirmation attached;
- `.code-proof/flight/oracle/oracle.overlay.toml` contains no `FIXME` (authored by hand when no script exists);
- when `semantics/Languages/<Lang>/oracle.toml` exists, each deviation from it in version, standard or edition, target, or semantic flags is gone or has been resolved by the human; when it does not exist, step 4 promotes this pin into that role. Any leftover deviation is a **STOP**.

### 3. Survey the code

Dispatch read-only subagents to chart:

- which functions back each property;
- who calls them;
- what state they touch;
- which configs and settings drive them.

Validate every `path:line` against the tree as it stands today. In `NOTES.md`, capture the language constructs, library and runtime calls (standard library, OS primitives like files, clocks, threads, channels), and environment entries (RPCs, storage, flags) the code depends on. Capture also state reachable from another thread (`references/concurrency.md`) and dependencies below the code (other services, libraries without source, the operating system), whose behaviour beyond "any value" turns into explicit models (`references/environment-models.md`).

Place the call graph into `.code-proof/flight/obligations.toml`: give each function an `[[fn]]` entry carrying its `function = model` theorem name, callees, and `source` (`path:line`), and after step 5 names each property, give it a `[[pinned]]` entry with a one-sentence `description` for the human. `scripts/status.py` renders that file as the progress graph. For each callee that remains untranslated, create an `[[assumption]]` (environment contract or model, mirrored by its `TRUST.md` row) and name it in the function's `assumes`; present intermediate theorems (properties over the models, composition) as `[[prop]]` entries that pinned ones `needs`. The template enumerates every field; keep them fresh as the plan evolves, since the progress graph comes from it (`estimate_h` values are only type-checked; no ETA is computed).

**Done when** all functions the properties require are listed with callees, and every construct and call has a classification: translatable now, missing from the semantics, or environment (an RPC, storage, or a flag). If an environment entry's callee could be translated, flag it for translation rather than contracting it away. For genuine environment entries, start with conservative return, effect, and outcome models. A frame claiming unchanged state needs evidence; nondeterministic return values alone do not establish that frame. Ask only when a proof demands a stronger unproven contract (`references/semantics.md`).

While the graph is fresh, mark contract seams for step 6: boundaries between modules, joints inside a module, and each genuinely shared object together with the API guarding it (its contract holds everything concurrent about the unit). Express each planned internal contract as a `[[prop]]` obligation, so progress measures discharging it.

When promotion seeded the survey (`SKILL.md`, "Promotion"), take the ledger rows as the starting point. Then start the scout (below).

### 4. Translate, and build or grow the semantics until every needed function is accepted

**Translation is a gate.** The frontend is fail-closed and never guesses: it translates only what it has a rule for, and rejects everything else with a clear explanation. Should the survey need a function that gets rejected and extending the semantics lacks approval (or is impossible), flight stops here: write the gap table (construct, function/line, rejection reason) together with the cost into `NOTES.md` and `DECISIONS.md`, and **STOP** with three choices:

1. build the semantics for the subset the code requires (days for interpreter, translator, drivers, generator, proof tooling, review);
2. run breeze now (minutes, arbitrary language, `breeze/BREEZE.md`; advised for small code);
3. park it.

Step 5 may meanwhile draft statements as text alone; keep falsification off, and let no replay count as a flight finding.

Once approval covers extending or creating the semantics, follow `semantics/AGENTS.md`. Work inside `semantics/` on its `dev` branch; projects build against it there. After testing a batch, propose it upstream as a pull request, following `semantics/AGENTS.md` ("Workflow"), with one construct per commit.
For a lacking or missing language, put forward the **trusted suite** and the reference-implementation pin together with the price: for instance, the language's compiler repository cloned at the tag for the production version, plus the portions of its test directory covering the constructs the survey found (verified in the fetched tag, not from recollection). **STOP** for the human's choice and approval, then start without waiting further.

Split the work into parallel tracks, one subagent each, over disjoint files (no more than `MEMGUARD_SLOTS` building at once):

- **semantics:** build interpreter rules and library models, one construct at a time;
- **translator:** export the AST and build the frontend into the semantics' syntax, with `FEATURES.md`;
- **primitives:** cover the language and OS primitives the code uses, modeling or contracting each;
- **conformance:** provide the oracle harness, the language's drivers (difftest, suite runner, mutation, random program generator), plus handwritten and rejection programs. Generator and mutation testing begin with the first construct: agreement on handwritten cases alone gives weak evidence.

The tracks, translator routes (compiler AST, tree-sitter, or another parser), and upstreaming live in `references/new-language.md`. Testing the semantics like a compiler is in `references/semantics.md`.

**Refinement to a lower-level reference.** If a second, lower-level description can be brought into Lean, offer the human here, with its cost, refinement to it, proved in step 6: a formal instruction-set (ISA) model for natively compiled code — Sail is the premier example — giving per-artefact translation validation, a bytecode or virtual-machine semantics, or an interpreter or emulator in a language we already model, as when a new language's C interpreter fits our C semantics. Keep the language (PL) semantics anyway, for modular contracts, concurrency at that level, and curation of the shared semantics, and read `references/assembly-refinement.md` before pricing it: what can serve as the reference, the statement and its undefined-behaviour asymmetry, the concurrency limits, and `sail-arm` in Lean. None of this proves the compiler or interpreter, or our semantics, correct against the language standard, and whatever runs below the reference stays trusted (`TRUST.md`).

**Done when** all functions in the survey translate, every semantics commit clears `scripts/commit-check.sh` (a clean export of each commit, built and gated), and `check.sh` clears all of:

- the lockfile for the translation;
- conformance with the pinned reference implementation and approved suite;
- an end-to-end test of every translated function against the real compiled function.

### 5. Draft the properties (STOP)

Park drafts under `.code-proof/drafts/` (init-project.sh prints its location; it sits in `.git/info/exclude` so drafts stay out of the repository (in a Sapling `sl` checkout, which has no `.git/info/exclude`, add the rule to `.gitignore` when `ui.gitignore=True`, or to a gitignore-format file configured via `ui.ignore` (`sl help config.ui`); confirm with `sl debugignore <path>`); when there is no VCS checkout, omit the exclude entry, commits, and rebases, and identify originals by sha256) pending approval:

- a computable specification;
- an explanation for every choice;
- each ambiguity broken into numbered readings (B1, B2, ...) with options and a recommendation.

Pick negative evidence per property: a historical back-test when a fix exists, else owner-approved negative/spec checks that make violating behaviour fail. Note expected failures; fix variants built in scratch need a user request. On concrete inputs, try to falsify each statement before proposing it, supply a witness showing its hypotheses can hold, and pair it with a safety companion (no `stuck`; no `ub` where the language has undefined behaviour). Classify every flag in it before it becomes a hypothesis. See `references/properties-and-pinning.md`.

**STOP** for approval: present the readings of a single statement together, then separate decisions one at a time. Each waits in `DECISIONS.md` while the human is away; meanwhile keep proving `function = model`, which does not depend on the statements.

**Done when** `NOTES.md` records an owner ruling for every drafted statement, and each one approved lives in `Props/` plus a restatement in `pinned/Pinned/Challenge.lean`.

### 6. Prove

Construct the proof from the bottom up:

1. equations for constructs;
2. function = model, across every function in the call graph;
3. the property over the model;
4. composition across the reach set;
5. then path, object, or protocol level as needed.

Begin with the postcondition for runs that end. Next prove no undefined behaviour and no stuck state (together with the postcondition, fault-avoiding: the primary goal). Next termination, where reasonable. See `references/proofs.md`. Route shared state through a shared-state classifier and the concurrency pattern (`references/concurrency.md`; no classifier is shipped yet, so the project writes one); route properties across invocations through the dependency models (`references/environment-models.md`).

Arrange this order around the contracts singled out in step 3 (`references/proofs.md`, "Modular contracts"). Keep their definitions, provider proofs, and client/composition modules acyclic. Export only the contract vocabulary and proved theorems clients need; then a private implementation change can leave client build inputs unchanged. Check actual compiler actions as well as hashes before claiming that benefit.

Shared-state clients reason through their API while admitting its allowed interference. Where concurrency semantics is missing, get the narrow temporary guarantee approved and record it explicitly (`references/concurrency.md`, part 3). Finish independent units and conditional clients; report the missing bridge rather than improvising global interleavings or calling the assumption proved.

When an obligation is difficult, distinguish a false claim, a model/translation error, a missing lemma/tool, an unstated condition, and an impractical code boundary. Replay concrete counterexamples through step 7. A refactoring proposal may be useful without a counterexample, but is not a confirmed bug and does not authorize editing the original code.

**Done when**, for each pinned theorem:

- `bash scripts/audit.sh .code-proof/flight <Module> <theorems...>` prints `AUDIT OK`;
- `bash scripts/pin-check.sh .code-proof/flight` passes (`scripts/setup-pin-tools.sh` builds its tools once);
- for a property associated with a historical fix, its back-test fails at the fix's parent; otherwise its owner-approved negative/spec checks pass. Keep candidate counterexamples where present; do not invent a fix variant or silently omit this evidence;
- its witness and its safety companion are proved; until the companion is, the claim stays qualified ("for runs that stay in the modelled subset", and, where the language has undefined behaviour, "without undefined behaviour").

### 7. Findings (STOP)

A counterexample on the translation counts as a *candidate*. Replay it on the real code with a harness, then sort it into one of:

- **real**;
- **semantics or model error**: fix it and log a divergence;
- **tooling**;
- **impossible input**: propose a named, enforced condition.

Undefined behaviour that some reachable input can trigger is a finding even when production never sends that input. Capture a minimal reproduction, impact, and severity, but no fix. A low-impact finding also gets a `TRUST.md` row, "assumption pending the owners' triage", but stays in the report as a finding. Replays run isolated from the network. See `references/findings-and-trust.md`.

Candidates from the scout (below) receive classification here as well, under that same rule.

**Done when** `NOTES.md` holds a replay and a classification for every candidate, with none dropped silently. **STOP** and report, ordered by severity. The human decides what goes to the code's owners.

### 8. Trust base and report

Open the report with `# <project> — flight lane: <outcome>`, choosing the outcome from this table:

| outcome | backed by |
|---|---|
| no bug found in the translation (semantics `<rev>`) | each pinned theorem clears audit and pin-check alongside its safety companion |
| no bug found in the translation, under assumptions | the same, alongside `TRUST.md` rows that restrict inputs |
| bug confirmed | a step 7 candidate from flight's own machinery (a translated model, a theorem attempt, or a step 7 replay within the translated scope) classified real |
| blocked at translation (`N`/`M` functions) | frontend rejected functions needed by the survey and semantics extension is not approved or not possible; gap table in `NOTES.md` |
| inconclusive | anything less |

What testing a draft spec alone observes counts as a lead, never as a flight finding: report it as a lead and hand it to breeze. A run blocked at translation never supports `no bug found`.

Keep `TRUST.md` current (row list: `references/findings-and-trust.md`): each trusted item, where it lives, what a reviewer checks, the evidence besides review, and its status. Mark a dependency model that can later be translated as temporary, with the plan to translate it. The report separates what is proved, and under which assumptions (each enforced or named), from what is not claimed.

**Done when** each row in `TRUST.md` has evidence and a status, and the report lists the pinned statements, the assumptions, and what is out of scope.

## The scout

The scout is a breeze run that accompanies the flight run, hunting early defects and helping with drafts.

- **Start:** Once step 3 (survey) finishes, the orchestrator launches one subagent (through the harness's subagent tool) whose brief specifies the breeze lane (`breeze/BREEZE.md`) and the functions behind each property. That subagent handles one function at a time inside `.code-proof/breeze/<name>/` (its run folder) and must not touch `semantics/` or `.code-proof/flight/`. When no subagent tool exists, the orchestrator instead does the scout work in the same session after step 3, confined to its own run folder, writing only there.
- **Writes only its run folders.** All writes to those flight-lane files (`NOTES.md`, `LOG.md`, `DECISIONS.md`, `.code-proof/flight/`) stay with the orchestrator.
- **Budget:** allow 25 compiles for each function. If a function's callees clearly will not fit, skip it and say why; flight still covers it. The scout ends when the function list finishes or the human gives approval to step 5's statements.
- **Heavy commands** run through `scripts/memguard.sh`, occupying one slot.
- **Exclude entry:** the ignore edit described in BREEZE.md (`.git/info/exclude`, or the Sapling ignore file) falls outside the run folder, so the scout leaves it alone; only the orchestrator adds `.code-proof/breeze/` there.
- **Native-run check:** apply approval plus verified isolation as for replays. Labelling it a comparison does not change what executing the source does. When those prerequisites are missing, note "not run" and move on with independent work.
- **Report:** the brief specifies that the subagent return its report as text; the orchestrator instead writes `REPORT.md` from it in a separate step. In scout mode, leave the `## Fix` section out of the breeze report; the scout never fixes code — step 7 also leaves fixes unrecorded.
- **Replays:** Operate in bug-hunting mode, replaying both the copied sources and the original tree. Execute them inside the flight lane's setup for isolated replays, relying on its standing replay approval, and build each twice: once with the step 2 pin, once with sanitizers. Lacking either approval or isolation, run nothing. Since no isolation backend ships for macOS, scout replays there stay "not replayed" unless the human supplies one.
- **Every `_not_ok` becomes a step 7 candidate,** marked "scout" and carrying every replay result (or "not replayed"); step 7 then classifies it, treating reachable undefined behaviour as a finding.
- **Seeding** (shared with promotion): the spec's `pre`/`post` plus its readings belong in `.code-proof/drafts/` for step 5; the ledger rows for under and divergent belong in the survey. Nothing proved by the scout counts toward flight; `STATUS.md` and `obligations.toml` ignore it.

## The working loop

Each development iteration:

1. Open `NOTES.md`, `LOG.md`, and `DECISIONS.md`; apply rulings from the owner to dependent work.
2. Pick whichever unblocked item is small enough to finish and test.
3. Verify the changed lemmas/modules plus affected dependencies, using lightweight lint and proof hygiene. Rely on incremental build targets; avoid rerunning the entire project gate while editing a single proof. Note the exact targets used and what remains unchecked.
4. Refresh the notes, the log (`scripts/log.sh`), and the dependency graph. Local checkpoints may be provisional, provided they say so explicitly; they never count as accepted proof results.
5. At a coherent milestone and ahead of submitting a change ready for review, run the full `check.sh` against that exact tree. Each publishable/landed commit passes the full required target set plus evidence checks (`references/gate.md`). Evidence that is unchanged and content-keyed may be reused; pending steps, unproved contracts, or failed checks never pass.

The full gate additionally refreshes `STATUS.md`, `STATUS.json`, and `status-history.jsonl`. Away from full probes, the quick status still reflects the **last probe** rather than every local edit; never treat it as fresh certification. At milestones, full-gate probes, and handoffs, the agent also proactively generates and presents updated progress graphics and modular assume/guarantee proof graphs per `references/progress-visuals.md` without waiting to be asked.

Progress is shown by `STATUS.md`: derived from Lean, never hand-edited; in steps 3–4 it tallies surveyed against translated functions. Background work may wake the loop independently. Separately, while any work is running, print a human status line at each fallback-timer wake — step, translated/proved counts, open decisions, next event, what is running and since when (`scripts/status.sh` supplies the numbers). When nothing is running, print no line. Refresh an isolated worktree whose base has gone stale, and explain any change to translation or compiler pin. Subagents, the decision queue, and status updates are covered in `references/working-loop.md`.

**STOP points:**

- statements for the properties;
- a counterexample that is real;
- a wish to change the brief, `Props/`, or a policy;
- an abstraction lacking conservative enforcement, plus an assumption that admits neither translation nor enforcement;
- a concurrency guarantee offered as an assumption at a shared-object or API boundary (no semantics for it yet), plus a refactoring offered because no reasonable contract boundary admits a tractable proof;
- a suspected false positive of the shared-state classifier, a new annotation, or a shared object no proved discipline covers;
- tooling or access that is missing (beyond what an approved trusted-suite proposal names);
- translation rejection (gap table, cost, and the build/breeze/park choice), plus the cost, trusted suite, and reference pin for a lacking or missing language;
- the lane pick (`SKILL.md`'s fork);
- the scope and stop rule of an upstreaming phase (`references/new-language.md`);
- any preflight or pin STOP.

## What the result means

What flight establishes concerns the translation as executed by the semantics at its pinned commit. It leaves open:

- **Liveness:** fairness and global ranking reasoning (expressible in Lean when a property requires it, `references/proofs.md`).
- **A proof that the translation is faithful.** That rests on testing — lockfile, conformance, and end-to-end cases — except, within its stated domain and observables, for units refined to the production artefact under an ISA model (step 4).
- **More than the semantics at its pinned commit.** Conclusions apply to that revision alone and must be checked again once it diverges or changes.
- **The environment being modelled right.** It arrives as named contracts plus reviewed models, some temporary.
- **Concurrent behaviour behind an assumed boundary.** A guarantee taken on trust at a shared object or API (atomicity, sequential consistency, linearisability) for want of semantics covers nothing beyond its statement; it sits in `TRUST.md`, marked temporary, until the semantics arrives and discharges it.
- **Safety** (no stuck state, no undefined behaviour) when no safety companion has been proved.
- **That the property is the right one.** Hence statements stay human-approved and pinned.

## Files

- **`scripts/` (helpers):**
  - `lean_scan.py`: finds forbidden constructs outside comments (used by audit.sh and check.sh);
  - `preflight.sh`: shared and lane-specific checks (`SKILL.md`, Files);
  - `init-project.sh`: creates the `.code-proof/flight/` scaffold;
  - `cdb-oracle-pin.sh`: derives the C and C++ compiler pin from a compilation database, through `oracle_pin.py`;
  - `memguard.sh`: the heavy-command guard;
  - `audit.sh`: checks proof hygiene and axioms;
  - `setup-pin-tools.sh`: builds comparator, lean4export, and landrun once per machine;
  - `pin-check.sh`: the comparator;
  - `commit-check.sh`: exports each commit of a range clean, then builds and gates it;
  - `log.sh`: appends one `LOG.md` line with the clock's time;
  - `status.py`: derives `STATUS.md` from Lean: translated and proved counts, a Mermaid proof graph, open decisions;
  - `status.sh`: the quick status for the human (no Lean): counts, running jobs, `LOG.md` tail.
- **`templates/project/`:** `lakefile.toml`, `check.sh`, `NOTES.md`, `LOG.md`, `TRUST.md`, `DECISIONS.md`, `obligations.toml`, and the challenge stub.
- **`references/` (one file per step, read on demand):**
  - `oracle-pin.md`: how to pin compilers and runtimes;
  - `semantics.md`: how to define and test a semantics;
  - `new-language.md`: how to add a language;
  - `properties-and-pinning.md`: how to draft, approve, and pin properties;
  - `proofs.md` (proof hierarchy, modular contracts, Lean module layout, heavy gates);
  - `hoare-logic.md` (optional: Hoare rules in Lean);
  - `assumptions.md` (trust minimisation, enforcement, flags, server boundaries);
  - `concurrency.md` (the shared-state classifier, disciplines, lock patterns, coroutines, assumed boundaries where no concurrency semantics exists yet);
  - `environment-models.md` (dependencies below the code, temporary models);
  - `assembly-refinement.md` (optional: refinement to an ISA model, bytecode semantics, or interpreter, and `sail-arm` in Lean);
  - `findings-and-trust.md`: how to classify findings and keep the trust base;
  - `working-loop.md`: how the loop, subagents, and status updates work.
