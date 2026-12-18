---
name: code-proof
description: Verify code with Lean 4 and search for counterexamples — use this skill for "is this function right?", "find a bug in this function", bug hunts, properties across many functions, and "prove this C code has no undefined behaviour / meets its spec". Breeze encodes a few functions of any language in a Lean while language, records approximations, and proves or refutes an informal spec with native replay required for counterexamples. Flight mechanically translates code into a shared tested Lean semantics and proves human-approved pinned properties. Cert, when proofcert is installed on Linux x86_64, proves safety and postconditions against CompCert Csem for C code. Every result states lane, domain, assumptions, evidence and limits.
---

# Code Proof

Choose the lane according to the kind of claim to be established, not according to how far a build has progressed. Breeze and Flight primarily uncover faults; for the specified C properties, Cert proves the absence of undefined behaviour and specification violations within `Csem`, provided the approved preconditions and mandatory gates hold. Each report must name its lane and delimit the precise scope of its evidence.

| lane | purpose | what a theorem is about | languages covered | usual scale of effort |
|---|---|---|---|---|
| **breeze** | quickly dig into a handful of functions | an agent-authored encoding plus its approximation ledger | arbitrary | minutes |
| **flight** | check properties spanning functions, shared state, and protocols | a mechanical translation held at a fixed shared-semantics revision | bootstrapped example semantics and frontends only, never complete; extend them for what the code uses | days to weeks |
| **cert** | establish C safety and postconditions, including library contracts | CompCert `Csem` applied to the extracted C file | C on Linux x86_64 where `proofcert/` is present | days to weeks |

- **Breeze:** a kernel-checked theorem speaks for its encoding together with its spec. Ledger entries and comparisons against native execution back that link up but never amount to proof of it.
- **Flight:** a kernel-checked theorem speaks for the translation together with the pinned semantics. Tests against the pinned language implementation back the translation but do not prove it; any drift in either needs the affected evidence checked again.
- **Cert:** when the cert gates are satisfied, safety theorems exclude undefined behaviour in `Csem`; spec theorems deliver the postcondition whenever the preconditions hold (in any-client form, for each accepted library client). Trusted components comprise the Lean port, libc specs, the C front end, the statement approved by a person, and any SafeC edit. Termination, stack limits, concurrency past the presumed boundaries, binary correctness under gcc or clang, and ISO C conduct on which `Csem` differs — notably signed overflow — are outside the claim. Full scope is in `cert/CERT.md`.

A native replay counts as confirmation of a defect only if, on untouched source, with a lawful input, it exhibits the alleged behaviour through a fit observation channel. Missing or unsuccessful proof by itself never confirms a source defect.

Where `proofcert/` is present, it holds the Lean port of the CompCert 3.17 pieces (`Csyntax`, `Csem`, memory model), the C extractor, and the `SafeCompCert` statement vocabulary, weakest-precondition calculus, and provenance checks. Every path below is relative to this skill.

## Start: common preflight, then choose a lane


```bash
bash scripts/preflight.sh
```

When the lane is unspecified, preflight begins by probing the Breeze checker's executable launcher, then elan, lake and lean, toolchain equality, then a build of `breeze/lean` without `memguard.sh`. The lane-free and Breeze paths run the checker's `--help` offline: `python3` 3.11 or newer is mandatory. A launcher that is missing or unworkable triggers an immediate **STOP**, not installation on the fly. Direct Flight and Cert preflights omit that Breeze-only probe but retain the shared Lean and toolchain probes. A `STOP` halts the affected work; reasoning never substitutes for a Lean check. Propose a lane and await the user's selection unless the request already names an installed lane, chooses **both**, or uses `promote <name>`. An unattended sweep must state its lane. A **both** request launches breeze in one subagent immediately and flight in another until its first blocking **STOP**, reporting each lane separately. Requests with no lane still **STOP** for the user's pick, even in autonomous mode: the choice of lane is the one decision made before autonomy begins. Autonomy never bypasses a lane's own STOPs: for example, naming breeze without stating or delegating the semantics still stops for that choice (`breeze/BREEZE.md`).

| lane | when it fits | next file |
|---|---|---|
| **breeze** | a few sequential (`wp`) or concurrent (`sc`, sequentially consistent interleavings) functions with comments, docstrings, or tests; a fast look; a language lacking a working mechanical translation | `breeze/BREEZE.md` |
| **flight** | numerous functions or a call graph; shared state, concurrency, or cross-invocation properties; statements needing human approval and pinning | `flight/FLIGHT.md` |
| **cert** | C safety or spec proof against `Csem`, rather than evidence about a by-agent or tested semantics | `cert/CERT.md` |

Suggest the cheapest installed lane that can support the claim as worded. A request to show C free of undefined behaviour or matching its spec belongs to cert. When its platform, language, or installation probes stop, describe that limit; flight or breeze may be offered only for their narrower claims, never as a swap-in equivalent. Adding support for a missing flight language may take days; breeze can look into an encoding without that addition.

Also ask once, at the start, whether the user wants **interactive** back-and-forth or **autonomous** end-to-end execution. Breeze is mostly autonomous; flight pauses for property approval and semantics-extension decisions; cert pauses for assumptions and proof gaps. Once a lane is selected, in autonomous mode make each decision yourself (except lane-specific STOPs not yet stated or delegated, e.g. Breeze semantics), record it, and list every decision in the final artifact so the user can iterate. Ownership rules still hold: never pin properties or take contact actions on your own.

Record the selection, open the lane file, and work in step with these shared rules. Label reports `breeze lane`, `flight lane`, or `cert lane`.

## Ground rules for all lanes

- **Flight ships examples, not complete semantics.** The semantics and frontends under `semantics/` are bootstrapped examples meant to help you start extending them. Never assume a construct, library or language feature is covered; check, and extend when it is not.
- **Verification does not authorize source fixes or outreach.** Keep the checked code exactly as found unless the user asks for a fix. A report may propose a fix, tried only on a scratch copy, marked as not applied and outside proof coverage; never rewrite the code under check, and leave it out in scout mode. Do not contact owners, add reviewers, open issues or incident reports, or merge without explicit authorization for that act. Keep confirmed findings apart from proposed fixes and proof-driven refactoring ideas.
- **Subagents return reports as text.** Any lane or scout delegation brings back its report as text; the orchestrator then authors `REPORT.md` as the orchestrator's own step, instead of the subagent writing report files.
- **Native execution needs verified isolation.** Differential comparison, witness replay, back-tests, and reproductions against the original project require the same safety when they have the same effects. Work only through approved local harnesses with scratch data and no writes to production or shared state. Even an in-process server may reach real services, so confirm network, filesystem, and credential isolation rather than assuming flags or logs settle it. Keep any harness whose effects or isolation remain unresolved un-run. Production logs and metrics require human approval. Lane-specific replay rules remain in force (`references/findings-and-trust.md`).
- **Builds can execute code.** Lean `#eval`, `run_cmd`, macros, and build scripts can run as the user. Build only authorized code inside the required execution boundary. In-process audits and `#print axioms` spot mistakes; they never sandbox hostile code. Comparator's sandboxed replay and the owner-controlled challenge guard a different boundary and never isolate native harnesses.
- **Do not change the claim to make a proof pass.** Breeze records the agent's reading of the informal spec; flight and cert need human approval and pinning. Log assumptions, domain limits, safety companions, witnesses, and trust-review state.
- **Report scoped evidence.** Module, proof-target, and build percentages never equal service coverage. Say precisely which properties and production bridges passed checks and which remain conditional or open.
- **Resource admission is not a hard cap.** `memguard.sh` shares admission slots and throttles threads. A memory ceiling applies only with a working systemd scope; on macOS or any host lacking it, heavy work also needs a tested process-tree memory watchdog. Long tasks should ride the runner's completion notifications; detached shell jobs and repeated log polling stay unnecessary. A timeout or memory kill marks an unfinished check, not proof evidence.

Each lane contributes its own checks and limits; none alone grants authority to alter sources, contact people, or write to production.

## Promotion

`promote <name>` advances to the next installed lane and reuses specs only as drafts. From breeze to flight, restart at flight step 1, copy the run folder's spec and readings into `.code-proof/drafts/` as flight step 5 directs, and move under and divergent ledger entries into the survey. From flight to cert (C, Linux x86_64, `proofcert/` installed), copy approved flight statements and readings as cert drafts, then follow cert's approval and pinning steps. No theorem moves between lanes.

## Files

- **`semantics/`**: the shared semantics tree, reached through this name.
- **`config.env`**: pins for tools, locations for builds, exclusions for preflight, defaults for resources, and guidance on proxies.
- **`scripts/preflight.sh`**: lane selection with `--lane breeze|flight|cert` or with `CODE_PROOF_LANE` (`ANTONY_LANE` still works); shared checks come first when no lane is chosen, the offline Breeze launcher comes before Lean on the no-lane and Breeze paths while direct Flight and Cert omit only that launcher probe, flight adds semantics and language probes, and cert adds platform, language, and verifier probes.
- **`breeze/`**: the breeze manual, its references, frozen examples and demos, its tooling, and the `lean/` snapshot at its fixed pin.
- **`flight/`**: the flight manual, which in turn points at the shared scripts, templates, and references.
- **`cert/`**: the cert manual together with its claim boundaries.
- **`proofcert/`**: the optional read-only verifier and extractor used for cert work.
- **`scripts/lean-profile.py`, `scripts/backfill-history.py`, and `references/progress-visuals.md`**: profiling and history helpers plus instructions for agent-generated static progress graphics and modular assume/guarantee proof-dependency graphs, with no live web dashboard.
