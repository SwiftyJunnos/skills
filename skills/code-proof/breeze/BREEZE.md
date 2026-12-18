<!-- version: code-proof-breeze@v1 -->

# Breeze lane: examining an encoding you wrote yourself

Consult this file once `SKILL.md` has selected the breeze lane. Breeze hunts for faults in a small set of functions by testing a specification against a hand-built encoding. Its reports carry the tag `breeze lane`. The link between encoding and source rests on argued evidence — it is not itself a Lean theorem.

Paths in this document are relative to this folder (`breeze/`, denoted `$SKILL` from here on). Resolve the installed location, following any symlink. Always work with the shipped `$SKILL/lean` package: the pinned snapshot of the open-source `LHL` (sequential) and `LHLConc` (concurrent) libraries. Do not modify that snapshot. Invoke Lean from inside `$SKILL/lean`, supplying the run file through its absolute path.

A run lives in `.code-proof/breeze/<name>/` at the root of the code checkout. On the first run, add `.code-proof/breeze/` to `.git/info/exclude` (in a Sapling `sl` checkout, which lacks it, to `.gitignore` when `ui.gitignore=True`, or to a gitignore-format file configured via `ui.ignore` (`sl help config.ui`); confirm with `sl debugignore <path>`) — except that scouts leave this to their orchestrator. When there is no VCS checkout, omit `.git/info/exclude` and identify originals by sha256.

Breeze needs only `python3` 3.11 or newer (standard library, no `uv`). Run `$SKILL/bin/breeze_check.py` directly; `breeze-freeze` runs the same checker with `python3`. Launched from the skill folder, the no-lane and `--lane breeze` preflight runs the executable's `--help` before any Lean build begins. When `python3` is missing or older than 3.11, **STOP**: provide the prerequisites explicitly and rerun. Direct Flight and Cert preflights omit only this Breeze launcher probe, never the shared Lean probes.

## Semantics (STOP)

Once breeze is chosen, propose one or more semantics and explain the reasons. **STOP** for the human's choice unless the request already states the semantics. The fallback when the request states no semantics and the human leaves the choice to you is the sequential semantics (`wp`); a missing answer is still a **STOP**, never a silent default.

| Semantics (key) | Use for | Memory model | Default run file / ledger | Statement | Refutation | Proof |
|---|---|---|---|---|---|---|
| sequential (`wp`) | sequential code (`LHL`) | none needed: one thread | `Verify.lean` / `LEDGER.md` | `LHL.Holds spec prog` | run `main` with the reference interpreter and close by `decide`/`rfl` (`LHL.Interp.not_holds_of_runMain*`) | weakest preconditions (WP): `WpD` with the `wp_*` tactics, closed by `LHL.WP.holds_of_specs` |
| concurrent (`sc`) | interleaved threads (`LHLConc`): threads, locks, mutexes, `SeqCst` atomics and ordinary shared variables | sequential consistency (SC) | `Verify_sc.lean` / `LEDGER_sc.md` | `LHL.Conc.CHolds spec prog` | write one interleaving as an explicit `Reach` derivation (`LHL.Conc.not_cholds_of_*`); there is no search | rely-guarantee (`LHLConc.RG`: `Triple`, `Triple.par_bool`, `Triple.cholds`), or an invariant (`CSafe.of_invariant`) |

The keys are historical and are identifiers only: `wp` names the sequential semantics after its proof method (weakest preconditions), `sc` names the concurrent one after its memory model (sequential consistency). A refutation under `wp` involves no WP reasoning, and `sc` is not a proof method. In prose, WP is the method, SC the memory model, and `wp` / `sc` the keys accepted by `--semantics` and used in file names (`Verify_<sem>.lean`, `LEDGER_<sem>.md`, `replay_<sem>.<ext>`).

Selection rule: the sequential semantics (`wp`) for sequential code; the concurrent semantics (`sc`) once threads share state (fork/join, locks, mutexes, `SeqCst` atomics, plain shared variables). Pick both when sequential helpers and their concurrent callers each carry a question, with a separate encoding per semantics. Breeze has no weak-memory semantics. Relaxed or acquire/release atomics (C/C++ `memory_order_relaxed`, `memory_order_acquire`, `memory_order_release`, `memory_order_acq_rel`, Rust `Ordering::{Relaxed,Acquire,Release,AcqRel}`) and non-SC fences can still be encoded under the concurrent semantics, but only their SC executions are kept: mark them `under` in the ledger and say in the report that weak-memory outcomes were not checked.

From the skill's folder (the parent of `$SKILL`), hand the comma-separated selections to preflight:

```bash
bash scripts/preflight.sh --lane breeze --semantics wp,sc
```

Preflight compiles the chosen Lean libraries ahead of the first compile. Any failed prerequisite counts as a STOP (`SKILL.md`).

With several picks, keep one run folder and one `Verify_<sem>.lean` / `LEDGER_<sem>.md` pair per semantics (including `Verify_wp.lean` / `LEDGER_wp.md` when selected). Freeze and check each separately, allowing 25 compiles for each. Produce a single `REPORT.md` with one row for each semantics. In what follows, `Verify.lean` and `LEDGER.md` also denote their suffixed counterparts where relevant.

## Files

- `references/syntax.md`: imports for sequential code, syntax, state, entry states, and running an encoding.
- `references/translation.md`: conditional translation recipes and ledger classes.
- `references/spec-patterns.md`: mapping from spec to source, checks, and freezing.
- `references/proof-recipes.md`: refuting sequential code by running it and proving with `WpD`.
- `references/concurrent.md`: the concurrent semantics' constructs (`LHLConc`), rely-guarantee proofs, explicit `Reach` refutations, and native replay.
- `references/report-template.md`: what evidence a report needs, how to replay, and which outcomes exist.
- `references/Idioms.lean`: vetted recipes for integer division, overflow, and wrapping.
- `examples/`: frozen runs. Read both the closest example and the matching syntax guide before writing Lean. `max3-python` illustrates calls and contracts; `argmax-rust` illustrates loop invariants and array facts; `sum-c` illustrates an out-of-bounds refutation with valgrind replay; `slot-python` illustrates havoc (values taken from the interpreter's oracle list) and searched native replay. The first three include `difftest/` comparisons. Their historical reports and ledgers never replace the current correspondence and isolation checks. `references/archived-examples.md` carries their claim and provenance warnings; frozen records stay as they are, rather than being rewritten to suggest fresh evidence. `counter-c` illustrates a lost update refuted by an explicit 16-step `Reach` derivation, with ThreadSanitizer replay; `counter-mutex-c` proves the mutex form with rely-guarantee (`LHLConc.RG`). `withdraw-c` illustrates a race-free atomicity violation (a check-then-act split across two critical sections, so ThreadSanitizer reports nothing), refuted by an explicit `Reach` derivation and replayed natively by a stress loop with a lock contender; `withdraw-locked-c` proves the one-critical-section fix.
- `bin/breeze-freeze`: hash of the imports, helpers, encoding, and specification.
- `bin/breeze_check.py`: compiler plus module audit in a separate process; first line `PASS` or `FAIL`.
- `bin/breeze_replay.py`: native replay support, including `replay_<sem>.{py,c,rs}`. It provides no network or filesystem isolation. Judge its output against the witness and the harness evidence.

## Execution safety

Respect the all-lanes ground rules prior to any build, comparison, or replay. Secure the required approval for native execution; rely on standing approval only when it covers that harness and those effects. Confirm isolation for networks, files, and credentials for effectful code. A server started in the same process, or a local executable, is not isolated solely by having been started locally. Work with unchanged sources, scratch data, and an approved local execution boundary. When no safe harness exists, keep the candidate and state that the execution check is missing; never run it against a real deployment. Native comparison and replay need equal isolation whenever their effects coincide.

## The run

Copy the source without changes into the run directory, and write its original path plus revision or sha256 into `INPUT.md`. A copy that has been altered is a distinct variant, never evidence about the original. Create the records below in this sequence.

### 1. Read: `INPUT.md`

Note the functions and their callees, reproduce the informal spec exactly, and list tests, input and output types, and the lawful caller domain. Enumerate choices the spec leaves unspecified, such as tie handling, ordering, and error behaviour. When no entry point is given, pick a documented public function and record that pick.

### 2. Encode: `Verify.lean` (or `Verify_<sem>.lean`), section `/-! ## Encoding`

Lean on `translation.md` and, for concurrent code, `concurrent.md`. As encoding proceeds, build the approximation table in `LEDGER.md`: each nontrivial construct, its class (`exact`, `over`, `under`, `divergent`), domain, state and effect frame, and the supporting evidence. Even arithmetic that looks plain demands a row when width, conversion, or overflow is relevant. Havoc of return values needs evidence for the frame; failing that, model the nondeterministic effects or write down the gap. Add the well-formedness check, with `prog : Program` for `wp` and `prog : CProgram` for `sc`:

```lean
example : checkProgram prog = true := by decide   -- sequential (wp): LHL.checkProgram
example : WfCProgram prog := by decide            -- concurrent (sc): decided by LHL.Conc.checkCProgram
```

The audit reduces the same checker (`LHL.checkProgram`, `LHL.Conc.checkCProgram`) on `prog` in the kernel, so an ill-formed program fails the check whatever the file says. Under the sequential semantics, run the encoding over the given tests with the reference interpreter (`LHL.Interp.runMain`, `havoc` values taken from the oracle list `hs`; `syntax.md`). For concurrent cases, check the pertinent executions inside the chosen model, and record limits on scheduling and observation. Chase down disagreements rather than quietly rewriting the encoding or the expected result to force agreement: an encoding/native divergence points to a translation or abstraction fault to investigate, while a source result that contradicts a test points to a source/spec candidate.

### 3. Specify and check: section `/-! ## Specification`

Keep `/-! ## Specification` followed by a third section header, such as `/-! ## Proof`: `breeze_check.py` freezes the file from the top through the line before the next `/-! ## ` header, so without it the proof would fall inside the frozen region. Author `spec` following `spec-patterns.md`. Tie every conjunct to the informal spec, the source contract, or a test-derived interpretation inside the ledger. Write down choices the informal spec leaves open. Prior to freezing, compile checks showing `post` accepts each expected output and rejects a plausible wrong output. When a test disagrees with the informal spec, settle and record that disagreement instead of picking the easier claim.

**Native comparison.** When the source runs safely inside an approved isolated harness, compare it with the encoding after the spec is written and before freezing:

- Exercise boundary values (zero, ±1, type limits, empty and single-element arrays) and random inputs within `pre`, honoring the real caller domain of the source.
- Keep native drivers in `difftest/`, separate from replay sources. `difftest/Run.lean` copies the `prog` and `spec` definitions and may use `#eval`; it is not the checked `Verify.lean`. Compiles of its Lean files count toward the same 25-compile budget for that semantics. See `examples/sum-c/difftest/`.
- Write down the actual build and detectors. The sequential C replay support uses `gcc -g -O0 -ftrapv`, with valgrind when present, not ASan/UBSan. A differential driver may use sanitizers. When it lacks a detector the example requires (for instance ASan for `sum-c`), record the check as not run, never as agreement. For concurrent observations, note the schedule or order, or how it was observed, and whether host plus detectors can display the relevant behaviour.
- For paired comparisons, demand exactly one encoding result and one native result per input (`bin/difftest-compare`). Absent or extra results, startup failures, harness crashes, or missing output count as failed-to-run, not agreement. Report agreed, disagreed, and failed-to-run tallies separately; fix or report failures. Record the Python interpreter and Rust profile/flags too; generic native builds do not show production-build fidelity.
- Investigate each disagreement, including one-sided faults. Source faults that are missing can leave the encoding unsound; extra encoding faults can be spurious. Keep fault evidence and ledger reasons for later refinements. Neither direction alone confirms a defect in the source.

When comparison cannot run, record the reason, including any toolchain, approval, or isolation obstacle.

**Freeze.** Run `$SKILL/bin/breeze-freeze Verify.lean` (with the chosen filename) and append `frozen: <hash>` beneath `## Frozen` in the matching ledger. It covers the file from its imports through the Specification section, including opens, helpers, `prog`, and `spec`. Define `prog` and `spec` once, at the top level of the single namespace. Afterward, change that region only to fix an evidenced error; append the new hash and reason under `## Frozen` and add a note in the report. The checker adopts the last hash. Never weaken the claim to close a proof.

### 4. Settle: the theorem

Adopt the exact statement suited to the file's semantics:

```lean
theorem <f>_ok : LHL.Holds spec prog         -- sequential (wp)   (spec : LHL.Spec, prog : LHL.Program)
theorem <f>_ok : LHL.Conc.CHolds spec prog   -- concurrent (sc)   (spec : LHL.Conc.CSpec, prog : LHL.Conc.CProgram)
```

With `open LHL` (and `open LHL.Conc` under the concurrent semantics) the short forms `Holds spec prog` and `CHolds spec prog` elaborate to the same statement. A refutation is named `<f>_not_ok` and negates the matching statement. Attempt refutation first. Under the sequential semantics, refute by concrete runs of the reference interpreter and prove by WP (`WpD`), both in `proof-recipes.md`. Under the concurrent semantics, write one interleaving as an explicit `Reach` derivation, or prove with rely-guarantee or an invariant (`concurrent.md`). No interleaving search exists: when neither a refutation nor a proof closes within the budget, report **no counterexample found (not a search)**.

The checked file allows no `sorry`, `native_decide`, or new `axiom`. It likewise forbids `#eval`, `#guard_msgs`, `macro`, `macro_rules`, `syntax`, `elab`, `run_cmd`, `initialize`, `unsafe`, `extern`, or any use of `IO`, `System`, or `Lean`. Inside the frozen region, also prohibit `notation`, `set_option`, and attributes. Later in the file, allow only `@[simp]` and `@[irreducible]` (no other attribute, anywhere).

Use only the checker's per-semantics import allowlist: for the sequential semantics (`wp`), the modules of the pinned `LHL` snapshot (listed in `syntax.md`); for the concurrent semantics (`sc`), additionally the modules of the pinned `LHLConc` snapshot (listed in `concurrent.md`). Sharing a prefix grants no permission. Only pinned modules may reach `Lean` through their imports (`LHL.WP.WP` and `LHL.WP.WPHelpers`, for the WP tactics and simp sets). Close the single namespace after the proof. The checker provides no sandbox; the execution harness must supply that boundary.

Iterate with `lake env lean <absolute run path>/Verify.lean` (or `Verify_<sem>.lean`) from `$SKILL/lean`. Halt after 25 Lean compiles for that semantics, counting every `lake env lean` run of `Verify` files and of differential-run files (the same rule as `proof-recipes.md`, Budget), without a verdict; report the applicable unproved outcome from `report-template.md` (**inconclusive**, or under `sc` **no counterexample found (not a search)**). A verdict counts only once `$SKILL/bin/breeze_check.py <absolute path to Verify file>` prints `PASS` first. It compiles and audits the exact statement for the selected semantics, the permitted axioms (`propext`, `Classical.choice`, `Quot.sound`), frozen definitions, and hash. Successful compilation alone never counts as a verdict.

### 5. Replay and explain: `REPORT.md`

Replay each counterexample with a legal input from the source prior to calling it a bug. Under the sequential semantics, use `replay.py`, `replay.c`, or `replay.rs`; under the concurrent semantics, use `replay_sc.{py,c,rs}`. Execute `$SKILL/bin/breeze_replay.py <run folder>` inside the verified execution boundary. The raw replay program reports the claimed behaviour with exit 42 and its absence with 0; a failing Rust test can also reproduce it. The wrapper itself yields the verdict with its own exits: **0 reproduced, 1 not reproduced, 3 not run, 4 error, 2 usage**. Interpret its verdict and detector limits rather than reading a wrapper exit 0 as a failed reproduction. Concurrent C needs `-pthread` and ThreadSanitizer when available. Examine signals, detector output, and failed tests to rule out unrelated harness faults. When the host cannot exhibit the interleaving or cannot observe the race, the outcome stays **bug suspected** unless other valid native evidence confirms it. See `report-template.md` for the complete outcome rules.

Open the report with `# <entry function> — breeze lane: <outcome>`, matching `INPUT.md`. When operating as a subagent (scout mode included), return the report as text; the orchestrator authors `REPORT.md` from it as the orchestrator's own step. With several semantics, provide one row for each and use the strongest outcome the evidence supports in the headline. Include the source-language witness, legality and reproduction evidence, property and domain, exclusions, comparison counts and detector limits, theorem and audit evidence, and the encoding's trust row. Keep optional suggested refactors apart from findings. Never edit the original or draft source fixes unless requested; never contact anyone unless explicitly authorized.

## Automatic bug-hunting mode

An unattended sweep requires reproduction in the original project as well; a Lean refutation alone stays a lead until that succeeds.

- Write `repro_original.sh` in the run directory. Invoke the unchanged source at its original location through its project's build and real entry point, preferably the public API. A test added in a scratch worktree must leave the verified source untouched. Check `git status` or the recorded hash, run inside the approved isolated boundary, and retain `repro_original.log`. Exit 42 when the particular bug appears, 0 otherwise; other exits demand diagnosis.
- Establish that real callers can pass the witness. A dropped type invariant, assertion, or caller check may make it impossible. Say whether reproduction invokes an internal function.
- **Bug confirmed** needs both replay-helper evidence and original-project reproduction. Reproduction only on the copy is **bug suspected**. Original replay that fails, is unavailable, or lacks enough observation also stays suspected, never spurious. Reserve **spurious counterexample** for cases where evidence identifies impossible encoding behaviour or rules out the claimed violation; a single nondeterministic miss never qualifies.
- **Prioritise.** Start with sensitive paths (auth, parsing of untrusted input, memory and resource handling, money, persistence, concurrency) and high-impact invariants. Skip low-value cases: minor overflows on non-sensitive paths, unlikely API nits, and style issues. Report one only if real callers reach it with material impact; otherwise omit it.
- **Time-box.** Give each subagent or target a budget of about 10 minutes (5 for scouts). At the limit, stop and return progress: what was checked, results, and what remains. Never grind on one target; run longer only if the user asks.
- **No unconfirmed lists.** This rule governs the sweep's summary only; an interactive single-function run still reports **bug suspected** as defined above and in `report-template.md`. Before the sweep reports, confirm or refute each suspected bug within budget. Omit any lead you could not resolve; do not add a "Suspected, not confirmed" section. Keep positive coverage ("no bug found in X") so users see what was checked.
- `_ok` follows the outcome table in `report-template.md` (**no bug found in the encoding**, or **...under assumptions** / **inconclusive** with under and divergent entries), with domain limits stated. It does not clear the service or show that the function is correct.

## Claim boundary

`LHL.Holds` shows no fault plus the postcondition for every terminating encoded run of `main` from admitted entry states (`IsEntryState`). `LHL.Conc.CHolds` extends this to every SC interleaving of `main` that ends with all threads finished. Neither establishes termination; a deadlock without a fault does not breach the concurrent postcondition obligation. Interpreter fuel exhaustion never counts alone as a counterexample. SC says nothing about weak-memory behaviour; breeze has no weak-memory semantics. Conclusions about the source remain conditional on ledger correspondence, legal domain, and observation evidence.
