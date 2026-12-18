# Findings and the trust base

## From candidate to finding

Treat a counterexample found against a translation as a candidate rather than proof of a source defect. Replay it via a harness that links the real, unmodified code through the project's own build, ideally touching its public API. Determine which inputs are legal for the witness's caller domain and choose a detector adequate for the asserted fault. Then categorize what the evidence shows as follows:

- **confirmed source finding**: a permitted input triggers the alleged violation;
- **semantics/model error**: the evidence points to a mapping mistake, so correct the verification artifact and record the divergence in `semantics/Languages/<Lang>/DIVERGENCES.md`;
- **tooling failure**: the harness or checker never actually proved the outcome;
- **impossible input / domain gap**: the witness falls outside a source contract or lacks an enforcement check, so cite the supporting evidence and any suggested condition (`assumptions.md`);
- **unresolved candidate**: replay cannot be performed, observation is too weak, or results vary between runs.

Never drop a candidate without a trace. Undefined behavior that could occur beyond the inputs deployed today remains relevant, so document its reachable domain and how exposed it is as distinct entries. An input ruled out by contract does not refute a tighter approved theorem, yet it may expose a missing robustness or enforcement safeguard. Shifting the domain demands approval from a human, and merely proposing an enforcement change does not mean enforcement already exists.

Log every candidate or finding in `NOTES.md`, covering the smallest reproduction, the source revision, evidence for the legal domain, the replay command together with its output, the classification, and the impact. Keep proposed refactoring boundaries apart from defects that have been verified. Leave the original source untouched and do not prepare a source fix unless the user asks for one. Work correcting the verification project itself is a separate undertaking.

Present findings so a human can prioritize them. Do not contact owners, add reviewers, file issues or incident reports, publish fixes, or merge anything without explicit authorization. A finding only blocks work whose correctness hinges on its resolution; unrelated verification work should proceed.

## Native execution: approved, local and isolated

A standing approval for replay covers only the harnesses and side effects it explicitly names. Apply the same constraints to native comparisons, witness replays, back-tests, and reproductions against the original project.

- Never direct a verification request toward production or a live deployment, even indirectly through a subagent. Rely instead on approved local test binaries or in-process servers operating on scratch state.
- An in-process server may still access production libraries, remote services, shared files, or credentials. Neither command-line flags nor silence in the logs proves that isolation holds.
- On Linux, execute effectful harnesses within a network namespace (`unshare -rn ...`) and confirm that every non-loopback connection attempt fails, for instance by running `strace -f -e trace=connect`. Where relevant, also audit other transports plus filesystem and credential side effects. Relying on network isolation alone leaves shared disks and inherited descriptors unguarded. On other platforms, substitute a proven equivalent boundary, and if none exists, flag the check as not run.
- Verify that data paths, test settings, and write destinations are all isolated. Skip any test whose isolation is unproven or which might write to shared state.
- Accessing production logs or metrics needs the human's approval. Spell out these constraints and the exact execution boundary that was verified in the brief for each replay agent.

## Severity and triage

Order confirmed findings by reachable impact together with their triggering conditions. Report uncertainty instead of treating an unverified deployment assumption as live exposure.

| severity | basis |
|---|---|
| **Critical** | remote crash/corruption available to any client under the default configuration |
| **High** | crash/corruption under default flags not controlled by clients, or correctness failure under a non-default configuration |
| **Medium / Low** | latent defect with no established live exposure, including inputs currently refused by the system |

Where reach is comparable, silent wrong results can outweigh a crash; explain the impact. Hardening-only candidates should record the needed premise as an unsettled `TRUST.md` item with its evidence rather than as an approved assumption. Exposure never confers source-fix or outreach authority.

## A bug reported in previously proved code

Reconcile the bug against the exact pinned claim and its trust closure:

- the property excludes the input via a named premise: identify its enforcement and, where possible, retain a kernel-checked counterexample outside that premise;
- the bug lies outside scope: identify the function, property, revision, or domain it escapes;
- it should be covered: investigate statement, translation, semantics, model, pin, and checks until the discrepancy is explained. A passing proof alone cannot resolve it.

Never claim a proof change fixed the source where it only added a premise excluding the bug.

## Back-tests

For a property tied to a historical source fix, translate both the fix's parent and the fixed revision. Verify failure at the parent for the intended reason and success at the fix. Pin both revisions and their translations. Where no fixed revision exists, use the property's approved negative/witness checks or a separately authorized scratch variant; never modify the original or silently redefine the expected failure.

## `TRUST.md`

The kernel checks proof terms, while a human reviews the statements' meaning and what the proof trusts. Keep one row for each relevant item:

- claimed statements and definitions within their meaning closure;
- semantics rules, library models, frontend/parser, and their versions;
- reference implementation pin plus approved trusted suite;
- lock, ownership, coroutine, and dependency models, plus shared-state classifier rules and annotations (`concurrency.md`);
- checkers, environment contracts, named assumptions, and input enforcement;
- name-matched library/purity whitelist entries, pending evidenced checking or translation to replace them.

Mark a dependency model **temporary** where its source can later be translated. Record each item's location, review questions, evidence beyond review, and one explicit status: `unreviewed`, `agent-reviewed`, `reviewed`, `enforced`, `proved` or `unknown`. `reviewed` requires a named human, date, and evidence checked. An independent agent review, coordinator approval, or approved plan is not the human's review. Cite the agent review separately; leave owner review open until given.

Only recognized statuses count, with other text reading as `unknown`. A contract repeated across overlay and ledger is only as settled as its least-settled declaration. `enforced` must name the checked mechanism and the condition/domain it actually enforces; tests or live-data samples alone do not establish universal enforcement. A conditional theorem retains its model/domain limits until its safety companion and relevant production bridges are proved (`proofs.md`).

## Reporting checked claims

After the lane/outcome line, separate pinned statements by their trust closure: proved where all dependencies are `reviewed`, `enforced`, or `proved`; proved with unsettled dependencies; not proved. List statements outside the agreed scope separately. These are statement counts, not service coverage or unconditional certificates. Include:

- **Liveness:** not covered unless separately stated and proved.
- **Safety:** companion proved, or conditional on no UB/stuck state; entry point/domain named.
- **Translation fidelity:** tested evidence and gaps, never labelled proved absent such a proof.
- **Environment:** named contracts, effect frames, models, and their actual review status.
- **Spec adequacy:** human approval/pin status plus definitions determining meaning.
- **Execution evidence:** legal witnesses, approved isolation, detectors, and failed/unrun comparisons.

Component/module/build progress never establishes an end-to-end service claim.
