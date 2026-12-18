# The working loop, subagents and the human

## The loop

Look in `flight/FLIGHT.md` for the development cycle and its STOP points. Small proof revisions benefit from narrow checks that run quickly, while milestone, review, and landing gates keep every required target plus its evidence verification. A local checkpoint or an outdated status probe must not be presented as a gate pass.

- Do not modify `check.sh` mid-run.
- Rely on the runner's managed background tasks and their completion events. When work is in progress, a session fallback timer (`15–20 minutes`) can catch notices that were missed, but never poll with sleeps. Preserve terminal results and logs, and keep apart a command that finished from a notification that got lost.
- Only refresh the base inside an isolated worktree, and revalidate any translations and compiler pins that refresh affected. Leave another session's working tree untouched.
- Route heavy commands through `scripts/memguard.sh`. Slots control admission, not containment. `memguard.sh --probe` tests a tiny capped scope. If the probe fails, stop heavy work and use a Linux host with a working systemd user session and delegated cgroup v2 memory controls. Do not run the command without a cap. Give memory and swap limits as whole byte counts or integers with binary `K`/`M`/`G`/`T` suffixes (either case, for example `40G`), without leading zeros; memory must be positive, and `0` disables swap. Both systemd properties receive normalized bytes. The workload starts only if its own cgroup v2 scope limits are no greater than requested. On swapless kernels, an absent `memory.swap.max` is accepted only for a zero swap bound; an existing unreadable or excessive limit is always a STOP. This checks the configured guard profile, not a universal security boundary against arbitrary workloads. Base concurrency on measured headroom instead of CPU count, with one heavy job per agent. Treat a cap kill as a failed result to diagnose, not as a prompt to retry with identical inputs. Terminate solely your own unused build daemons once their work ends.
- **Lint and format before the gate.** Since a long `check.sh` validates exact file contents, run the formatter and linter across every changed file ahead of launching it: a later lint fix, or a commit-time formatter that reflows checked files, alters what got checked and mandates a restart. Put that formatting/linting first within the gate, so a lint failure halts execution before the costly steps.
- **One worktree per task.** Never switch commits, rebase, or build another revision inside a checkout that other sessions share: their files shift beneath them and they use the same build daemon. Begin by creating a linked worktree and then work via absolute paths. Rebase solely your own commits (`git rebase --onto`, `sl rebase -r`, never `sl restack`); never shift a branch owned by the pipeline.
- Record progress with `scripts/log.sh . KIND TEXT`: take the time from the clock, never type it manually. Capture each state transition (claimed, in review, gate started, landed, red with the report's path, blocked on what), mirroring it in the coordinator's log when agents share work, and maintain a handoff file from which a fresh agent can pick up.
- **Background jobs.** Managed task handles beat manual shell detachment. When no runner provides them, use a process group plus a durable log; timeouts and cancellation must terminate the full child tree, not merely `lake`. Stop only processes owned by you. Keep scratch copies (`.mut-*`, exports for `commit-check.sh`) under `/tmp` or within `.gitignore`, and never stage them.
- **Time-box and brief long subagent work** (a refuter, a mutation run): state the expected duration and `--jobs`, so a refuter does not process its mutants serially.

## Caches

The expensive operations are translation, compiler dumps, and whole-program analyses (such as a shared-state classifier); a cold run over a large project consumes hours. Cache those operations so a rebase avoids returning to the slow path:

- **Key by content, never by revision.** Derive each module's key from every input it read: sources and included files, the compiler and flags, the tool's own code, the overlay. A rebase leaving a module's inputs untouched will then reuse its result, and once rebased only modules with changed inputs get rechecked.
- **Store records relative to the tree,** allowing another checkout or worktree holding identical contents to reuse them.
- **Keep volatile external identities out of the key.** Embedding an external service's identity (an instance or session id) into the key makes each change trigger a cold run. Instead record the service's answers keyed by query and content (instance-specific ids stripped), revalidate those answers against the live service, and fail closed with an explicit message once the pinned instance disappears.
- **Compare verdicts, not bytes,** when confirming a faster tool produces identical results: explanation texts may vary between two runs of identical code.
- **Verify a shared frontend change against every project module** prior to committing: an unnoticed frontend fix can break another module's translation.

## Supervising subagents

- An agent whose own background job is still running when its turn ends has not finished. Record which gate or build it awaits, and inspect that job yourself at every heartbeat.
- Agents halt without warning: a stalled stream, a rate limit, an out-of-memory restart. Restart a stalled agent with a message locating where it stopped. Ping any agent sitting idle beyond roughly `30 minutes` while no job runs.
- Terminate orphaned processes (for example a compiler consuming full CPU for days) left behind by finished work, once you have checked whose they are.
- When parallel work lines modify the semantics on separate branches, merge them back onto a single frontend on a regular cadence. Count what one branch lacks (`git cherry`), group it by feature, and identify which groups alter project translations.

## Subagents

- **Delegate:** surveys, statement drafts, feature lists, replays, independent proofs and audits. **Keep for yourself:** decisions, commits and outward communication.

  | Kind | Writes? | Notes |
  |---|---|---|
  | research / survey | no | call graphs, ownership of a piece of state, configs that violate a premise |
  | design | drafts outside the repository | statements and readings, feature lists, a property ladder, destined for owner review |
  | semantics tracks | a worktree of the semantics checkout each | in parallel: semantics, translator, primitives, conformance (`new-language.md`); you merge and commit. Never share one checkout between agents that build: one build overwrites the other's `.lake` |
  | proof | its own module | in parallel, one module each |
  | replay | harness only | reproduce a candidate on the real code before it counts |

- **Self-contained briefs.** Each brief gives:
  - the goal, plus what not to do;
  - the inputs, including their paths;
  - the applicable policies, quoted. Always: trust minimisation (`assumptions.md`); close the gaps you hit, within scope; never touch production, keeping replays isolated (`findings-and-trust.md`); no project names in anything bound for a shared repository;
  - the mechanics: memory guard, lint, never edit `check.sh` while it runs, no commits;
  - the deliverable;
  - the report format: what changed, the evidence, skipped items and why, decisions needed, plus the exact names to continue from.
- **Avoid conflicts.** Notify a running agent whenever another agent's report affects it.
- **Verify before relaying.** Re-run the harness and read the cited lines yourself. An agent's claim about code (a flag gates it, a path is unreachable) stands only once the source confirms it.
- Subagents never commit, merge or contact anyone.

## The human

The human frequently stays away for days. Early question pile-up must be avoided, and work must keep moving while questions are pending.

- **Reserve questions for genuine human matters only:** assumptions that cannot be enforced or translated away, policy, and statements. Closable gaps, self-reviewable work, and interim contracts do not qualify as decisions. Each decision list, deferral TODO, and design-review stop consumes human review time.
- **Pose questions late, anchored in a failed proof.** Give genuine environment entries conservative return/effect/outcome models first; an unchanged-state frame demands evidence, not a default. Pose a question only when a proof needs a stronger unproved guarantee, and quote the goal: "the proof needs `lookup` never to return `[]`; is that true?" is answerable, unlike "how does Registry behave?". Many contracts never trigger a question at all.
- **Handle one decision at a time, conversationally.** For each decision give:
  - a progress indicator (decision 2 of 5);
  - the context needed to answer it without reading the files: what the code does, why it matters, what has been ruled out;
  - the question, in one line;
  - the options, with their consequences;
  - your recommendation first.

  Keep it short; the human requests more detail only when needed. Record each answer as an owner ruling and apply it everywhere it reaches. A standing approval covering a class of change is recorded with its conditions, and still reported each time it is used.
- **While the human is away, `DECISIONS.md` holds these decisions.** Each open decision belongs there as one entry in the template's format, covering the question, the work it blocks, the reason for raising it at this moment (the goal or check and its path), the options, your recommendation first, and the provisional action you take. On the human's return, go through the still-open entries individually using the procedure described above. For every entry, append the date and answer and flag it `[ruled]`, and also log it in `NOTES.md` and in `LOG.md` as `[decision]`.
- **Only dependent work blocks.** Once an entry is written, continue on every obligation it leaves unblocked: other `function = model` proofs, semantics tracks, replays. Where it helps, prove the blocked part under a named hypothesis (`h : entries ≠ []`), then discharge or keep that hypothesis once the ruling arrives. Do not substitute your own answer for something the human owns (properties, `pinned/`, α, policy). The loop ends only when nothing remains unblocked.
- **New questions go out immediately.** Each time an entry is added, send the human (not the code's owners) one short update containing the count and the first line of each new question, via the harness's notification if it has one, otherwise in the reply.
- **One status line on every timer wake.** Whenever the fallback timer wakes the loop while work runs, send the human exactly ONE line (harness notification or reply), never more, covering step and item, what is running and since when, translated and proved counts, open decisions, and next expected event. Source the counts from `scripts/status.sh` (seconds, no Lean), e.g. `[14:20] step 4 semantics: lake build (memguard slot 1) since 13:55; translated 7/12, fn 0/12, pinned 0/2; 1 open decision (D3); next: conformance run when the build ends`. If nothing is running and nothing changed, send no line. With the 15–20 minute timer, the human never waits longer than that without news, and can run `scripts/status.sh` themselves at any time.
- **STOP points:** consult `flight/FLIGHT.md` under "The working loop".
- **Status updates** go out whenever something changed. Each one reports what finished, what failed (including the output), what is running, and what needs the human (the open entries of `DECISIONS.md`). Order findings by severity (`findings-and-trust.md`). Do not overstate: state what a proof covers and under which premise, and correct a wrong claim as soon as you find it. Link to `STATUS.md` rather than restating counts.
- A report from a subagent does not constitute approval from the human.

## Progress is obligations discharged

Track these separately: kernel-checked functions and theorems, internal contracts discharged, and findings replayed. A lane claim also requires its approved or pinned statement, witness, safety companion, and complete evidence gate. An approved temporary premise stays **unproved**; state that claim conditionally. A green theorem node or a workflow percentage does not make an unconditional service certificate.

`scripts/status.py` (run by `check.sh`) derives the first two from Lean: it reads `obligations.toml`, runs `#print axioms` on every listed theorem (printing a heartbeat every minute while the probe runs), and writes `STATUS.md` containing the counts, a Mermaid graph of the call graph (green: proved with Lean's three axioms; amber: a `sorry` somewhere below; red: another axiom; grey: no such theorem yet), and the open decisions. It also writes `STATUS.json` (the same data for tools) and appends one line per probe to `status-history.jsonl`. Commit all three together with the proofs, so the history records the project's progress. Never edit them, and never draw a progress graph by hand: an underived one goes stale or lies.

For each pinned property, progress is the proved share of its transitive closure (`needs`, `uses`, and `calls`), so list every function in `obligations.toml` as soon as the survey finds it rather than waiting until its proof begins. At meaningful milestones, full-gate probes, and handoffs — and whenever requested — proactively read `STATUS.json` and generate or refresh the progress/findings summary graphic and the modular assume/guarantee proof-dependency graph without waiting for the user to ask (`references/progress-visuals.md`).

`status.py` leads with the primary track's completion: the share of its obligations done, each counting once (pinned statements, helper lemmas and functions proved, functions translated, the assumptions under them settled). It then splits the in-scope pinned statements by what they rest on: proved with every assumption in their closure settled, proved but resting on agent-reviewed, unreviewed or unknown assumptions, or not proved. Both figures are honest only if `obligations.toml` lists every obligation and records what each rests on:

- every `[[assumption]]` has a `status`, one of the words in `findings-and-trust.md` (keep TRUST.md's wording in `status_detail`; `reviewed` also needs `reviewed_by`, `reviewed_on`, and `review_evidence`), or a `covered_by` naming the `TRUST: ...` entry whose review covers it; `agent-reviewed` shows progress but does not settle the assumption;
- every statement lists its premises in `assumes`, and work outside the agreed scope says `scope = "out"`.

On a large project, generate `obligations.toml` with a script from a short plan and `TRUST.md`, and have the gate check that it is current, rather than editing a thousand entries by hand. A project that adopts `status.py` late rebuilds its history from the version history with `scripts/backfill-history.py`.

Before any theorem exists (steps 3–4), progress is the survey and the translation: `STATUS.md` and `status.py --no-lean` count the `[[fn]]` entries (the survey) and how many of them a module under `Translated/` defines (`translated/total`), so days of semantics and translator work show as movement rather than `0/N`. A semantics track's own progress (constructs accepted, conformance programs passing) goes in its status line and `LOG.md` `[milestone]`.
