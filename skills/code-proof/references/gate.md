# Gating changes at scale

For a sizable project, keep a queue: each change is rebased to the tip, verified on the exact tree, and integrated only after the required authorization. It only orders the checks; it never authorizes publication or landing.

## Complete milestone and precommit checks

Maintain an explicit inventory of all proof targets in the project, even those far from the current edit. At milestones and before any commit that could be published or landed, run the full gate against that exact tree. Treat local development checkpoints as explicitly provisional; while editing, check only changed modules and their clients at a fine grain (`working-loop.md`). A narrow check never stands in for the full gate. Never drop proofs, and never swap in nightly, deferred, sampled, or opt-out builds to save time. Sharpen dependency boundaries and reuse them soundly.

Build the ordinary targets together in a single invocation. Pinned targets follow a different path: building and checking them belongs solely to `scripts/pin-check.sh`. A build of the default targets never counts as a pin check. Disclose each check that is skipped, pending, or unavailable; nothing of that kind counts as green.

## Granularity and rebuild cutoff

Using the installed toolchain, measure the critical path, fan-out, and real rebuild invalidation. A change to imports does not always rebuild every downstream module: stock Lake 4.35 can cut off incrementally for private edits that preserve exports. Even with an unchanged theorem type, a proof change that alters exported axioms is not export-preserving.


Prove the difference with controlled edits: a private proof change with untouched exports/axioms versus an exposed change. Confirm that a broken private proof still fails even when build outputs are warm. Note the toolchain, configuration, and rebuilt targets; elapsed time never substitutes for that evidence.

- Place new lemmas in leaf modules that fit; clients should import only the declarations they actually use, not broad umbrellas.
- Keep stable interfaces and rule tables apart from implementations and proof libraries that change often. Split slow modules at meaningful contract boundaries, and inspect the resulting invalidation graph.

## Sound cache reuse

Let a step or per-item verdict be reused only when its complete content keys match (`working-loop.md`, "Caches"); the touched-file list of a commit is not enough.

- Include directory membership in the cache key whenever discovery relies on a listing or glob. A rehash that covers only previously opened files overlooks additions and removals. Define the input set explicitly and enforce it (for example, via a fail-closed file-access trace), or rerun the step. Check both addition and removal.
- Cover the toolchain, configuration, and transitive inputs in the key. A miss follows for unreadable or unexpected input, and an uncomputable key means a full run. If inputs shift during a run, store no result.
- Before enabling a cache, validate it against uncached runs on historical trees; keep a cold mode available.

## Failed gates

- Keep good build outputs keyed by their inputs intact through a failure, so reusable work survives. Restore only compatible outputs; cache restoration never substitutes for checks.
- Front-load checks likely to fail late, including affected semantics CI when the pin changes (`semantics.md`, "Contributing back").
- Retry solely infrastructure failures confirmed as transient, under a bounded retry policy. Diagnose a proof failure, timeout, or memory kill and change the workload or budget; an unchanged retry will not help. `memguard.sh` controls admission through its slots; a hard cap requires a working systemd scope, failing that — on hosts without systemd — a tested process-tree watchdog.
- Let the runner manage completion and keep its output. Keep the gate's own tests deterministic.

## Reviews and records

Changes to the trust base (frontend, checkers, overlays, environment models, `TRUST.md`, pipeline) require independent review tied to the reviewed diff hash, plus a delta review for later changes. An agent's approval is not human review: owner-controlled statements, meanings, and assumptions keep their human approval requirements. When statements, readings, and the trust base stay unchanged, proof-only changes need no extra human proof review.

Peak memory, per-step duration, status, and reuse belong in each run's record. Integration records add wait in queue, gate duration, and outcome. Separately, proof counts, module counts, and build counts each require an explicit scope; none amounts to a coverage percentage for a service nor to an unconditional certificate.
