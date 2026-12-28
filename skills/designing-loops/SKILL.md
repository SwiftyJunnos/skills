---
name: designing-loops
description: Design or audit an autonomous AI agent loop—routine (scheduled/webhook) or continuous (completion-driven queue drain or goal-converging rounds)—before wiring runners or scripts. Use when choosing routine vs continuous mode, defining triggers or work sources, verification oracles, stop conditions and circuit breakers, bounding blast radius, or diagnosing a noisy or runaway loop.
---

# Designing loops

Design loops that converge, stay quiet when healthy, and stop cleanly when stuck. This skill is runtime-agnostic: it produces an audited **Loop Spec** that any runner (`t3-loops` in T3 Code, `night-factory`, CI, cron, or a shell loop) can execute.

When auditing an existing broken or noisy loop, skip directly to [Failure modes](references/failure-modes.md) to diagnose the structural fault, then patch the spec.

## 1. Gate: justify the loop and name the oracle

Before designing triggers or queues, verify two prerequisites:

1. **Needs judgment, not a script.** If a deterministic script, lint rule, or CI check can solve the problem without an LLM, recommend that script and stop.
2. **Has a checkable oracle.** Name the mechanical signal that proves the run succeeded without trusting the maker's own judgment (test/build exit code, schema diff, benchmark threshold, or an independent read-only checker).
   - If no mechanical oracle exists, cap the loop at **Tier 0 (read-only digest)** until one is built.

## 2. Choose loop mode, entry, and idempotency

Pick the execution shape that matches the work before writing instructions:

- **Routine (scheduled / event-driven).** Fires on a clock or external event, handles a bounded batch, and exits until the next trigger.
  - Prefer **event/webhook** over tight polling for failures and incidents.
  - Prefer **fixed-time** over interval for daily/weekly audits and digests.
  - Avoid intervals shorter than 15 minutes unless an explicit cost ceiling justifies it.
  - Define a **dedupe key** (e.g., build ID, issue ID, commit SHA) and an **in-flight guard** (e.g., skip or update when an open PR with prefix `auto-fix/` already exists for this failure signature).
- **Continuous (completion-driven).** Advances immediately to the next task or round as soon as the current item passes verification—no timer wait between items. Two shapes:
  - **Drain (queue / backlog).** Pulls the next eligible item from an external source (queue file, issue tracker, checklist) until empty. Specify selection order, claim/done/parked state transitions so finished or parked items never re-enter, and in-flight guard (open PR/branch check).
  - **Converge (goal-seeking rounds).** Measures the oracle, fixes the highest-leverage bottleneck or defect, re-measures, and repeats until the target threshold is met or gains plateau.
  - Specify **failure advance policy**: `skip-and-park` (independent queue items: record blocker and move to the next item) or `halt-on-failure` (dependent chain or converging sequence: stop the run).
- **Hybrid (scheduled entry + continuous body).** Starts on a schedule (e.g., nightly shift) and drains a queue until empty or cutoff. Fill both the entry trigger and the continuous drain rules.

## 3. Autonomy tier and isolation

Place the loop on one explicit tier. Start one tier lower than feels convenient and graduate only after 5+ clean runs:

- **Tier 0 (Read-only digest).** Inspects code/logs/metrics and reports findings. Zero writes.
- **Tier 1 (Isolated proposal).** Edits in an isolated git worktree/branch from the default remote branch and opens a draft PR or issue comment. Human reviews and merges.
- **Tier 2 (Bounded auto-action).** Performs reversible writes behind a passing oracle and pre-flight check. Never pushes directly to main or deploys production without explicit human approval.

Enforce isolation:

- **Fresh context per run or item.** Routine loops start a fresh session per trigger (`freshSession: true`). Continuous loops keep the orchestrator thin (Foreman only) and launch a **fresh worker session per task/round** so prior transcripts never rot context.
- **External state only** (git branches, commits, PRs, issues, queue file, or ledger) to pass state between runs or items.
- **Workspace boundary:**
  - Independent items (Routine write runs or Continuous Drain PRs): **one fresh git worktree per item** branched from the default remote branch.
  - Sequential / cumulative items (Continuous Converge or dependent chain): **one dedicated loop worktree/branch**; commit only when the oracle passes, and roll back uncommitted edits on failure before retrying or stopping.

## 4. Maker/checker and hard stop conditions

Separate doing from judging, and cap every runaway axis:

- **Verification step.** Name the exact command or independent checker run before claiming `changed` or `ok` (or advancing to the next item).
- **No test-gaming.** The loop may fix code or add regression tests, never skip, delete, or loosen existing checks to turn green.
- **Per-item retry cap.** Max fix attempts per item/run (default `2`).
- **Mode-specific bounds:**
  - **Routine:** max items handled per trigger (default `1` for PR-creating loops, `3` for triage or digests).
  - **Continuous:** specify all four guards explicitly:
    1. **Completion condition:** queue empty, target oracle met, or diminishing returns (e.g., `< X%` improvement for 2 consecutive rounds).
    2. **Run budget:** `max_tasks` (or `max_rounds`), `max_wall_minutes` (or cutoff clock), and `concurrency` (default `1`; cap explicitly if > 1).
    3. **Circuit breaker:** halt the entire run after `N` consecutive item failures/blocks (default `2`) to prevent broken-base or outage burn.
    4. **Kill switch:** check an external stop signal (e.g., `STOP` file or thread cancel) before starting each item.
- **Escalate, do not guess.** List concrete blockers that force immediate `blocked` (or `parked` under `skip-and-park`): missing secret or cert, flaky external outage, ambiguous product decision, or a failing test whose expectation conflicts with current code.

## 5. Signal-to-noise and silence rule

Map every run to four outcomes and keep healthy no-op runs invisible:

- `ok`: verified healthy or zero eligible items to process. Stay silent (auto-settle, no ping).
- `changed`: PR(s) opened, commits/fixes landed, or report threshold crossed. Surface to the user with links and a concise summary.
- `blocked`: hit an escalation rule or tripped the circuit breaker. Surface the exact blocker and needed decision.
- `failed`: hit retry/budget cap with failures or environment error. Surface the failing check and log excerpt.

## 6. Adversarial pre-mortem

Read [Failure modes](references/failure-modes.md) and check the draft design against all eleven failure modes (routine + continuous). Patch every gap before finalizing.

## 7. Emit the Loop Spec and hand off

Read [Loop spec template](references/loop-spec-template.md) and produce the complete **Loop Spec**.

- Every field must hold a concrete command, threshold, dedupe key, state transition, or numeric limit. Mark an item open only when a missing user decision materially changes behavior, and ask that concise question directly.
- Hand off the approved spec to the matching runner:
  - **Routine in T3 Code:** `t3-loops` (Section 1: `schedule_task`, `Loops` group, smoke test).
  - **Continuous in T3 Code:** `t3-loops` (Section 2: Continuous runner — Foreman + fresh `delegate_task` loop), or `night-factory` for recurring multi-repo overnight queues.
  - **Hybrid in T3 Code:** `t3-loops` Section 1 schedule wrapping a Section 2 Continuous runner body (or `night-factory`).

Done when the Loop Spec passes all pre-mortem checks with zero vague criteria ("fix issues", "keep going until good") left inside it.
