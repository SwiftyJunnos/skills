---
name: designing-loops
description: Design or audit an autonomous AI agent loop before wiring schedules, webhooks, or scripts. Use when deciding whether a workflow should be a loop, choosing triggers and dedupe rules, defining mechanical verification and stop conditions, bounding cost and blast radius, or diagnosing a noisy or runaway loop.
---

# Designing loops

Design loops that converge, stay quiet when healthy, and stop cleanly when stuck. This skill is runtime-agnostic: it produces an audited **Loop Spec** that any runner (`t3-loops` in T3 Code, CI, cron, or Paperclip) can execute.

When auditing an existing broken or noisy loop, skip directly to [Failure modes](references/failure-modes.md) to diagnose the structural fault, then patch the spec.

## 1. Gate: justify the loop and name the oracle

Before designing triggers, verify two prerequisites:

1. **Needs judgment, not a script.** If a deterministic script, lint rule, or CI check can solve the problem without an LLM, recommend that script and stop.
2. **Has a checkable oracle.** Name the mechanical signal that proves the run succeeded without trusting the maker's own judgment (test/build exit code, schema diff, metric threshold, or an independent read-only checker).
   - If no mechanical oracle exists, cap the loop at **Tier 0 (read-only digest)** until one is built.

## 2. Trigger, idempotency, and deduplication

Pick the narrowest trigger that catches the work:

- Prefer **event/webhook** over tight polling for failures and incidents.
- Prefer **fixed-time** over interval for daily/weekly audits and digests.
- Avoid intervals shorter than 15 minutes unless an explicit cost ceiling justifies it.

Define **idempotency** before writing instructions:

- Specify the **dedupe key** (e.g., build ID, issue ID, commit SHA) so retried webhooks or overlapping schedules never launch parallel runs on the same item.
- Specify the **in-flight guard**: what the loop checks before acting (for example, "if an open PR with prefix `auto-fix/` already exists for this failure signature, update or skip instead of opening a second PR").

## 3. Autonomy tier and isolation

Place the loop on one explicit tier. Start one tier lower than feels convenient and graduate only after 5+ clean runs:

- **Tier 0 (Read-only digest).** Inspects code/logs/metrics and reports findings. Zero writes.
- **Tier 1 (Isolated proposal).** Edits in a fresh git worktree/branch from the default remote branch and opens a draft PR or issue comment. Human reviews and merges.
- **Tier 2 (Bounded auto-action).** Performs reversible writes behind a passing oracle and pre-flight check. Never pushes directly to main or deploys production without explicit human approval.

Enforce isolation:

- **Fresh session per run** so prior transcripts never rot context.
- **External state only** (git branches, PRs, issues, or a repo file) to pass memory between runs.
- **Dedicated worktree** whenever code is modified.

## 4. Maker/checker and hard stop conditions

Separate doing from judging, and cap every runaway axis:

- **Verification step.** Name the exact command or independent checker run before claiming `changed` or `ok`.
- **No test-gaming.** The loop may fix code or add regression tests, never skip, delete, or loosen existing checks to turn green.
- **Hard caps.** Specify exact numbers for:
  - Max fix attempts per run (default `2`).
  - Max items handled per trigger (default `1` for PR-creating loops, `3` for triage or digests; cap every batch explicitly).
- **Escalate, do not guess.** List concrete blockers that force immediate stop (`blocked`): missing secret or cert, flaky external outage, ambiguous product decision, or a failing test whose expectation conflicts with current code.

## 5. Signal-to-noise and silence rule

Map every run to four outcomes and keep healthy runs invisible:

- `ok`: verified healthy or nothing actionable. Stay silent (auto-settle, no ping).
- `changed`: PR opened, fix pushed, or report threshold crossed. Surface to the user with link and 1-line summary.
- `blocked`: hit an escalation rule. Surface the exact blocker and needed decision.
- `failed`: hit retry cap or environment error. Surface the failing check and log excerpt.

## 6. Adversarial pre-mortem

Read [Failure modes](references/failure-modes.md) and check the draft design against all eight failure modes (duplicate storm, test-gaming, silent green lie, untrusted input injection, flaky-infra burn, overlapping writes, context rot, alert fatigue). Patch every gap before finalizing.

## 7. Emit the Loop Spec and hand off

Read [Loop spec template](references/loop-spec-template.md) and produce the complete **Loop Spec**.

- Every field must hold a concrete command, threshold, dedupe key, or limit. Mark an item open only when a missing user decision materially changes the behavior, and ask that concise question directly.
- When deploying in T3 Code, hand the approved spec to `t3-loops` to register `schedule_task`, bind the `Loops` sidebar group, and run a smoke test.

Done when the Loop Spec passes all pre-mortem checks with zero vague criteria ("fix issues", "check if good") left inside it.
