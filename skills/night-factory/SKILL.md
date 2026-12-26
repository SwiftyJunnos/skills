---
name: night-factory
description: Set up and operate an overnight autonomous software factory (Night Factory) across any repository or multi-repo workspace. Use when bootstrapping night/ config and T3 overnight schedules, converting memos into night/queue.json tickets, inspecting or editing the queue, toggling the night/STOP kill switch, running a shift, or checking overnight ledger summaries.
---

# Night Factory

Operate a bounded overnight software factory—Foreman orchestration, isolated worktree Workers, deterministic `gate.py` checks, independent diff-only Reviewers, and Draft PR output—across any single-repo or multi-repo project.

Resolve `<skill-dir>` from this skill's path in the session catalog. Authoritative repo boundaries always live in each repository's `night/config.json`; read them directly instead of assuming defaults.

## Resolve target repos and gate CLI

Before running any workflow:

1. **Discover target repos**:
   - Use repositories explicitly named by the user, or inspect the active workspace root (and, in T3 Code, the active project's `trackedFolders` via `t3_project_list`).
   - Follow any `linkedRepos` entries declared inside a discovered `night/config.json`.
   - For operations (Sections 2–5), operate on repos containing `night/config.json`. If none exists, offer Section 1 (Bootstrap).
2. **Resolve `gate.py` per repo**:
   - If `<REPO>/night/gate.py` exists, run `python3 "<REPO>/night/gate.py" --repo "<REPO>" ...` so repo-pinned overrides stay authoritative.
   - Otherwise run `python3 "<skill-dir>/scripts/gate.py" --repo "<REPO>" ...`.
   - If a shell sandbox blocks reading `<skill-dir>`, read `<skill-dir>/scripts/gate.py` with the file tool, run a temporary copy inside the workspace scratch area, and delete the temporary copy afterward.

## 1. Bootstrap Night Factory in a repository

Read [`references/config-schema.md`](references/config-schema.md) first.

1. Inspect each target repo's default branch, git remote, existing build/lint/test commands, sensitive paths (secrets, CI, release scripts, migrations/schema), and optional issue tracker (Linear, GitHub Issues, or local queue only).
2. Create `night/config.json` and `night/queue.example.json` in each repo matching the repo's real commands and forbidden paths. Put any repo-specific unsafe command guards (for example, blocking raw `xcodebuild` when a safe wrapper exists) in `blockedVerifyPatterns`.
3. Append the Night Factory runtime-state block (`night/queue.json`, `night/ledger*.jsonl`, `night/notes/`, `night/archive/`, `night/STOP`, `night/run.log`, `night/__pycache__/`) to `.gitignore`.
4. Add the compact `## Night-shift rules` section from `references/config-schema.md` to the repo's `AGENTS.md` (or `CLAUDE.md` when the repo uses `CLAUDE.md`).
5. Run `preflight` and `validate-queue --queue "<REPO>/night/queue.example.json"` via the resolved `gate.py` to confirm valid config and example ticket.
6. If the user wants recurring overnight execution in T3 Code, read [`references/loop-prompts.md`](references/loop-prompts.md) and hand off schedule creation to `t3-loops` (`Shift`, `Morning Report`, and optional `Weekly Gardening`).

**Done when** every bootstrapped repo passes `preflight` (exit 0) and `validate-queue` on `night/queue.example.json` (exit 0, `rejectedCount: 0`), and any requested T3 schedules are registered in the `Loops` group.

## 2. Convert memos into `night/queue.json` tickets

1. Load `night/config.json` and current `night/queue.json` (treat missing file as `[]`) for each target repo.
2. Route each memo item to its owning repo using `ticketIdPrefix` (default `T`, e.g. `IOS-01`, `BE-01`, `WEB-01`). Split cross-repo work into independent per-repo tickets, or hold the dependent leg as an open question.
3. Inspect real target files and existing repo scripts so `outcome`, `constraints`, and `verify` are concrete and runnable. Keep each ticket within `defaultBudgetMinutes` and `defaultMaxDiffLines`; split oversized items into smaller tickets.
4. Exclude any item that lacks a mechanical verification oracle, needs a product/design decision, or touches `globalForbiddenPaths`. List one concrete clarifying question per excluded item.
5. Merge new tickets into `night/queue.json` without overwriting existing entries or duplicating `id` / `dedupeKey`, then run:
   ```sh
   python3 "<GATE>" --repo "<REPO>" validate-queue
   ```
6. Report added tickets (repo, ID, title, `verify`, budget/diff cap) and every excluded item with its decision question.

**Done when** `validate-queue` exits `0` with `rejectedCount: 0` for every modified repo and every excluded item has a concrete question.

## 3. Inspect, edit, or clear the queue

1. Read `night/queue.json` in every target repo (and query the repo's configured `issueSource`—Linear or GitHub Issues—when the user asks for the complete tonight backlog).
2. Apply requested additions, edits, reordering, or removals and run `validate-queue` on every modified repo.

**Done when** the full queue state is printed cleanly and every modified repo passes `validate-queue` with `rejectedCount: 0`.

## 4. Toggle kill switch or check overnight status

- **Halt overnight runs** (soft stop before next ticket or retry):
  ```sh
  touch "<REPO>/night/STOP"
  ```
- **Resume**:
  ```sh
  rm -f "<REPO>/night/STOP"
  ```
- **Check preflight or ledger summary** (read-only; pass `--archive` only when explicitly requested or inside Morning Report):
  ```sh
  python3 "<GATE>" --repo "<REPO>" preflight
  python3 "<GATE>" --repo "<REPO>" summary
  ```

**Done when** `preflight` (or `summary`) confirms the requested operational state for every target repo with numbers taken verbatim from JSON output.

## 5. Run a manual shift or update T3 schedules

Read [`references/loop-prompts.md`](references/loop-prompts.md) (and `t3-loops` when creating or editing scheduled tasks).

- **Manual smoke shift**: run the Shift (Foreman) workflow from `references/loop-prompts.md`, omitting `--enforce-cutoff` during daytime smoke runs.
- **Create or update schedules**: parameterize the Shift, Morning Report, and optional Weekly Gardening templates with the repo's `night/config.json` values and register them via `t3-loops`.

**Done when** either the smoke shift completes with logged ledger events and `[LOOP_STATUS]`, or every requested T3 schedule is saved and grouped into `Loops`.
