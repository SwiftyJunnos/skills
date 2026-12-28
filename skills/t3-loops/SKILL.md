---
name: t3-loops
description: Use in T3 Code to create, edit, pause, run, group, or monitor scheduled, webhook, or continuous (completion-driven) agent loops, or to render a live loop status dashboard. Applies only when T3 schedule_task and t3_thread_* tools are available.
---

# T3 Code Loops

Configure, run, and monitor recurring, event-driven, and continuous (completion-driven) agent loops natively inside T3 Code. Keep all runtime state in T3; query `t3_project_list`, `list_scheduled_tasks`, `t3_thread_list`, and `t3_thread_read` live every time. Never store run history, tokens, or duplicate schedule inventories in files.

Resolve `<skill-dir>` from this skill's path in the session catalog.

## Canonical thread group

Place every loop thread (routine, continuous Foreman, and digest) in one shared sidebar group across projects and machines via `t3_thread_group`:

- `id`: `"243524fd-82c1-408b-978d-8eeefda028e8"`
- `name`: `"Loops"`
- `icon`: `{"kind": "lucide", "name": "repeat", "color": "cyan"}`

## 1. Create or update a routine loop

If the trigger, verification oracle, dedupe rule, or safety caps are not yet decided, run `designing-loops` first to produce an audited Loop Spec. Then read [`references/loop-contract.md`](references/loop-contract.md) before writing the prompt.

1. Confirm the target project with `t3_project_list` and choose `projectId`.
2. Pick the trigger shape (`interval`, `fixed_time`, `once`, or `webhook`) and session mode:
   - Recurring checks: `freshSession: true` so context resets each run. Bind to a dedicated thread (`bindToCurrentThread: true` when launched inside that loop's thread, or a dedicated thread via `t3_thread_launch` grouped into `Loops`).
   - Incident/webhook handlers: `bindToCurrentThread: false` so each event gets an isolated thread, with `dedupe` and `filters` configured.
3. Wrap the task prompt with the Loop Contract from `references/loop-contract.md`: explicit verification command, hard retry cap (default 2), worktree/PR boundary (never push directly to main or merge unasked), `[LOOP_STATUS]` footer, and auto-settle rule (`ok` settles itself; `changed`, `blocked`, or `failed` stays unsettled to alert the user).
   - For **Hybrid** loops (scheduled start that continuously drains a queue or converges until done), use the Foreman prompt template from [`references/continuous-runner.md`](references/continuous-runner.md).
4. Call `schedule_task` (or pass `scheduledTaskId` to update).
5. Group the bound thread into `Loops` with `t3_thread_group`.
6. Report the scheduled task ID, target project, schedule cadence or `webhookUrl`, and next run time. Ask whether to run a smoke test now (`run_scheduled_task_now`).

Done when the task is saved in T3, bound threads sit in the `Loops` group, and the user has the exact schedule details.

## 2. Run a continuous (completion-driven) loop

Use this when tasks should advance **immediately upon verified completion** (Drain a queue/backlog or Converge toward an oracle target) without waiting on a schedule timer.

If the Loop Spec is not finalized yet, run `designing-loops` (Continuous mode) first. Then read [`references/continuous-runner.md`](references/continuous-runner.md).

1. Confirm the target project and repo (`t3_project_list`) and choose the workspace pattern from `references/continuous-runner.md`:
   - **Per-task worktree** (independent Drain tasks → 1 Draft PR per item): Foreman runs read-only at project root and delegates each task with `isolation: "worktree"`.
   - **Dedicated loop worktree** (Converge rounds or dependent chain): launch the Foreman in a dedicated worktree thread (`t3_thread_launch` with `workspaceStrategy`) and delegate each round with `isolation: "shared"` and `concurrency: 1` (commit on oracle pass, rollback on fail).
2. Choose launch mode:
   - **Dedicated Foreman thread (default for autonomous runs):** launch a new thread via `t3_thread_launch` with the filled Continuous Foreman prompt from `references/continuous-runner.md`, group it into `Loops` via `t3_thread_group`, and return its verbatim `link`.
   - **Current thread (when the user asks to run inline here):** group this thread into `Loops` and execute the Foreman lifecycle directly using async `delegate_task` wakeups (never poll or sleep).
   - **Scheduled hybrid entry:** register the Foreman prompt through Section 1 (`schedule_task`, `freshSession: true`) so it starts on schedule and drains continuously until completion or cutoff.
3. Enforce every continuous guard from the spec: preflight check, mechanical verification oracle, independent reviewer (when specified), external state transition (`done`/`parked`), per-item retry cap, run budget (`maxTasks`/`maxWallMinutes`), circuit breaker (`maxConsecutiveFailures`), kill switch, and final `[LOOP_STATUS]` footer + auto-settle rule.

Done when the Foreman thread is launched and grouped into `Loops` (returning its verbatim `link`), or an inline continuous run finishes with its summary table and `[LOOP_STATUS]` footer.

## 3. Monitor and render dashboard

1. Call `t3_project_list` and collect active (non-archived) projects.
2. Call `list_scheduled_tasks` for each active project in parallel.
3. Call `t3_thread_list(allProjects: true, includeSubagents: false, limit: 50)` and filter threads belonging to the `Loops` group (`group.id == "243524fd-82c1-408b-978d-8eeefda028e8"`). This automatically includes both scheduled routine threads and continuous Foreman threads.
4. For up to the 10 most recently updated loop threads, call `t3_thread_read(threadId, limit: 3)` to extract the latest `[LOOP_STATUS]` line (`result`, `pr`, `summary`). If a thread has no `[LOOP_STATUS]` line, infer state from its T3 status (`running`, `waiting`, `failed`, `completed`, `waitingForInput`).
5. Assemble a JSON snapshot with these keys:
   - `generatedAt`: timestamp string (e.g. `"2026-12-24 09:00 KST"`)
   - `projectsScanned`: array of project names
   - `schedules`: array of `{id, title, project, triggerType, cadence, enabled, nextRunAt, lastResult, lastSummary, lastRunAt, openPrCount}`
   - `recentRuns`: array of `{title, project, result, status, settled, waitingForInput, openPrCount, prUrl, summary, updatedAt}`
   - `recommendedBlueprints` (optional, mainly when `schedules` is empty): array of `{project, title, trigger, mode, reason}`
6. Render HTML with `<skill-dir>/scripts/render_dashboard.py`:

```sh
python3 "<skill-dir>/scripts/render_dashboard.py" --input "<snapshot.json>" --output "<dashboard.html>"
```

If the shell sandbox blocks reading `<skill-dir>`, read `scripts/render_dashboard.py` with your file tool, write a temporary copy in the workspace or scratch directory, run it there, and remove the temporary copy.

7. Read the generated HTML and pass it as the `html` argument (not `path`, which requires `full-access`) to `html_preview` (desktop width `728`, plus `390` if layout changed), then display it inline with `html_render` using `html` and the returned `contentHeight`.
8. Below the rendered dashboard, list only actionable items (failed, blocked, waiting for input, or open PRs needing review) using each thread's verbatim `link`.

Done when the live dashboard is rendered inline and every actionable thread is listed by its verbatim `link`.

## 4. Control existing loops

- **Pause / resume scheduled loop**: `schedule_task(scheduledTaskId, enabled: false | true)`.
- **Run scheduled loop now**: `run_scheduled_task_now(taskId)` and return the started thread's `link`.
- **Stop a running continuous loop**: create its configured kill-switch file (for a soft stop before the next task) or cancel its active child task / interrupt its Foreman thread when explicitly asked.
- **Delete scheduled loop**: confirm once with the user, then call `delete_scheduled_task(scheduledTaskId)`.
- **Tidy quiet runs**: settle any `Loops` thread whose latest `[LOOP_STATUS]` is `result=ok` and has no open PRs using `t3_thread_organize(threadId, action: "settle")`.

## 5. Daily digest meta-loop

When the user wants automatic morning or periodic monitoring without manually asking:

1. Create a `fixed_time` schedule (default `09:00`, weekdays `[1,2,3,4,5]` unless the user specifies otherwise) with `freshSession: true`.
2. Its prompt invokes `t3-loops` Monitor (Section 3), then applies the signal-to-noise rule:
   - If zero loops failed, blocked, waited for input, or opened a new PR since the last digest: append `[LOOP_STATUS] result=ok | pr=none | summary=All loops healthy` and call `t3_thread_organize(action: "settle")` so the inbox stays silent.
   - Otherwise: render the dashboard via `html_render` and leave the thread unsettled so it alerts on desktop and mobile.
3. Group the digest thread into `Loops`.
