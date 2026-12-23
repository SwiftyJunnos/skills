---
name: t3-loops
description: Use in T3 Code to create, edit, pause, run, group, or monitor scheduled and webhook agent loops, or to render a live loop status dashboard. Applies only when T3 schedule_task and t3_thread_* tools are available.
---

# T3 Code Loops

Configure and monitor recurring or event-driven agent loops natively inside T3 Code. Keep all runtime state in T3; query `t3_project_list`, `list_scheduled_tasks`, `t3_thread_list`, and `t3_thread_read` live every time. Never store run history, tokens, or duplicate schedule inventories in files.

Resolve `<skill-dir>` from this skill's path in the session catalog.

## Canonical thread group

Place every loop thread and loop digest thread in one shared sidebar group across projects and machines via `t3_thread_group`:

- `id`: `"243524fd-82c1-408b-978d-8eeefda028e8"`
- `name`: `"Loops"`
- `icon`: `{"kind": "lucide", "name": "repeat", "color": "cyan"}`

## 1. Create or update a loop

If the trigger, verification oracle, dedupe rule, or safety caps are not yet decided, run `designing-loops` first to produce an audited Loop Spec. Then read [`references/loop-contract.md`](references/loop-contract.md) before writing the prompt.

1. Confirm the target project with `t3_project_list` and choose `projectId`.
2. Pick the trigger shape (`interval`, `fixed_time`, `once`, or `webhook`) and session mode:
   - Recurring checks: `freshSession: true` so context resets each run. Bind to a dedicated thread (`bindToCurrentThread: true` when launched inside that loop's thread, or a dedicated thread via `t3_thread_launch` grouped into `Loops`).
   - Incident/webhook handlers: `bindToCurrentThread: false` so each event gets an isolated thread, with `dedupe` and `filters` configured.
3. Wrap the task prompt with the Loop Contract from `references/loop-contract.md`: explicit verification command, hard retry cap (default 2), worktree/PR boundary (never push directly to main or merge unasked), `[LOOP_STATUS]` footer, and auto-settle rule (`ok` settles itself; `changed`, `blocked`, or `failed` stays unsettled to alert the user).
4. Call `schedule_task` (or pass `scheduledTaskId` to update).
5. Group the bound thread into `Loops` with `t3_thread_group`.
6. Report the scheduled task ID, target project, schedule cadence or `webhookUrl`, and next run time. Ask whether to run a smoke test now (`run_scheduled_task_now`).

Done when the task is saved in T3, bound threads sit in the `Loops` group, and the user has the exact schedule details.

## 2. Monitor and render dashboard

1. Call `t3_project_list` and collect active (non-archived) projects.
2. Call `list_scheduled_tasks` for each active project in parallel.
3. Call `t3_thread_list(allProjects: true, includeSubagents: false, limit: 50)` and filter threads belonging to the `Loops` group (`group.id == "243524fd-82c1-408b-978d-8eeefda028e8"`).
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

## 3. Control existing loops

- **Pause / resume**: `schedule_task(scheduledTaskId, enabled: false | true)`.
- **Run now**: `run_scheduled_task_now(taskId)` and return the started thread's `link`.
- **Delete**: confirm once with the user, then call `delete_scheduled_task(scheduledTaskId)`.
- **Tidy quiet runs**: settle any `Loops` thread whose latest `[LOOP_STATUS]` is `result=ok` and has no open PRs using `t3_thread_organize(threadId, action: "settle")`.

## 4. Daily digest meta-loop

When the user wants automatic morning or periodic monitoring without manually asking:

1. Create a `fixed_time` schedule (default `09:00`, weekdays `[1,2,3,4,5]` unless the user specifies otherwise) with `freshSession: true`.
2. Its prompt invokes `t3-loops` Monitor (Section 2), then applies the signal-to-noise rule:
   - If zero loops failed, blocked, waited for input, or opened a new PR since the last digest: append `[LOOP_STATUS] result=ok | pr=none | summary=All loops healthy` and call `t3_thread_organize(action: "settle")` so the inbox stays silent.
   - Otherwise: render the dashboard via `html_render` and leave the thread unsettled so it alerts on desktop and mobile.
3. Group the digest thread into `Loops`.
