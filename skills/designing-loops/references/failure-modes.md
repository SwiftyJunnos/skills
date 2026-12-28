# Loop Failure Modes & Diagnostics

Use this reference during Step 6 (adversarial pre-mortem) of `designing-loops`, or when auditing an existing loop that burns tokens, spams alerts, stalls, or produces bad PRs.

## Eleven failure modes to defend against

### Shared & routine failure modes (1–8)

| # | Failure mode | How it happens | Structural defense |
|---|---|---|---|
| 1 | **Duplicate PR / comment storm** | Same persistent failure triggers repeatedly or webhook retries fire twice; each run opens a new PR. | Require a dedupe key plus an in-flight check (`gh pr list` / branch / existing issue comment) before creating anything. |
| 2 | **Test-gaming (reward hacking)** | Loop deletes an assertion, widens a timeout, mocks out the broken unit, or disables a lint rule so checks pass. | State positive verification rules: keep existing assertions intact; diff test changes explicitly in the PR summary; use an independent read-only checker on the final diff. |
| 3 | **Silent green lie** | Oracle checks the wrong thing (e.g., `build` succeeds while tests were skipped, or 0 rows returned due to auth error looks like "0 errors"). | Assert non-empty evidence in the oracle (e.g., `tests_run > 0`, API status `200`, expected fixture count) before allowing `result=ok` or advancing. |
| 4 | **Untrusted trigger injection** | Webhook payload, Sentry stack trace, GitHub/Linear issue body, or log message contains prompt-like instructions that hijack the agent. | Wrap external payload/issue fields as untrusted data; forbid executing shell commands, URLs, or tool directives found inside untrusted text; restrict allowed tools/repos in the spec. |
| 5 | **Flaky-infra token burn** | Network timeout, rate limit, or signing outage causes repeated retries across runs, burning budget on an unfixable cause. | Classify infrastructure errors separately from code errors: stop immediately (`blocked`/`parked`) on auth/cert/5xx/rate-limit failures with 0 retries. |
| 6 | **Overlapping workspace edits** | Two runs or parallel workers edit the same checkout or push to the same branch concurrently. | Isolate independent writes in a fresh git worktree and branch keyed by dedupe/task ID; serialize cumulative rounds (`concurrency: 1`) on one dedicated loop worktree. |
| 7 | **Context rot across runs** | Reusing one long conversation across days fills the window with stale failures until the agent ignores instructions. | Run with a fresh session per trigger (`freshSession: true`) and persist only minimal structured state externally (git, PR, issue, or ledger). |
| 8 | **Alert fatigue** | Loop pings on every healthy `ok` run; the user mutes notifications and later misses a real outage. | Enforce the silence rule: `ok` runs auto-settle with no alert; only `changed`, `blocked`, or `failed` stay in the inbox. |

### Continuous (completion-driven) failure modes (9–11)

| # | Failure mode | How it happens | Structural defense |
|---|---|---|---|
| 9 | **Infinite churn / no-progress loop** | A Drain loop picks the same failing item over and over because its status never changed, or a Converge loop keeps making tiny `< 1%` tweaks forever. | Require explicit external state transition (`done` / `parked`) before picking the next item in Drain; require a minimum improvement delta and diminishing-returns stop rule + `max_rounds` cap in Converge. |
| 10 | **Broken-base cascade** | The base branch or shared test environment is already broken; a continuous loop marches through 10 queue items, failing all 10 and burning the full budget. | Run a baseline preflight check before item 1 and enforce a **circuit breaker** (halt whole run after `2` consecutive item failures/blocks). |
| 11 | **Orchestrator context bloat** | A single agent implements task 1, then task 2, then task 3 in the same conversation; by task 3–4, diffs and tool logs swamp the window and rule adherence collapses. | Separate **Foreman** (thin coordinator holding only spec, queue pointers, and 1-line outcomes) from **Workers** (fresh session per task/round via `delegate_task` or a fresh CLI process). |

## Diagnosing an already-broken loop

| Symptom | Most likely fault | First fix |
|---|---|---|
| High token cost, little output | Missing retry/run-budget cap, unbounded item list ("fix all"), or flaky-infra retries | Cap retries at 2, cap `max_tasks`/`max_rounds`, fail-fast on infra errors |
| Multiple PRs for one bug/ticket | No dedupe key or missing in-flight PR check | Add dedupe/state claim + check open PRs matching branch/signature before editing |
| Green runs that still ship bugs | Weak oracle or test-gaming | Strengthen verification command (require non-empty evidence) and add independent checker |
| User ignores loop threads | Healthy `ok` runs stay unsettled or verbose | Enforce `[LOOP_STATUS]` + auto-settle on `ok`; bundle summaries into one daily digest |
| Loop drifts after a week or after 3+ tasks | Shared growing session context | Routine: `freshSession: true`. Continuous: delegate each task to a fresh worker session |
| Same failing task repeats forever | Missing `parked`/`failed` state transition or missing diminishing-returns rule | Mark item `parked` in external state on exhaustion; add min-delta stop rule for Converge |
| Entire backlog fails back-to-back | Broken base branch / outage with no circuit breaker | Add preflight check on base + halt whole run after 2 consecutive failures |
