# Loop Failure Modes & Diagnostics

Use this reference during Step 6 (adversarial pre-mortem) of `designing-loops`, or when auditing an existing loop that burns tokens, spams alerts, or produces bad PRs.

## Eight failure modes to defend against

| # | Failure mode | How it happens | Structural defense |
|---|---|---|---|
| 1 | **Duplicate PR / comment storm** | Same persistent failure triggers every 30m or webhook retries fire twice; each run opens a new PR. | Require a dedupe key on the trigger plus an in-flight check (`gh pr list` / existing issue comment) before creating anything. |
| 2 | **Test-gaming (reward hacking)** | Loop deletes an assertion, widens a timeout, mocks out the broken unit, or disables a lint rule so checks pass. | State positive verification rules: keep existing assertions intact; diff test changes explicitly in the PR summary; prefer an independent checker on the final diff. |
| 3 | **Silent green lie** | Oracle checks the wrong thing (e.g., `build` succeeds while tests were skipped, or 0 rows returned due to auth error looks like "0 errors"). | Assert non-empty evidence in the oracle (e.g., `tests_run > 0`, API status `200`, expected fixture count) before allowing `result=ok`. |
| 4 | **Untrusted trigger injection** | Webhook payload, Sentry stack trace, GitHub issue body, or log message contains prompt-like instructions that hijack the agent. | Wrap external payload fields as untrusted data; forbid executing shell commands, URLs, or tool directives found inside payload text; restrict allowed tools/repos in the spec. |
| 5 | **Flaky-infra token burn** | Network timeout, rate limit, or Apple signing outage causes repeated retries across runs, burning budget on an unfixable cause. | Classify infrastructure errors separately from code errors: stop immediately (`blocked`) on auth/cert/5xx/rate-limit failures instead of spending retry attempts. |
| 6 | **Overlapping workspace edits** | Two loop runs edit the same checkout or push to the same branch concurrently. | Isolate every write run in a fresh git worktree and branch keyed by dedupe ID; never share a mutable working tree across runs. |
| 7 | **Context rot across runs** | Reusing one long conversation across days fills the window with stale failures until the agent ignores instructions. | Run with a fresh session per trigger (`freshSession: true`) and persist only minimal structured state externally (PR, issue, or ledger). |
| 8 | **Alert fatigue** | Loop pings on every healthy `ok` run; the user mutes notifications and later misses a real outage. | Enforce the silence rule: `ok` runs auto-settle with no alert; only `changed`, `blocked`, or `failed` stay in the inbox. |

## Diagnosing an already-broken loop

| Symptom | Most likely fault | First fix |
|---|---|---|
| High token cost, little output | Missing retry cap, unbounded item list ("fix all"), or flaky-infra retries | Cap items to 1 to 3 per run, cap retries at 2, fail-fast on infra errors |
| Multiple PRs for one bug | No dedupe key or missing in-flight PR check | Add trigger `dedupe` + check open PRs matching branch/signature before editing |
| Green runs that still ship bugs | Weak oracle or test-gaming | Strengthen verification command (require tests > 0) and separate checker |
| User ignores loop threads | Healthy `ok` runs stay unsettled or verbose | Enforce `[LOOP_STATUS]` + auto-settle on `ok`; bundle summaries into one daily digest |
| Loop drifts after a week | Shared growing session context | Switch to `freshSession: true` and move state to git/PR/issues |
