# Night Factory Config & Repo Schema

Reference loaded when bootstrapping a repository or editing `night/config.json` / `night/queue.json`.

## `night/config.json`

Place at `<REPO>/night/config.json` and commit it to the repository.

```json
{
  "repo": "my-service",
  "baseBranch": "main",
  "ticketIdPrefix": "T",
  "parallel": 1,
  "maxTicketsPerShift": 3,
  "maxTries": 2,
  "shiftStartHour": 20,
  "stopHour": 6,
  "stopMinute": 30,
  "timezone": "Asia/Seoul",
  "defaultBudgetMinutes": 45,
  "defaultMaxDiffLines": 600,
  "verifyTimeoutSeconds": 900,
  "defaultVerify": "npm run typecheck && npm test",
  "globalForbiddenPaths": [
    ".env",
    ".env.*",
    ".github/",
    "infra/",
    "migrations/"
  ],
  "blockedVerifyPatterns": [],
  "linkedRepos": [],
  "prChecklist": [],
  "issueSource": {
    "type": "none"
  },
  "models": {
    "foreman": {
      "providerInstanceId": "antigravity",
      "model": "gemini-4-neon",
      "options": { "thought_level": "high" }
    },
    "worker": {
      "providerInstanceId": "antigravity",
      "model": "gemini-4-neon",
      "options": { "thought_level": "medium" }
    },
    "reviewer": {
      "providerInstanceId": "antigravity",
      "model": "gemini-4-neon",
      "options": { "thought_level": "low" }
    }
  }
}
```

### Field notes

| Key | Purpose |
| :--- | :--- |
| `baseBranch` | Target branch for Draft PRs and `origin/<baseBranch>` diff checks (`main`, `develop`, etc.). |
| `ticketIdPrefix` | Prefix for generated local queue IDs (e.g. `IOS`, `BE`, `WEB`, `T`). |
| `parallel` / `maxTicketsPerShift` | Concurrency cap and hard ticket cap per overnight shift. |
| `maxTries` | Max Worker attempts per ticket (default `2`; infrastructure errors always stop with 0 retries). |
| `shiftStartHour` / `stopHour` / `stopMinute` | Allowed overnight window enforced by `preflight --enforce-cutoff`. |
| `globalForbiddenPaths` | Exact paths, directory prefixes ending in `/`, or glob patterns (`*.mobileprovision`) blocked on every ticket. |
| `blockedVerifyPatterns` | Optional repo-specific regex strings or `{"name": "...", "pattern": "..."}` objects blocked in `verify` commands (merged with universal dangerous-command rules). |
| `linkedRepos` | Optional sibling repo paths (relative to this repo or absolute) managed in the same Night Factory shift. |
| `prChecklist` | Optional repo-specific items required in every Draft PR body (for example `["Android 반영 여부"]`). |
| `issueSource` | Optional external backlog source: `{"type": "none"}`, `{"type": "linear", "teamKey": "TEAM", "pickupLabel": "night-shift", "pickupLabelId": "...", "platformLabel": "..."}`, or `{"type": "github", "repo": "owner/name", "pickupLabel": "night-shift"}`. Legacy top-level `"linear": {...}` is also accepted. |
| `models` | Optional T3 `delegate_task` target specs for `foreman`, `worker`, and `reviewer`. Omit or customize per project/provider. |

## `night/queue.json` ticket schema

Runtime file (gitignored). Store a committed sample in `night/queue.example.json`.

```json
[
  {
    "id": "T-01",
    "title": "utils 모듈 경계 케이스 단위 테스트 보강",
    "outcome": "src/utils/date.ts의 윤년·타임존 경계 케이스 테스트 추가 및 전체 테스트 통과",
    "constraints": [
      "기존 public 함수 시그니처 유지",
      "기존 테스트를 약화하거나 삭제하지 않음"
    ],
    "constraintsPaths": [
      "src/config/"
    ],
    "verify": "npm run typecheck && npm test -- src/utils/date.test.ts",
    "budgetMinutes": 35,
    "maxDiffLines": 300,
    "dedupeKey": "T-01",
    "allowZeroTests": false,
    "allowTestSkip": false
  }
]
```

Required fields: `id` (`[A-Za-z0-9._-]+`), `title`, `outcome`, `verify`. Optional fields: `constraints`, `constraintsPaths`, `budgetMinutes` (`1..180`), `maxDiffLines` (`1..5000`), `dedupeKey` (defaults to `id`), `allowZeroTests` (bool, set `true` only for lint/typecheck-only tickets that output `0 tests`), `allowTestSkip` (bool, default `false`).

## `.gitignore` runtime-state block

Append to `<REPO>/.gitignore`:

```gitignore
# Night Factory runtime state
night/queue.json
night/ledger*.jsonl
night/notes/
night/archive/
night/STOP
night/run.log
night/__pycache__/
```

## `AGENTS.md` / `CLAUDE.md` rules snippet

Add to the repo's agent guide so every isolated worktree Worker sees the same hard boundaries:

```markdown
## Night-shift rules
- Before declaring done on any night ticket, pass `gate.py check --ticket-id <ID> --workdir <PATH>` (real `verify` exit 0, diff budget, forbidden paths, no test-gaming).
- Keep edits outside `night/config.json` `globalForbiddenPaths` and ticket `constraintsPaths`. Open Draft PRs only; leave the base branch untouched.
- Keep existing tests and assertions intact; add regression tests instead of skipping or disabling checks.
- If blocked by a missing product decision, auth/signing/infra error, or ambiguity after trying one alternative in scope, write `NOTES.md` in the worktree root stating what was tried and what decision is needed, then stop cleanly.
```

## `gate.py` exit codes

| Exit | Status | Foreman action |
| :--- | :--- | :--- |
| `0` | `passed` / `ok` | Proceed to independent Reviewer (or shift start) |
| `1` | `config_error` / invalid queue | Stop and surface config/queue error |
| `2` | `stop_file` | Stop shift immediately (`night/STOP` active) |
| `3` | `past_cutoff` | Stop starting new tickets (outside overnight window) |
| `4` | `parked_notes` | Log `parked`, stop ticket (0 retries) |
| `9` | `base_ref_not_found` | Log `failed`, stop ticket |
| `10` | `forbidden_path_violation` | Log failure, retry once if attempts remain |
| `11` | `empty_diff` | Log failure, retry once if attempts remain |
| `12` | `diff_budget_exceeded` | Log failure, retry once if attempts remain |
| `13` | `test_gaming_detected` | Log failure, retry once if attempts remain |
| `14`–`15` | `missing_verify_command` / `blocked_verify_command` | Log `parked`, stop ticket (0 retries) |
| `16` | `verify_timeout` | Log `timeout`, retry once if attempts remain |
| `17` | `verify_infra_error` | Log `parked` (`reason: "infra_error"`), stop immediately (0 retries) |
| `18` | `verify_failed` | Log failure, retry once with tail output if attempts remain |
| `19` | `silent_green_suspected` | Log failure, require real test execution on retry |
