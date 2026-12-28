# Loop Spec Template

Fill every applicable field with concrete values before handing off to a runner (`t3-loops`, `night-factory`, CI, or a shell loop). Omit fields marked for a mode that does not apply; keep both Routine and Continuous fields for `Hybrid`.

```markdown
# Loop Spec: <short name>

## 1. Goal & justification
- **Project / repo**: <project name and repo path>
- **Outcome**: <one concrete, observable outcome>
- **Why a loop (not a script)**: <what judgment the agent adds>

## 2. Mode, entry & idempotency
- **Mode**: <Routine | Continuous (Drain) | Continuous (Converge) | Hybrid (Routine entry + Continuous body)>
- **Trigger** *(Routine / Hybrid)*: <webhook | fixed_time (HH:MM TZ, days) | interval>
- **Filters** *(Routine / Hybrid)*: <exact event/branch/status filters, or "n/a">
- **Work source & selection** *(Continuous / Hybrid)*: <exact queue file, issue query, checklist, or oracle ranking + ordering rule>
- **Dedupe key & state transition**: <dedupe key (e.g., {{body.run_id}}, ticket ID, YYYY-MM-DD) + how finished/parked items are marked so they never re-run>
- **In-flight guard**: <what to check before acting to avoid duplicate PRs/work>
- **Failure advance policy** *(Continuous / Hybrid)*: <skip-and-park | halt-on-failure>

## 3. Autonomy tier & isolation
- **Tier**: <Tier 0 read-only | Tier 1 isolated worktree + draft PR | Tier 2 bounded auto-action>
- **Session boundary**: <Routine: freshSession per trigger | Continuous: thin Foreman + fresh worker session per task/round>
- **Workspace boundary**: <read-only | fresh worktree per item from origin/<branch> | dedicated loop worktree + commit-on-pass / rollback-on-fail>
- **Forbidden actions**: never push to main, never merge PRs, <any domain-specific guard>
- **Untrusted input rule**: <how external payload/issue/log text is fenced, or "n/a">

## 4. Oracle & stop conditions
- **Preflight check** *(Continuous / Hybrid)*: `<exact baseline/env check before item 1, or "n/a">`
- **Verification oracle**: `<exact command or independent checker + non-empty evidence check>`
- **Per-item retry cap**: <default 2> fix attempts per item/run
- **Batch cap** *(Routine only)*: <default 1 PR or max 3 items> per trigger
- **Completion condition** *(Continuous / Hybrid)*: <queue empty | target oracle threshold | diminishing returns rule (e.g., < 10% gain for 2 rounds)>
- **Run budget** *(Continuous / Hybrid)*: max <N> tasks/rounds, max <M> wall minutes (or cutoff HH:MM TZ), concurrency <default 1>
- **Circuit breaker** *(Continuous / Hybrid)*: halt entire run after <default 2> consecutive item failures/blocks
- **Kill switch** *(Continuous / Hybrid)*: <exact external stop check before each item, e.g., STOP file path or thread interrupt>
- **Escalate immediately (`blocked` / `parked`) when**:
  - <e.g., auth/signing/secret failure (0 retries)>
  - <e.g., ambiguous spec or failing existing test contract>

## 5. Outcomes & alert policy
- `ok`: <exact condition, e.g., healthy or 0 eligible items> -> silent / auto-settle
- `changed`: <exact condition, e.g., >= 1 PR/commit landed> -> inbox alert with links and summary
- `blocked`: <exact condition, e.g., blocker or circuit breaker tripped> -> inbox alert with exact decision needed
- `failed`: <exact condition, e.g., retry/budget cap hit with failures or env error> -> inbox alert with failing log excerpt

## 6. Runner handoff & graduation (optional)
- **Target runner**: <t3-loops schedule | t3-loops continuous runner | night-factory | CLI/CI>
- **Current tier**: Tier <0|1>
- **Move up when**: <e.g., 5 consecutive clean runs with accurate root cause and zero false positives>
```
