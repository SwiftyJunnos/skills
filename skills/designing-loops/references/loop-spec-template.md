# Loop Spec Template

Fill every field with concrete values before handing off to a runner (`t3-loops`, CI, or cron).

```markdown
# Loop Spec: <short name>

## 1. Goal & justification
- **Project / repo**: <project name and repo path>
- **Outcome**: <one concrete, observable outcome>
- **Why a loop (not a script)**: <what judgment the agent adds>

## 2. Trigger & idempotency
- **Trigger**: <webhook | fixed_time (HH:MM TZ, days) | interval>
- **Filters**: <exact event/branch/status filters, or "n/a">
- **Dedupe key**: <e.g., {{body.run_id}} or YYYY-MM-DD>
- **In-flight guard**: <what to check before acting to avoid duplicates>

## 3. Autonomy tier & isolation
- **Tier**: <Tier 0 read-only | Tier 1 worktree + draft PR | Tier 2 bounded auto-action>
- **Isolation**: fresh session per run; <read-only | fresh worktree from origin/<branch>>
- **Forbidden actions**: never push to main, never merge PRs, <any domain-specific guard>
- **Untrusted input rule**: <how external payload/issue/log text is fenced, or "n/a">

## 4. Oracle & stop conditions
- **Verification oracle**: `<exact command or independent checker + non-empty evidence check>`
- **Retry cap**: <default 2> fix attempts per run
- **Batch cap**: <default 1 PR or max 3 items> per run
- **Escalate immediately (`blocked`) when**:
  - <e.g., auth/signing/secret failure>
  - <e.g., ambiguous spec or failing existing test contract>

## 5. Outcomes & alert policy
- `ok`: <exact condition> -> silent / auto-settle
- `changed`: <exact condition> -> inbox alert with PR/report link
- `blocked`: <exact condition> -> inbox alert with exact decision needed
- `failed`: <exact condition> -> inbox alert with failing log excerpt

## 6. Graduation criteria (optional)
- **Current tier**: Tier <0|1>
- **Move up when**: <e.g., 5 consecutive runs with accurate root cause and zero false positives>
```
