---
name: weekly-review
description: Draft a Korean weekly report ("이번 주 한 일" / "다음 주 할 일") from authored git commits, diffs, and active branches. Use for weekly status updates, retros, or `$weekly-review`.
---

# Weekly review

Produce a concise Korean weekly report grounded in authored git history, diffs, and active work in progress.

## Workflow

1. **Resolve repo and author.** Check whether the current workspace is a git repository; if not, ask the user which repository (or repositories) to review. Read `git config user.email`; if missing, ask the user to set it before proceeding.
2. **Collect authored commits.** Read authored commits on the primary branch (`origin/main` or the repo default branch) for the last 7 to 10 days, excluding merge commits (`--no-merges`). When the user provides a previous report or cutoff date, start from that cutoff so completed items are skipped and ongoing items capture only new progress.
3. **Ground details in diffs.** Inspect commit messages, diff stats, and key diffs for concrete scope, architectural shifts (`A → B`), and verified metrics. Include only numbers and behaviors backed by commit history or diffs.
4. **Derive next week's plan.** Inspect active unmerged branches, uncommitted working-tree changes, and ongoing `(진행중)` items to populate `# 다음 주 할 일`. Attach target dates `(-MM.DD)` only when present in user context or repository milestones.
5. **Format the report.** Group work by project (`## [프로젝트명]`), separating product/architecture/stability work under `### Core` and CI/CD, release, or infrastructure work under `### 운영` (omit `### 운영` if there is no ops work).

## Output format

Match this exact Markdown structure (Korean by default, `*` bullets with 2-space indentation, bold top-level item titles):

```markdown
# 이번 주 한 일

## [<프로젝트명>]

### Core

* **<주요 작업 제목>** *(진행 중이면 `(진행중)` 표기)*
  * <핵심 변경 내용, 구조 변화(`A → B`), 또는 검증된 수치>
    * <필요 시 세부 내역>

### 운영

* **<운영·CI/CD·배포 작업 제목>**
  * <핵심 변경 내용 및 운영 효과>

# 다음 주 할 일

## [<프로젝트명>]

* <진행 중이거나 예정된 작업> (-MM.DD)
```

## Guardrails

- Write for upper-management reporting: translate commits into domain and product terms, omitting internal file paths, symbol names, branch names, and test internals.
- Keep it tight: 3 to 5 `Core` items, 1 to 2 `운영` items, and 1 to 2 single-line sub-bullets per item covering only core outcomes.
- State concrete mechanisms and verified deltas (`A → B`); omit unverified numbers and dates.
