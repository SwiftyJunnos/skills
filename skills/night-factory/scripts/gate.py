#!/usr/bin/env python3
"""Deterministic verification gate and ledger CLI for Night Factory.

Enforces hard guardrails outside the LLM across any repository:
- Kill switch (night/STOP) and shift cutoff window
- Queue ticket schema validation, deduplication, and dangerous-command blocking
  (universal rules + repo-configured blockedVerifyPatterns)
- Non-mutating git diff stats (tracked + untracked, --no-renames), forbidden path
  checks, diff line budget, and multi-language test-gaming detection
- Real `verify` command execution with timeout, infra-error classification,
  and silent-green (0 tests executed) detection
- Append-only JSONL ledger logging and deterministic morning summary
"""

from __future__ import annotations

import argparse
import datetime as dt
import fnmatch
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

try:
    from zoneinfo import ZoneInfo
except ImportError:  # pragma: no cover
    ZoneInfo = None  # type: ignore

TICKET_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$")

DANGEROUS_VERIFY_PATTERNS: List[Tuple[str, re.Pattern[str]]] = [
    ("destructive_rm_root", re.compile(r"\brm\s+-[a-zA-Z]*r[a-zA-Z]*f?\s+/(\s|$)")),
    ("git_push", re.compile(r"\bgit\s+push\b")),
    ("pr_merge", re.compile(r"\b(?:gh|src)\s+pr\s+merge\b")),
    ("sudo", re.compile(r"\bsudo\b")),
    ("convex_deploy", re.compile(r"\bconvex\s+deploy\b")),
    ("terraform_apply", re.compile(r"\bterraform\s+(?:apply|destroy)\b")),
    ("kubectl_mutate", re.compile(r"\bkubectl\s+(?:apply|delete|patch|replace)\b")),
    ("package_publish", re.compile(r"\b(?:npm|pnpm|yarn|bun|cargo|poetry|twine)\s+(?:publish|upload)\b")),
    ("fastlane_release", re.compile(r"\bfastlane\s+(?:release|deploy|beta)\b")),
    ("release_script", re.compile(r"\brelease\.sh\b")),
]

TEST_GAMING_PATTERNS: List[Tuple[str, re.Pattern[str]]] = [
    ("swift_xctskip", re.compile(r"\bXCTSkip\b")),
    ("swift_testing_disabled", re.compile(r"@Test\s*\([^)]*\.disabled\b")),
    ("swift_trait_disabled", re.compile(r"\.disabled\s*\(")),
    ("swiftlint_disable", re.compile(r"swiftlint:disable")),
    ("js_test_skip", re.compile(r"\b(?:it|test|describe)\.skip\s*\(")),
    ("js_xtest_skip", re.compile(r"\b(?:xit|xdescribe|xtest)\s*\(")),
    ("ts_nocheck", re.compile(r"@ts-nocheck\b")),
    ("ts_ignore", re.compile(r"@ts-ignore\b")),
    ("eslint_disable", re.compile(r"eslint-disable")),
    ("py_unittest_skip", re.compile(r"@unittest\.skip(?:If|Unless)?\b")),
    ("py_pytest_skip", re.compile(r"pytest\.mark\.skip(?:if)?\b")),
    ("go_test_skip", re.compile(r"\bt\.Skip(?:f|Now)?\s*\(")),
    ("rust_test_ignore", re.compile(r"#\[\s*ignore\b")),
    ("jvm_test_ignore", re.compile(r"@(?:Ignore|Disabled)\b")),
]

TEST_FILE_RE = re.compile(
    r"(^|/)(tests?|__tests__|.*Tests?)/"
    r"|\.(test|spec)\.[A-Za-z0-9]+$"
    r"|(?:Tests?\.swift|_test\.go|_test\.rs|Test\.(?:kt|java)|(?:^|/)test_[^/]+\.py|_test\.py)$",
    re.IGNORECASE,
)

SILENT_GREEN_PATTERNS: List[re.Pattern[str]] = [
    re.compile(r"Executed\s+0\s+tests\b", re.IGNORECASE),
    re.compile(r"\bRan\s+0\s+tests\b", re.IGNORECASE),
    re.compile(r"(?<![0-9])\b0\s+tests?\s+passed\b", re.IGNORECASE),
    re.compile(r"\bcollected\s+0\s+items\b", re.IGNORECASE),
    re.compile(r"\bno\s+tests\s+ran\b", re.IGNORECASE),
    re.compile(r"\brunning\s+0\s+tests\b", re.IGNORECASE),
    re.compile(r"\[no\s+test\s+files\]", re.IGNORECASE),
    re.compile(r"No\s+test\s+files\s+found", re.IGNORECASE),
    re.compile(r"Test\s+run\s+with\s+0\s+tests", re.IGNORECASE),
]

INFRA_ERROR_PATTERNS: List[re.Pattern[str]] = [
    re.compile(r"Could not resolve host", re.IGNORECASE),
    re.compile(r"429\s+Too\s+Many\s+Requests|rate\s+limit", re.IGNORECASE),
    re.compile(r"502\s+Bad\s+Gateway|503\s+Service\s+Unavailable|504\s+Gateway\s+Timeout", re.IGNORECASE),
    re.compile(r"Code\s+Signing\s+Error|No\s+profiles\s+for", re.IGNORECASE),
    re.compile(r"CoreSimulatorService\s+connection\s+became\s+invalid", re.IGNORECASE),
    re.compile(r"Operation\s+not\s+permitted", re.IGNORECASE),
    re.compile(r"No\s+space\s+left\s+on\s+device", re.IGNORECASE),
    re.compile(r"ETIMEDOUT|ECONNREFUSED|ENOTFOUND", re.IGNORECASE),
]


class GateConfigError(ValueError):
    """Raised when night/config.json is missing or invalid."""


def get_tz(tz_name: str) -> dt.tzinfo:
    if ZoneInfo is not None:
        try:
            return ZoneInfo(tz_name)
        except Exception:
            pass
    return dt.timezone(dt.timedelta(hours=9))


def now_tz(tz_name: str = "Asia/Seoul") -> dt.datetime:
    return dt.datetime.now(get_tz(tz_name))


def load_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def load_config(repo_root: Path) -> Dict[str, Any]:
    cfg_path = repo_root / "night" / "config.json"
    if not cfg_path.exists():
        raise GateConfigError(f"Missing config file: {cfg_path}")
    try:
        cfg = load_json(cfg_path)
    except json.JSONDecodeError as exc:
        raise GateConfigError(f"Invalid JSON in {cfg_path}: {exc}") from exc
    if not isinstance(cfg, dict):
        raise GateConfigError(f"Config must be a JSON object: {cfg_path}")
    return cfg


def compile_blocked_verify_patterns(cfg: Dict[str, Any]) -> List[Tuple[str, re.Pattern[str]]]:
    patterns = list(DANGEROUS_VERIFY_PATTERNS)
    custom = cfg.get("blockedVerifyPatterns", [])
    if custom is None:
        return patterns
    if not isinstance(custom, list):
        raise GateConfigError("'blockedVerifyPatterns' must be an array")
    for idx, entry in enumerate(custom):
        if isinstance(entry, str):
            label = f"config_blocked_{idx}"
            raw_pat = entry
        elif isinstance(entry, dict) and isinstance(entry.get("pattern"), str):
            label = str(entry.get("reason") or entry.get("name") or f"config_blocked_{idx}")
            raw_pat = entry["pattern"]
        else:
            raise GateConfigError(
                f"blockedVerifyPatterns[{idx}] must be a regex string or object with 'pattern'"
            )
        try:
            patterns.append((label, re.compile(raw_pat)))
        except re.error as exc:
            raise GateConfigError(f"Invalid regex in blockedVerifyPatterns[{idx}]: {exc}") from exc
    return patterns


def match_blocked_verify(verify_cmd: str, cfg: Dict[str, Any]) -> Optional[Tuple[str, str]]:
    for label, pat in compile_blocked_verify_patterns(cfg):
        if pat.search(verify_cmd):
            return label, pat.pattern
    return None


def is_past_cutoff(
    now: dt.datetime,
    stop_hour: int,
    stop_minute: int,
    shift_start_hour: int = 20,
) -> bool:
    """Return True if current time is outside the overnight window [shift_start_hour, stop_hour:stop_minute)."""
    cur = now.hour * 60 + now.minute
    start = shift_start_hour * 60
    stop = stop_hour * 60 + stop_minute
    if start > stop:
        # Overnight window crossing midnight, e.g. 20:00 -> 06:30
        return stop <= cur < start
    # Same-day window, e.g. 01:00 -> 06:30
    return not (start <= cur < stop)


def matches_forbidden(rel_path: str, patterns: List[str]) -> Optional[str]:
    norm = rel_path
    while norm.startswith("./"):
        norm = norm[2:]
    norm = norm.lstrip("/")
    base = os.path.basename(norm)
    for pat in patterns:
        if not pat:
            continue
        if pat.endswith("/"):
            if norm.startswith(pat) or f"/{pat}" in f"/{norm}":
                return pat
        elif any(ch in pat for ch in "*?[]"):
            if fnmatch.fnmatch(norm, pat) or ("/" not in pat and fnmatch.fnmatch(base, pat)):
                return pat
        else:
            if norm == pat or ("/" not in pat and base == pat):
                return pat
    return None


def validate_ticket(ticket: Any, cfg: Dict[str, Any]) -> Tuple[Optional[Dict[str, Any]], List[str]]:
    errors: List[str] = []
    if not isinstance(ticket, dict):
        return None, ["ticket must be a JSON object"]

    tid = ticket.get("id")
    if not isinstance(tid, str) or not TICKET_ID_RE.match(tid):
        errors.append("invalid or missing 'id' (expected [A-Za-z0-9._-]+)")

    for field in ("title", "outcome", "verify"):
        val = ticket.get(field)
        if not isinstance(val, str) or not val.strip():
            errors.append(f"missing or empty required field '{field}'")

    verify_cmd = str(ticket.get("verify") or "")
    blocked = match_blocked_verify(verify_cmd, cfg)
    if blocked is not None:
        label, pattern = blocked
        errors.append(f"verify command matches blocked pattern ({label}): {pattern}")

    constraints = ticket.get("constraints", [])
    if not isinstance(constraints, list) or not all(isinstance(c, str) for c in constraints):
        errors.append("'constraints' must be an array of strings")

    cpaths = ticket.get("constraintsPaths", [])
    if not isinstance(cpaths, list) or not all(isinstance(p, str) for p in cpaths):
        errors.append("'constraintsPaths' must be an array of strings")

    budget = ticket.get("budgetMinutes", cfg.get("defaultBudgetMinutes", 45))
    if isinstance(budget, bool) or not isinstance(budget, (int, float)) or budget <= 0 or budget > 180:
        errors.append("'budgetMinutes' must be between 1 and 180")

    max_diff = ticket.get("maxDiffLines", cfg.get("defaultMaxDiffLines", 600))
    if isinstance(max_diff, bool) or not isinstance(max_diff, int) or max_diff <= 0 or max_diff > 5000:
        errors.append("'maxDiffLines' must be an integer between 1 and 5000")

    for bool_field in ("allowTestSkip", "allowZeroTests"):
        if bool_field in ticket and not isinstance(ticket[bool_field], bool):
            errors.append(f"'{bool_field}' must be a boolean")

    if errors:
        return None, errors

    normalized = dict(ticket)
    normalized.setdefault("constraints", [])
    normalized.setdefault("constraintsPaths", [])
    normalized["budgetMinutes"] = int(budget)
    normalized["maxDiffLines"] = int(max_diff)
    normalized.setdefault("dedupeKey", tid)
    return normalized, []


def git_cmd(args: List[str], cwd: Path, check: bool = True) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", *args],
        cwd=str(cwd),
        capture_output=True,
        text=True,
        check=check,
    )


def resolve_base_ref(workdir: Path, cfg: Dict[str, Any], explicit_base: Optional[str]) -> Optional[str]:
    if explicit_base:
        res = git_cmd(["rev-parse", "--verify", "--quiet", f"{explicit_base}^{{commit}}"], workdir, check=False)
        return explicit_base if res.returncode == 0 else None

    base_branch = cfg.get("baseBranch")
    if not isinstance(base_branch, str) or not base_branch.strip():
        return None

    remote_ref = f"origin/{base_branch}"
    if git_cmd(["rev-parse", "--verify", "--quiet", f"{remote_ref}^{{commit}}"], workdir, check=False).returncode == 0:
        return remote_ref

    # Allow local branch fallback only when there is no `origin` remote at all.
    has_origin = git_cmd(["remote", "get-url", "origin"], workdir, check=False).returncode == 0
    if not has_origin:
        if git_cmd(["rev-parse", "--verify", "--quiet", f"{base_branch}^{{commit}}"], workdir, check=False).returncode == 0:
            return base_branch

    return None


def count_file_lines(path: Path) -> int:
    try:
        raw = path.read_bytes()
    except OSError:
        return 0
    if b"\x00" in raw[:8192]:
        return 0
    text = raw.decode("utf-8", errors="replace")
    if not text:
        return 0
    return text.count("\n") + (0 if text.endswith("\n") else 1)


def collect_diff_stats(workdir: Path, base_ref: str) -> Dict[str, Any]:
    numstat = git_cmd(["diff", "--no-renames", "--numstat", base_ref], workdir).stdout
    changed_files: List[str] = []
    total_lines = 0

    for row in numstat.splitlines():
        if not row.strip():
            continue
        parts = row.split("\t", 2)
        if len(parts) < 3:
            continue
        add_s, del_s, file_path = parts[0], parts[1], parts[2]
        changed_files.append(file_path)
        if add_s != "-":
            total_lines += int(add_s)
        if del_s != "-":
            total_lines += int(del_s)

    untracked_out = git_cmd(
        ["ls-files", "--others", "--exclude-standard"], workdir
    ).stdout
    untracked_files = [line.strip() for line in untracked_out.splitlines() if line.strip()]
    for rel in untracked_files:
        if rel not in changed_files:
            changed_files.append(rel)
        total_lines += count_file_lines(workdir / rel)

    return {
        "changedFiles": sorted(set(changed_files)),
        "untrackedFiles": sorted(untracked_files),
        "diffLines": total_lines,
    }


def detect_test_gaming(workdir: Path, base_ref: str, untracked_files: List[str]) -> List[Dict[str, str]]:
    violations: List[Dict[str, str]] = []

    # 1. Check deleted test files
    status_out = git_cmd(["diff", "--no-renames", "--name-status", base_ref], workdir).stdout
    for row in status_out.splitlines():
        parts = row.split("\t", 1)
        if len(parts) >= 2 and parts[0].startswith("D"):
            fpath = parts[1]
            if TEST_FILE_RE.search(fpath):
                violations.append(
                    {"file": fpath, "rule": "deleted_test_file", "sample": f"deleted {fpath}"}
                )

    # 2. Check added lines in tracked diff
    diff_out = git_cmd(["diff", "--no-renames", "-U0", base_ref], workdir).stdout
    current_file = ""
    for line in diff_out.splitlines():
        if line.startswith("+++ b/"):
            current_file = line[6:]
            continue
        if not line.startswith("+") or line.startswith("+++"):
            continue
        added = line[1:]
        for rule_name, pat in TEST_GAMING_PATTERNS:
            if pat.search(added):
                violations.append(
                    {"file": current_file, "rule": rule_name, "sample": added.strip()[:160]}
                )

    # 3. Check untracked files
    for rel in untracked_files:
        p = workdir / rel
        try:
            raw = p.read_bytes()
            if b"\x00" in raw[:8192]:
                continue
            text = raw.decode("utf-8", errors="replace")
        except OSError:
            continue
        for line in text.splitlines():
            for rule_name, pat in TEST_GAMING_PATTERNS:
                if pat.search(line):
                    violations.append(
                        {"file": rel, "rule": rule_name, "sample": line.strip()[:160]}
                    )

    return violations


def cmd_preflight(args: argparse.Namespace) -> int:
    repo_root = Path(args.repo).resolve()
    cfg = load_config(repo_root)
    compile_blocked_verify_patterns(cfg)
    tz_name = cfg.get("timezone", "Asia/Seoul")
    now = now_tz(tz_name)

    stop_file = repo_root / "night" / "STOP"
    if stop_file.exists():
        print(json.dumps({"ok": False, "reason": "stop_file", "path": str(stop_file)}, ensure_ascii=False))
        return 2

    if args.enforce_cutoff:
        if is_past_cutoff(
            now,
            int(cfg.get("stopHour", 6)),
            int(cfg.get("stopMinute", 30)),
            int(cfg.get("shiftStartHour", 20)),
        ):
            print(
                json.dumps(
                    {
                        "ok": False,
                        "reason": "past_cutoff",
                        "now": now.isoformat(),
                        "stopHour": cfg.get("stopHour", 6),
                        "stopMinute": cfg.get("stopMinute", 30),
                    },
                    ensure_ascii=False,
                )
            )
            return 3

    queue_path = Path(args.queue) if args.queue else (repo_root / "night" / "queue.json")
    queue_count = 0
    if queue_path.exists():
        raw_q = load_json(queue_path)
        if not isinstance(raw_q, list):
            print(json.dumps({"ok": False, "reason": "invalid_queue_format"}, ensure_ascii=False))
            return 1
        queue_count = len(raw_q)

    print(
        json.dumps(
            {
                "ok": True,
                "repo": cfg.get("repo", repo_root.name),
                "baseBranch": cfg.get("baseBranch"),
                "parallel": cfg.get("parallel", 1),
                "maxTicketsPerShift": cfg.get("maxTicketsPerShift", 3),
                "maxTries": cfg.get("maxTries", 2),
                "queueCount": queue_count,
                "now": now.isoformat(),
            },
            ensure_ascii=False,
        )
    )
    return 0


def cmd_validate_queue(args: argparse.Namespace) -> int:
    repo_root = Path(args.repo).resolve()
    cfg = load_config(repo_root)
    queue_path = Path(args.queue) if args.queue else (repo_root / "night" / "queue.json")

    if not queue_path.exists():
        print(
            json.dumps(
                {"ok": True, "validCount": 0, "rejectedCount": 0, "valid": [], "rejected": [], "note": "queue.json not found"},
                ensure_ascii=False,
            )
        )
        return 0

    raw = load_json(queue_path)
    if not isinstance(raw, list):
        print(json.dumps({"ok": False, "error": "queue.json must be a JSON array"}, ensure_ascii=False))
        return 1

    valid: List[Dict[str, Any]] = []
    rejected: List[Dict[str, Any]] = []
    seen_ids: set[str] = set()
    seen_dedupe: set[str] = set()

    for idx, item in enumerate(raw):
        norm, errs = validate_ticket(item, cfg)
        if errs or norm is None:
            rejected.append({"index": idx, "id": item.get("id") if isinstance(item, dict) else None, "errors": errs})
            continue
        tid = norm["id"]
        dkey = norm["dedupeKey"]
        if tid in seen_ids or dkey in seen_dedupe:
            rejected.append({"index": idx, "id": tid, "errors": [f"duplicate id or dedupeKey ({dkey})"]})
            continue
        seen_ids.add(tid)
        seen_dedupe.add(dkey)
        valid.append(norm)

    result = {
        "ok": len(rejected) == 0,
        "validCount": len(valid),
        "rejectedCount": len(rejected),
        "valid": valid,
        "rejected": rejected,
    }
    print(json.dumps(result, ensure_ascii=False, indent=2))
    return 0 if result["ok"] else 1


def find_ticket(repo_root: Path, ticket_id: str, queue_arg: Optional[str]) -> Optional[Dict[str, Any]]:
    queue_path = Path(queue_arg) if queue_arg else (repo_root / "night" / "queue.json")
    if not queue_path.exists():
        return None
    raw = load_json(queue_path)
    if not isinstance(raw, list):
        return None
    for item in raw:
        if isinstance(item, dict) and item.get("id") == ticket_id:
            return item
    return None


def cmd_check(args: argparse.Namespace) -> int:
    repo_root = Path(args.repo).resolve()
    workdir = Path(args.workdir).resolve()
    cfg = load_config(repo_root)
    ticket = find_ticket(repo_root, args.ticket_id, args.queue) or {}

    base_ref = resolve_base_ref(workdir, cfg, args.base)
    if base_ref is None:
        requested = args.base or f"origin/{cfg.get('baseBranch', '<unset>')}"
        print(
            json.dumps(
                {
                    "ok": False,
                    "status": "base_ref_not_found",
                    "ticketId": args.ticket_id,
                    "requestedBase": requested,
                },
                ensure_ascii=False,
                indent=2,
            )
        )
        return 9

    verify_cmd = args.verify or ticket.get("verify") or cfg.get("defaultVerify", "")
    max_diff = args.max_diff if args.max_diff is not None else int(
        ticket.get("maxDiffLines", cfg.get("defaultMaxDiffLines", 600))
    )
    timeout_sec = args.timeout if args.timeout is not None else int(cfg.get("verifyTimeoutSeconds", 900))
    allow_test_skip = bool(args.allow_test_skip or ticket.get("allowTestSkip", False))
    allow_zero_tests = bool(args.allow_zero_tests or ticket.get("allowZeroTests", False))

    forbidden: List[str] = list(cfg.get("globalForbiddenPaths", []))
    forbidden.extend(ticket.get("constraintsPaths", []))
    if args.forbidden:
        forbidden.extend([p.strip() for p in args.forbidden.split(",") if p.strip()])

    # Gate 0: Voluntary park via NOTES.md
    notes_src = workdir / "NOTES.md"
    if notes_src.exists():
        notes_dir = repo_root / "night" / "notes"
        notes_dir.mkdir(parents=True, exist_ok=True)
        notes_dst = notes_dir / f"{args.ticket_id}.md"
        shutil.copyfile(notes_src, notes_dst)
        print(
            json.dumps(
                {
                    "ok": False,
                    "status": "parked_notes",
                    "ticketId": args.ticket_id,
                    "notesPath": str(notes_dst),
                },
                ensure_ascii=False,
                indent=2,
            )
        )
        return 4

    # Gate 1: Diff stats, forbidden paths, diff budget, test-gaming
    diff = collect_diff_stats(workdir, base_ref)
    violated_paths = []
    for fpath in diff["changedFiles"]:
        matched = matches_forbidden(fpath, forbidden)
        if matched is not None:
            violated_paths.append({"file": fpath, "rule": matched})

    if violated_paths:
        print(
            json.dumps(
                {
                    "ok": False,
                    "status": "forbidden_path_violation",
                    "ticketId": args.ticket_id,
                    "violatedPaths": violated_paths,
                    "diffLines": diff["diffLines"],
                },
                ensure_ascii=False,
                indent=2,
            )
        )
        return 10

    if diff["diffLines"] == 0:
        print(
            json.dumps(
                {
                    "ok": False,
                    "status": "empty_diff",
                    "ticketId": args.ticket_id,
                    "diffLines": 0,
                },
                ensure_ascii=False,
                indent=2,
            )
        )
        return 11

    if diff["diffLines"] > max_diff:
        print(
            json.dumps(
                {
                    "ok": False,
                    "status": "diff_budget_exceeded",
                    "ticketId": args.ticket_id,
                    "diffLines": diff["diffLines"],
                    "maxDiffLines": max_diff,
                    "changedFiles": diff["changedFiles"],
                },
                ensure_ascii=False,
                indent=2,
            )
        )
        return 12

    if not allow_test_skip:
        gaming = detect_test_gaming(workdir, base_ref, diff["untrackedFiles"])
        if gaming:
            print(
                json.dumps(
                    {
                        "ok": False,
                        "status": "test_gaming_detected",
                        "ticketId": args.ticket_id,
                        "violations": gaming[:10],
                        "diffLines": diff["diffLines"],
                    },
                    ensure_ascii=False,
                    indent=2,
                )
            )
            return 13

    # Gate 2: Real verify command execution
    if not verify_cmd.strip():
        print(
            json.dumps(
                {"ok": False, "status": "missing_verify_command", "ticketId": args.ticket_id},
                ensure_ascii=False,
                indent=2,
            )
        )
        return 14

    blocked = match_blocked_verify(verify_cmd, cfg)
    if blocked is not None:
        label, pattern = blocked
        print(
            json.dumps(
                {
                    "ok": False,
                    "status": "blocked_verify_command",
                    "ticketId": args.ticket_id,
                    "rule": label,
                    "pattern": pattern,
                },
                ensure_ascii=False,
                indent=2,
            )
        )
        return 15

    started = dt.datetime.now(dt.timezone.utc)
    try:
        proc = subprocess.run(
            ["/bin/sh", "-c", verify_cmd],
            cwd=str(workdir),
            capture_output=True,
            text=True,
            timeout=timeout_sec,
        )
    except subprocess.TimeoutExpired as exc:
        elapsed = (dt.datetime.now(dt.timezone.utc) - started).total_seconds()
        out = ((exc.stdout or "") + "\n" + (exc.stderr or ""))[-2500:]
        print(
            json.dumps(
                {
                    "ok": False,
                    "status": "verify_timeout",
                    "ticketId": args.ticket_id,
                    "timeoutSeconds": timeout_sec,
                    "elapsedSeconds": round(elapsed, 2),
                    "tail": out,
                },
                ensure_ascii=False,
                indent=2,
            )
        )
        return 16

    elapsed = (dt.datetime.now(dt.timezone.utc) - started).total_seconds()
    combined = (proc.stdout or "") + ("\n" + proc.stderr if proc.stderr else "")
    tail = combined[-2500:]

    if proc.returncode != 0:
        infra_matches = [p.pattern for p in INFRA_ERROR_PATTERNS if p.search(combined)]
        print(
            json.dumps(
                {
                    "ok": False,
                    "status": "verify_infra_error" if infra_matches else "verify_failed",
                    "infraError": bool(infra_matches),
                    "infraPatterns": infra_matches,
                    "ticketId": args.ticket_id,
                    "exitCode": proc.returncode,
                    "elapsedSeconds": round(elapsed, 2),
                    "diffLines": diff["diffLines"],
                    "tail": tail,
                },
                ensure_ascii=False,
                indent=2,
            )
        )
        return 17 if infra_matches else 18

    if not allow_zero_tests:
        silent_matches = [p.pattern for p in SILENT_GREEN_PATTERNS if p.search(combined)]
        if silent_matches:
            print(
                json.dumps(
                    {
                        "ok": False,
                        "status": "silent_green_suspected",
                        "ticketId": args.ticket_id,
                        "patterns": silent_matches,
                        "elapsedSeconds": round(elapsed, 2),
                        "tail": tail,
                    },
                    ensure_ascii=False,
                    indent=2,
                )
            )
            return 19

    print(
        json.dumps(
            {
                "ok": True,
                "status": "passed",
                "ticketId": args.ticket_id,
                "baseRef": base_ref,
                "verify": verify_cmd,
                "elapsedSeconds": round(elapsed, 2),
                "diffLines": diff["diffLines"],
                "maxDiffLines": max_diff,
                "changedFiles": diff["changedFiles"],
            },
            ensure_ascii=False,
            indent=2,
        )
    )
    return 0


def cmd_log(args: argparse.Namespace) -> int:
    repo_root = Path(args.repo).resolve()
    cfg = load_config(repo_root)
    ledger_path = repo_root / "night" / "ledger.jsonl"
    ledger_path.parent.mkdir(parents=True, exist_ok=True)

    entry: Dict[str, Any] = {
        "t": now_tz(cfg.get("timezone", "Asia/Seoul")).isoformat(),
        "repo": cfg.get("repo", repo_root.name),
        "event": args.event,
    }
    if args.ticket:
        entry["ticket"] = args.ticket
    if args.data:
        extra = json.loads(args.data)
        if not isinstance(extra, dict):
            raise ValueError("--data must decode to a JSON object")
        entry.update(extra)

    with ledger_path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(entry, ensure_ascii=False) + "\n")

    print(json.dumps(entry, ensure_ascii=False))
    return 0


def cmd_summary(args: argparse.Namespace) -> int:
    repo_root = Path(args.repo).resolve()
    cfg = load_config(repo_root)
    ledger_path = repo_root / "night" / "ledger.jsonl"
    notes_dir = repo_root / "night" / "notes"

    entries: List[Dict[str, Any]] = []
    if ledger_path.exists():
        for line in ledger_path.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line:
                continue
            try:
                entries.append(json.loads(line))
            except json.JSONDecodeError:
                entries.append({"event": "malformed_line", "raw": line[:200]})

    notes: Dict[str, str] = {}
    if notes_dir.exists():
        for p in sorted(notes_dir.glob("*.md")):
            notes[p.stem] = p.read_text(encoding="utf-8").strip()[:1500]

    prs: List[Dict[str, Any]] = []
    parked: List[Dict[str, Any]] = []
    failed: List[Dict[str, Any]] = []
    counts: Dict[str, int] = {}

    for e in entries:
        ev = str(e.get("event", "unknown"))
        counts[ev] = counts.get(ev, 0) + 1
        if ev == "pr":
            prs.append(
                {
                    "ticket": e.get("ticket"),
                    "title": e.get("title"),
                    "url": e.get("url"),
                    "diffLines": int(e.get("diffLines") or e.get("lines") or 0),
                }
            )
        elif ev == "parked":
            tid = e.get("ticket")
            parked.append(
                {
                    "ticket": tid,
                    "reason": e.get("reason"),
                    "note": notes.get(str(tid), ""),
                }
            )
        elif ev in ("failed", "timeout", "rejected"):
            failed.append(
                {
                    "ticket": e.get("ticket"),
                    "event": ev,
                    "reason": e.get("reason"),
                }
            )

    prs.sort(key=lambda item: item["diffLines"], reverse=True)

    archived_to: Optional[str] = None
    if args.archive and (entries or notes):
        stamp = now_tz(cfg.get("timezone", "Asia/Seoul")).strftime("%Y-%m-%d-%H%M%S")
        archive_dir = repo_root / "night" / "archive"
        archive_dir.mkdir(parents=True, exist_ok=True)
        if ledger_path.exists():
            dst = archive_dir / f"ledger-{stamp}.jsonl"
            shutil.move(str(ledger_path), str(dst))
            archived_to = str(dst)
        if notes_dir.exists() and any(notes_dir.glob("*.md")):
            notes_archive = archive_dir / f"notes-{stamp}"
            notes_archive.mkdir(parents=True, exist_ok=True)
            for p in notes_dir.glob("*.md"):
                shutil.move(str(p), str(notes_archive / p.name))

    report = {
        "repo": cfg.get("repo", repo_root.name),
        "hasActivity": bool(entries or notes),
        "totalEvents": len(entries),
        "eventCounts": counts,
        "prs": prs,
        "parked": parked,
        "failed": failed,
        "orphanNotes": {k: v for k, v in notes.items() if k not in {str(p.get("ticket")) for p in parked}},
        "archivedTo": archived_to,
    }
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="Night Factory deterministic gate and ledger CLI")
    p.add_argument("--repo", default=".", help="Repository root path (default: current directory)")
    sub = p.add_subparsers(dest="command", required=True)

    pf = sub.add_parser("preflight", help="Check STOP file, shift cutoff, and config/queue health")
    pf.add_argument("--enforce-cutoff", action="store_true", help="Fail if outside overnight shift window")
    pf.add_argument("--queue", default=None, help="Path to queue JSON")
    pf.set_defaults(func=cmd_preflight)

    vq = sub.add_parser("validate-queue", help="Validate and deduplicate night/queue.json")
    vq.add_argument("--queue", default=None, help="Path to queue JSON")
    vq.set_defaults(func=cmd_validate_queue)

    ck = sub.add_parser("check", help="Run all deterministic gates on a worker worktree")
    ck.add_argument("--ticket-id", required=True, help="Ticket ID (e.g. T-01 or PROJ-123)")
    ck.add_argument("--workdir", required=True, help="Worker git worktree path")
    ck.add_argument("--base", default=None, help="Git base ref (default: origin/<baseBranch>, or <baseBranch> without origin)")
    ck.add_argument("--verify", default=None, help="Override verify shell command")
    ck.add_argument("--max-diff", type=int, default=None, help="Override max diff lines")
    ck.add_argument("--forbidden", default=None, help="Comma-separated extra forbidden paths")
    ck.add_argument("--timeout", type=int, default=None, help="Verify command timeout in seconds")
    ck.add_argument("--queue", default=None, help="Path to queue JSON")
    ck.add_argument("--allow-test-skip", action="store_true", help="Allow test skip patterns")
    ck.add_argument("--allow-zero-tests", action="store_true", help="Allow zero-test verify output")
    ck.set_defaults(func=cmd_check)

    lg = sub.add_parser("log", help="Append one JSONL event to night/ledger.jsonl")
    lg.add_argument("--event", required=True, help="Event name (shift_start, start, pr, parked, failed, ...)")
    lg.add_argument("--ticket", default=None, help="Ticket ID")
    lg.add_argument("--data", default=None, help="Extra JSON object string")
    lg.set_defaults(func=cmd_log)

    sm = sub.add_parser("summary", help="Aggregate night/ledger.jsonl and night/notes/*.md")
    sm.add_argument("--archive", action="store_true", help="Archive ledger and notes after reading")
    sm.set_defaults(func=cmd_summary)

    return p


def main(argv: Optional[List[str]] = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        return int(args.func(args))
    except GateConfigError as exc:
        print(json.dumps({"ok": False, "status": "config_error", "error": str(exc)}, ensure_ascii=False))
        return 1


if __name__ == "__main__":
    sys.exit(main())
