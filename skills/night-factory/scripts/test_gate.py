#!/usr/bin/env python3
"""Behavior tests for generalized night-factory gate.py."""

from __future__ import annotations

import datetime as dt
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

GATE_PATH = Path(__file__).resolve().parent / "gate.py"
sys.path.insert(0, str(GATE_PATH.parent))
import gate  # noqa: E402


def run_git(repo: Path, *args: str) -> str:
    res = subprocess.run(
        ["git", *args],
        cwd=str(repo),
        capture_output=True,
        text=True,
        check=True,
    )
    return res.stdout.strip()


def run_gate(repo: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(GATE_PATH), "--repo", str(repo), *args],
        capture_output=True,
        text=True,
    )


class GateBehaviorTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name) / "repo"
        self.repo.mkdir()
        run_git(self.repo, "init", "-b", "main")
        run_git(self.repo, "config", "user.email", "night@example.com")
        run_git(self.repo, "config", "user.name", "Night Factory")

        (self.repo / "night").mkdir()
        (self.repo / "src").mkdir()
        (self.repo / "tests").mkdir()
        (self.repo / "src" / "app.ts").write_text("export const x = 1;\n", encoding="utf-8")
        (self.repo / "tests" / "app.test.ts").write_text("test('ok', () => {});\n", encoding="utf-8")
        self.write_config()
        run_git(self.repo, "add", "-A")
        run_git(self.repo, "commit", "-m", "initial")

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def write_config(self, extra: dict | None = None) -> None:
        cfg = {
            "repo": "test-repo",
            "baseBranch": "main",
            "stopHour": 6,
            "stopMinute": 30,
            "shiftStartHour": 20,
            "timezone": "Asia/Seoul",
            "defaultBudgetMinutes": 45,
            "defaultMaxDiffLines": 20,
            "verifyTimeoutSeconds": 30,
            "globalForbiddenPaths": [".env", ".env.*", ".github/", "scripts/release.sh"],
        }
        if extra:
            cfg.update(extra)
        (self.repo / "night" / "config.json").write_text(json.dumps(cfg), encoding="utf-8")

    def test_cutoff_overnight_window(self) -> None:
        tz = dt.timezone(dt.timedelta(hours=9))
        self.assertFalse(gate.is_past_cutoff(dt.datetime(2026, 12, 25, 22, 30, tzinfo=tz), 6, 30, 20))
        self.assertFalse(gate.is_past_cutoff(dt.datetime(2026, 12, 26, 2, 15, tzinfo=tz), 6, 30, 20))
        self.assertTrue(gate.is_past_cutoff(dt.datetime(2026, 12, 26, 6, 30, tzinfo=tz), 6, 30, 20))
        self.assertTrue(gate.is_past_cutoff(dt.datetime(2026, 12, 26, 14, 0, tzinfo=tz), 6, 30, 20))

    def test_preflight_respects_stop_file(self) -> None:
        ok = run_gate(self.repo, "preflight")
        self.assertEqual(ok.returncode, 0, ok.stderr)

        (self.repo / "night" / "STOP").write_text("halt\n", encoding="utf-8")
        stopped = run_gate(self.repo, "preflight")
        self.assertEqual(stopped.returncode, 2)
        self.assertEqual(json.loads(stopped.stdout)["reason"], "stop_file")

    def test_validate_queue_enforces_universal_and_config_blocked_patterns(self) -> None:
        self.write_config(
            {
                "blockedVerifyPatterns": [
                    {
                        "name": "raw_xcodebuild",
                        "pattern": r"""(?:^|[;&|(\s"'])(?:xcrun\s+)?(?:[^\s"'`;&|()]*/)?xcodebuild(?!-safe\.sh)(?=\s|$|[;&|)"'`])""",
                    }
                ]
            }
        )
        q = [
            {
                "id": "T-01",
                "title": "Valid ticket",
                "outcome": "Add unit test",
                "verify": "echo '10 tests passed'",
            },
            {
                "id": "T-01",
                "title": "Duplicate",
                "outcome": "Dup",
                "verify": "echo ok",
            },
            {
                "id": "T-02",
                "title": "Dangerous push",
                "outcome": "Bad",
                "verify": "git push --force",
            },
            {
                "id": "T-02b",
                "title": "Config-blocked raw xcodebuild",
                "outcome": "Bad verify",
                "verify": "/usr/bin/xcodebuild test -scheme App",
            },
            {
                "id": "T-02c",
                "title": "Bad bool field",
                "outcome": "String bool must fail",
                "verify": "echo ok",
                "allowTestSkip": "false",
            },
            {
                "id": "T-03",
                "title": "Missing verify",
                "outcome": "No verify",
            },
            {
                "id": "T-04",
                "title": "Safe wrapper allowed",
                "outcome": "Uses safe wrapper",
                "verify": "scripts/xcodebuild-safe.sh test -scheme App",
            },
        ]
        (self.repo / "night" / "queue.json").write_text(json.dumps(q), encoding="utf-8")
        res = run_gate(self.repo, "validate-queue")
        self.assertEqual(res.returncode, 1)
        data = json.loads(res.stdout)
        self.assertEqual(data["validCount"], 2)
        self.assertEqual(data["rejectedCount"], 5)

    def test_check_passes_valid_change_and_resolves_local_base_without_origin(self) -> None:
        (self.repo / "src" / "app.ts").write_text("export const x = 2;\n", encoding="utf-8")
        # No --base passed and no origin remote -> resolves local `main`
        res = run_gate(
            self.repo,
            "check",
            "--ticket-id",
            "T-01",
            "--workdir",
            str(self.repo),
            "--verify",
            "echo '10 tests passed'",
        )
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        data = json.loads(res.stdout)
        self.assertEqual(data["status"], "passed")
        self.assertEqual(data["baseRef"], "main")
        self.assertEqual(data["diffLines"], 2)

    def test_check_returns_structured_error_for_missing_base_ref(self) -> None:
        res = run_gate(
            self.repo,
            "check",
            "--ticket-id",
            "T-01",
            "--workdir",
            str(self.repo),
            "--base",
            "origin/does-not-exist",
            "--verify",
            "echo ok",
        )
        self.assertEqual(res.returncode, 9)
        self.assertEqual(json.loads(res.stdout)["status"], "base_ref_not_found")

    def test_check_blocks_forbidden_untracked_and_renamed_paths_without_mutating_index(self) -> None:
        (self.repo / ".env.local").write_text("SECRET=1\n", encoding="utf-8")
        (self.repo / ".github" / "workflows").mkdir(parents=True)
        # Rename tracked file into forbidden directory to verify --no-renames catches it
        (self.repo / "src" / "app.ts").rename(self.repo / ".github" / "workflows" / "ci.yml")
        res = run_gate(
            self.repo,
            "check",
            "--ticket-id",
            "T-02",
            "--workdir",
            str(self.repo),
            "--base",
            "HEAD",
            "--verify",
            "echo ok",
        )
        self.assertEqual(res.returncode, 10)
        data = json.loads(res.stdout)
        self.assertEqual(data["status"], "forbidden_path_violation")
        violated_files = {v["file"] for v in data["violatedPaths"]}
        self.assertEqual(violated_files, {".env.local", ".github/workflows/ci.yml"})
        self.assertEqual(run_git(self.repo, "diff", "--cached", "--name-only"), "")

    def test_check_enforces_diff_budget(self) -> None:
        big = "\n".join(f"export const v{i} = {i};" for i in range(40)) + "\n"
        (self.repo / "src" / "big.ts").write_text(big, encoding="utf-8")
        res = run_gate(
            self.repo,
            "check",
            "--ticket-id",
            "T-03",
            "--workdir",
            str(self.repo),
            "--base",
            "HEAD",
            "--verify",
            "echo ok",
        )
        self.assertEqual(res.returncode, 12)
        self.assertEqual(json.loads(res.stdout)["status"], "diff_budget_exceeded")

    def test_check_detects_multilanguage_test_gaming(self) -> None:
        (self.repo / "tests" / "app.test.ts").write_text("test.skip('ok', () => {});\n", encoding="utf-8")
        res = run_gate(
            self.repo,
            "check",
            "--ticket-id",
            "T-04",
            "--workdir",
            str(self.repo),
            "--base",
            "HEAD",
            "--verify",
            "echo ok",
        )
        self.assertEqual(res.returncode, 13)
        self.assertEqual(json.loads(res.stdout)["status"], "test_gaming_detected")

        # Also verify Go/Rust test-skip detection in untracked files
        (self.repo / "tests" / "app.test.ts").write_text("test('ok', () => {});\n", encoding="utf-8")
        (self.repo / "foo_test.go").write_text("package p\nfunc TestX(t *testing.T) { t.Skip(\"later\") }\n", encoding="utf-8")
        res_go = run_gate(
            self.repo,
            "check",
            "--ticket-id",
            "T-04b",
            "--workdir",
            str(self.repo),
            "--base",
            "HEAD",
            "--verify",
            "echo ok",
        )
        self.assertEqual(res_go.returncode, 13)
        self.assertEqual(json.loads(res_go.stdout)["violations"][0]["rule"], "go_test_skip")

    def test_check_detects_silent_green_and_respects_ticket_opt_out(self) -> None:
        (self.repo / "src" / "app.ts").write_text("export const x = 3;\n", encoding="utf-8")
        silent = run_gate(
            self.repo,
            "check",
            "--ticket-id",
            "T-05",
            "--workdir",
            str(self.repo),
            "--base",
            "HEAD",
            "--verify",
            "echo 'running 0 tests'",
        )
        self.assertEqual(silent.returncode, 19)
        self.assertEqual(json.loads(silent.stdout)["status"], "silent_green_suspected")

        # Ticket-level allowZeroTests opt-out
        (self.repo / "night" / "queue.json").write_text(
            json.dumps(
                [
                    {
                        "id": "T-05",
                        "title": "Lint-only check",
                        "outcome": "Pass lint",
                        "verify": "echo 'running 0 tests'",
                        "allowZeroTests": True,
                    }
                ]
            ),
            encoding="utf-8",
        )
        allowed = run_gate(
            self.repo,
            "check",
            "--ticket-id",
            "T-05",
            "--workdir",
            str(self.repo),
            "--base",
            "HEAD",
        )
        self.assertEqual(allowed.returncode, 0, allowed.stdout + allowed.stderr)

    def test_check_detects_infra_errors(self) -> None:
        (self.repo / "src" / "app.ts").write_text("export const x = 3;\n", encoding="utf-8")
        infra = run_gate(
            self.repo,
            "check",
            "--ticket-id",
            "T-05",
            "--workdir",
            str(self.repo),
            "--base",
            "HEAD",
            "--verify",
            "echo '429 Too Many Requests' >&2; exit 1",
        )
        self.assertEqual(infra.returncode, 17)
        self.assertTrue(json.loads(infra.stdout)["infraError"])

    def test_check_parks_on_notes_md(self) -> None:
        (self.repo / "NOTES.md").write_text("Need product decision on edge case.\n", encoding="utf-8")
        res = run_gate(
            self.repo,
            "check",
            "--ticket-id",
            "T-06",
            "--workdir",
            str(self.repo),
            "--base",
            "HEAD",
            "--verify",
            "echo ok",
        )
        self.assertEqual(res.returncode, 4)
        self.assertTrue((self.repo / "night" / "notes" / "T-06.md").exists())

    def test_log_and_summary_archive(self) -> None:
        run_gate(self.repo, "log", "--event", "shift_start", "--data", '{"count": 2}')
        run_gate(
            self.repo,
            "log",
            "--event",
            "pr",
            "--ticket",
            "T-01",
            "--data",
            '{"title":"Small","url":"https://example.com/pr/1","diffLines":40}',
        )
        run_gate(
            self.repo,
            "log",
            "--event",
            "pr",
            "--ticket",
            "T-02",
            "--data",
            '{"title":"Big","url":"https://example.com/pr/2","diffLines":220}',
        )
        res = run_gate(self.repo, "summary", "--archive")
        self.assertEqual(res.returncode, 0, res.stderr)
        data = json.loads(res.stdout)
        self.assertTrue(data["hasActivity"])
        self.assertEqual([p["ticket"] for p in data["prs"]], ["T-02", "T-01"])
        self.assertFalse((self.repo / "night" / "ledger.jsonl").exists())
        self.assertTrue(Path(data["archivedTo"]).exists())


if __name__ == "__main__":
    unittest.main()
