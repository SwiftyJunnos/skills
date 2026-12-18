#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Tests for preflight.sh: non-VCS warning (F9) and interpreter pin check (G)."""

import os
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path

SKILL = Path(__file__).resolve().parents[1]
PREFLIGHT = SKILL / "scripts" / "preflight.sh"
TOOLCHAIN = (SKILL / "breeze" / "lean" / "lean-toolchain").read_text().strip()
LEAN_VER = TOOLCHAIN.split(":")[-1].lstrip("v")


def write_exec(path: Path, content: str) -> None:
    path.write_text(content)
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


def make_stub_bin(bin_dir: Path) -> None:
    """Stub elan/lake/lean/timeout/systemd-run so preflight runs fast and offline."""
    bin_dir.mkdir(parents=True, exist_ok=True)
    write_exec(bin_dir / "elan", "#!/bin/sh\nexit 0\n")
    write_exec(bin_dir / "lake", "#!/bin/sh\nexit 0\n")
    write_exec(
        bin_dir / "lean",
        f"#!/bin/sh\necho 'Lean (version {LEAN_VER}, test)'\n",
    )
    write_exec(
        bin_dir / "systemd-run",
        "#!/bin/sh\n"
        'case " $* " in\n'
        '  *" --user --scope "*" probe "*) echo memguard-capped-probe-ok; exit 0 ;;\n'
        "  *) exit 1 ;;\n"
        "esac\n",
    )
    write_exec(
        bin_dir / "timeout",
        "#!/bin/sh\n"
        'if [ "${1:-}" = "-k" ]; then shift 2; fi\n'
        "shift\n"
        'case "${1:-}" in\n'
        '  systemd-run) exec "$@" ;;\n'
        "  *) exit 1 ;;\n"
        "esac\n",
    )


def make_semantics(sem_dir: Path) -> None:
    """Minimal semantics tree with Python and Go oracle.toml pins."""
    sem_dir.mkdir(parents=True, exist_ok=True)
    (sem_dir / "lakefile.toml").write_text('name = "LeanSemantics"\n')
    (sem_dir / "lean-toolchain").write_text(TOOLCHAIN + "\n")

    py_dir = sem_dir / "Languages" / "Python"
    (py_dir / "Frontend").mkdir(parents=True)
    (py_dir / "Conformance" / "handwritten").mkdir(parents=True)
    (py_dir / "Frontend" / "py2lhl.py").write_text("# stub\n")
    (py_dir / "Frontend" / "FEATURES.md").write_text("# features\n")
    (py_dir / "Conformance" / "handwritten" / "a.py").write_text("x = 1\n")
    (py_dir / "oracle.toml").write_text(
        'implementation = "cpython"\n'
        'version = "3.12.15"\n'
        "builds = [\n"
        '  "3.12.15",\n'
        '  # comment with "ignored" quotes\n'
        '  "3.12.15+vendor",\n'
        "]\n"
        'upstream_commit = "e848e4b09ca4bc67c0041c9ce7526dae471d4c36"\n'
    )

    go_dir = sem_dir / "Languages" / "Go"
    (go_dir / "Frontend").mkdir(parents=True)
    (go_dir / "Conformance" / "handwritten").mkdir(parents=True)
    (go_dir / "Frontend" / "go2lhl.py").write_text("# stub\n")
    (go_dir / "Frontend" / "FEATURES.md").write_text("# features\n")
    (go_dir / "Conformance" / "handwritten" / "a.go").write_text("package main\n")
    (go_dir / "oracle.toml").write_text(
        'implementation = "gc"\nversion = "1.27.2"\nbuilds = ["go1.27.2 linux/amd64"]\n'
    )


def run_preflight(
    args: list[str],
    *,
    bin_dir: Path,
    sem_dir: Path,
    extra_env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    env = {
        k: v
        for k, v in os.environ.items()
        if not k.startswith(("CODE_PROOF_", "ANTONY_", "LEANSEM_", "LHL_", "MEMGUARD_"))
    }
    env["PATH"] = f"{bin_dir}:{env.get('PATH', '/usr/bin:/bin')}"
    env["LHL_DIST"] = "elan"
    env["LEANSEM_DIR"] = str(sem_dir)
    env["LEANSEM_GIT"] = ""
    if extra_env:
        env.update(extra_env)
    return subprocess.run(
        ["bash", str(PREFLIGHT), *args],
        capture_output=True,
        text=True,
        env=env,
        timeout=30,
        check=False,
    )


class PreflightTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.bin_dir = self.root / "bin"
        self.sem_dir = self.root / "semantics"
        make_stub_bin(self.bin_dir)
        make_semantics(self.sem_dir)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def test_non_vcs_path_warns(self) -> None:
        target = self.root / "plain" / "sort.py"
        target.parent.mkdir()
        target.write_text("def f(x): return x\n")
        fake_py = self.root / "py31215"
        write_exec(fake_py, "#!/bin/sh\necho 3.12.15\n")
        res = run_preflight(
            ["--lane", "flight", str(target)],
            bin_dir=self.bin_dir,
            sem_dir=self.sem_dir,
            extra_env={"LEANSEM_PYTHON": str(fake_py)},
        )
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("WARN  not in a git/hg/sl checkout", res.stdout)
        self.assertIn("sha256", res.stdout)

    def test_vcs_checkouts_do_not_warn(self) -> None:
        fake_py = self.root / "py31215"
        write_exec(fake_py, "#!/bin/sh\necho 3.12.15\n")
        for marker in (".git", ".hg", ".sl"):
            with self.subTest(marker=marker):
                repo = self.root / f"repo_{marker.lstrip('.')}"
                (repo / marker).mkdir(parents=True)
                target = repo / "sub" / "sort.py"
                target.parent.mkdir()
                target.write_text("def f(x): return x\n")
                res = run_preflight(
                    ["--lane", "flight", str(target)],
                    bin_dir=self.bin_dir,
                    sem_dir=self.sem_dir,
                    extra_env={"LEANSEM_PYTHON": str(fake_py)},
                )
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertNotIn("not in a git/hg/sl checkout", res.stdout)

    def test_python_pinned_build_ok_and_vendor_variant_ok(self) -> None:
        repo = self.root / "repo"
        (repo / ".git").mkdir(parents=True)
        target = repo / "sort.py"
        target.write_text("def f(x): return x\n")
        # A release build names no commit; a vendor build names upstream_commit's prefix.
        for ver, commit in (("3.12.15", ""), ("3.12.15+vendor", "e848e4b")):
            with self.subTest(ver=ver):
                fake_py = self.root / f"py_{ver}"
                write_exec(fake_py, f"#!/bin/sh\nprintf '{ver}\\n{commit}\\n'\n")
                res = run_preflight(
                    ["--lane", "flight", str(target)],
                    bin_dir=self.bin_dir,
                    sem_dir=self.sem_dir,
                    extra_env={"LEANSEM_PYTHON": str(fake_py)},
                )
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn(f"OK    Python interpreter: {fake_py} ({ver})", res.stdout)

    def test_python_unpinned_build_stops_with_versions(self) -> None:
        repo = self.root / "repo"
        (repo / ".git").mkdir(parents=True)
        target = repo / "sort.py"
        target.write_text("def f(x): return x\n")
        fake_py = self.root / "py311"
        write_exec(fake_py, "#!/bin/sh\necho 3.11.9\n")
        res = run_preflight(
            ["--lane", "flight", str(target)],
            bin_dir=self.bin_dir,
            sem_dir=self.sem_dir,
            extra_env={"LEANSEM_PYTHON": str(fake_py)},
        )
        self.assertEqual(res.returncode, 3, res.stdout + res.stderr)
        self.assertIn("STOP  Python interpreter:", res.stdout)
        self.assertIn("3.11.9", res.stdout)
        self.assertIn("3.12.15", res.stdout)
        self.assertIn("LEANSEM_PYTHON", res.stdout)

    def test_python_missing_interpreter_stops(self) -> None:
        repo = self.root / "repo"
        (repo / ".git").mkdir(parents=True)
        target = repo / "sort.py"
        target.write_text("def f(x): return x\n")
        res = run_preflight(
            ["--lane", "flight", str(target)],
            bin_dir=self.bin_dir,
            sem_dir=self.sem_dir,
            extra_env={"LEANSEM_PYTHON": str(self.root / "no-such-python")},
        )
        self.assertEqual(res.returncode, 3, res.stdout + res.stderr)
        self.assertIn("STOP  Python interpreter:", res.stdout)
        self.assertIn("not found", res.stdout)
        self.assertIn("3.12.15", res.stdout)

    def test_breeze_lane_does_not_stop_on_interpreter_pin(self) -> None:
        repo = self.root / "repo"
        (repo / ".git").mkdir(parents=True)
        target = repo / "sort.py"
        target.write_text("def f(x): return x\n")
        fake_py = self.root / "py311"
        write_exec(fake_py, "#!/bin/sh\necho 3.11.9\n")
        res = run_preflight(
            ["--lane", "breeze", str(target)],
            bin_dir=self.bin_dir,
            sem_dir=self.sem_dir,
            extra_env={"LEANSEM_PYTHON": str(fake_py)},
        )
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertNotIn("STOP", res.stdout)

    def test_vendor_build_without_matching_commit_stops(self) -> None:
        target = self.repo_target()
        for commit in ("", "deadbee"):
            with self.subTest(commit=commit):
                fake_py = self.root / f"py_vendor_{commit or 'none'}"
                write_exec(fake_py, f"#!/bin/sh\nprintf '3.12.15+vendor\\n{commit}\\n'\n")
                res = self.run_discovery(target, LEANSEM_PYTHON=str(fake_py))
                self.assertEqual(res.returncode, 3, res.stdout + res.stderr)
                self.assertIn("STOP  Python interpreter: LEANSEM_PYTHON=", res.stdout)
                self.assertIn("deadbee" if commit else "names no build commit", res.stdout)

    def test_unpinned_python3_discovers_pinned_minor_on_path(self) -> None:
        target = self.repo_target()
        write_exec(self.bin_dir / "python3", "#!/bin/sh\necho 3.13.1\n")
        write_exec(self.bin_dir / "python3.12", "#!/bin/sh\necho 3.12.15\n")
        res = self.run_discovery(target)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn(
            "WARN  Python interpreter: python3 is 3.13.1 (unpinned); using pinned "
            f"{self.bin_dir / 'python3.12'} (3.12.15)",
            res.stdout,
        )
        self.assertIn(f"export LEANSEM_PYTHON={self.bin_dir / 'python3.12'}", res.stdout)

    def test_unpinned_python3_discovers_pinned_via_uv(self) -> None:
        target = self.repo_target()
        pinned = self.root / "uv-python" / "python3"
        pinned.parent.mkdir()
        write_exec(pinned, "#!/bin/sh\necho 3.12.15\n")
        write_exec(self.bin_dir / "python3", "#!/bin/sh\necho 3.12.3\n")
        write_exec(self.bin_dir / "python3.12", "#!/bin/sh\necho 3.12.3\n")
        write_exec(
            self.bin_dir / "uv",
            '#!/bin/sh\n[ "$UV_PYTHON_DOWNLOADS $1 $2 $3" = "never python find 3.12.15" ] '
            f"&& echo {pinned}\n",
        )
        res = self.run_discovery(target)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn(f"using pinned {pinned} (3.12.15)", res.stdout)
        self.assertIn(f"export LEANSEM_PYTHON={pinned}", res.stdout)

    def test_explicit_unpinned_choice_is_not_overridden(self) -> None:
        target = self.repo_target()
        write_exec(self.bin_dir / "python3.12", "#!/bin/sh\necho 3.12.15\n")
        explicit = self.root / "py313"
        write_exec(explicit, "#!/bin/sh\necho 3.13.1\n")
        res = self.run_discovery(target, LEANSEM_PYTHON=str(explicit))
        self.assertEqual(res.returncode, 3, res.stdout + res.stderr)
        self.assertIn(f"STOP  Python interpreter: LEANSEM_PYTHON={explicit} is 3.13.1", res.stdout)
        self.assertNotIn("using pinned", res.stdout)

    def test_patch_drift_without_candidate_stops_with_remedy(self) -> None:
        target = self.repo_target()
        write_exec(self.bin_dir / "python3", "#!/bin/sh\necho 3.12.3\n")
        write_exec(self.bin_dir / "python3.12", "#!/bin/sh\necho 3.12.3\n")
        write_exec(self.bin_dir / "uv", "#!/bin/sh\nexit 2\n")
        res = self.run_discovery(target)
        self.assertEqual(res.returncode, 3, res.stdout + res.stderr)
        self.assertIn("STOP  Python interpreter: python3 is 3.12.3", res.stdout)
        self.assertIn("same-minor patch drift", res.stdout)
        self.assertIn("uv python install 3.12.15", res.stdout)
        self.assertIn('export LEANSEM_PYTHON="$(uv python find 3.12.15)"', res.stdout)

    def repo_target(self) -> Path:
        repo = self.root / "repo"
        (repo / ".git").mkdir(parents=True, exist_ok=True)
        target = repo / "sort.py"
        target.write_text("def f(x): return x\n")
        return target

    def run_discovery(self, target: Path, **env: str) -> subprocess.CompletedProcess[str]:
        """Flight preflight that sees only bin_dir's interpreters: no host python3.12 or uv
        installs leak in."""
        return run_preflight(
            ["--lane", "flight", str(target)],
            bin_dir=self.bin_dir,
            sem_dir=self.sem_dir,
            extra_env={
                "HOME": str(self.root / "home"),
                **env,
            },
        )

    def test_go_unpinned_build_stops(self) -> None:
        repo = self.root / "repo"
        (repo / ".git").mkdir(parents=True)
        target = repo / "main.go"
        target.write_text("package main\n")
        fake_go = self.root / "go_old"
        write_exec(fake_go, "#!/bin/sh\necho 'go version go1.22.0 linux/amd64'\n")
        res = run_preflight(
            ["--lane", "flight", str(target)],
            bin_dir=self.bin_dir,
            sem_dir=self.sem_dir,
            extra_env={"LEANSEM_GO": str(fake_go)},
        )
        self.assertEqual(res.returncode, 3, res.stdout + res.stderr)
        self.assertIn("STOP  Go interpreter:", res.stdout)
        self.assertIn("go1.22.0 linux/amd64", res.stdout)
        self.assertIn("go1.27.2 linux/amd64", res.stdout)


FRONTEND_WITH_REPORT = """#!/usr/bin/env python3
# --report-all stub: a source holding FAIL has one function rejected.
import json, sys
src = open(sys.argv[sys.argv.index("--src") + 1]).read()
bad = "FAIL" in src
print(json.dumps({"totals": {"functions_translating": 0 if bad else 1, "functions_total": 1,
    "distinct_constructs": ["Lambda", "call of a local"] if bad else []}}))
sys.exit(3 if bad else 0)
"""


class CoverageTests(unittest.TestCase):
    """F1: flight preflight counts the functions the frontend would translate."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.bin_dir = self.root / "bin"
        self.sem_dir = self.root / "semantics"
        make_stub_bin(self.bin_dir)
        write_exec(
            self.bin_dir / "timeout",
            '#!/bin/sh\nif [ "${1:-}" = "-k" ]; then shift 2; fi\nshift\nexec "$@"\n',
        )
        make_semantics(self.sem_dir)
        (self.sem_dir / "Languages" / "Python" / "Frontend" / "py2lhl.py").write_text(
            FRONTEND_WITH_REPORT + "# --report-all\n"
        )
        # A pinned interpreter that still runs scripts: version queries say 3.12.15.
        self.py = self.root / "py"
        write_exec(
            self.py,
            "#!/bin/sh\n"
            'case "$2" in *functions_translating*) exec python3 "$@" ;; esac\n'
            'if [ "$1" = -c ]; then echo 3.12.15; exit 0; fi\n'
            'exec python3 "$@"\n',
        )
        self.repo = self.root / "repo"
        (self.repo / ".git").mkdir(parents=True)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def run_on(self, text: str, **env: str) -> subprocess.CompletedProcess[str]:
        target = self.repo / "m.py"
        target.write_text(text)
        return run_preflight(
            ["--lane", "flight", str(target)],
            bin_dir=self.bin_dir,
            sem_dir=self.sem_dir,
            extra_env={"LEANSEM_PYTHON": str(self.py), **env},
        )

    def test_full_coverage_ok(self) -> None:
        res = self.run_on("def f(x): return x\n")
        self.assertIn("OK    Python coverage: 1/1 functions translate", res.stdout)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

    def test_rejection_stops_with_constructs(self) -> None:
        res = self.run_on("# FAIL\n")
        self.assertEqual(res.returncode, 3, res.stdout + res.stderr)
        self.assertIn("STOP  Python coverage: 0/1 functions translate", res.stdout)
        self.assertIn("Lambda, call of a local", res.stdout)
        self.assertIn("breeze", res.stdout)

    def test_approved_building_warns(self) -> None:
        # ANTONY_BUILD_APPROVED: the name before the rename, still read when the new one is unset.
        for name in ("CODE_PROOF_BUILD_APPROVED", "ANTONY_BUILD_APPROVED"):
            with self.subTest(name=name):
                res = self.run_on("# FAIL\n", **{name: "1"})
                self.assertIn("WARN  Python coverage: 0/1", res.stdout)
                self.assertNotIn("STOP  Python coverage", res.stdout)

    def test_failing_frontend_is_not_ok(self) -> None:
        (self.sem_dir / "Languages" / "Python" / "Frontend" / "py2lhl.py").write_text(
            "import sys\nsys.exit(1)  # --report-all\n"
        )
        res = self.run_on("def f(x): return x\n")
        self.assertIn(
            "WARN  Python coverage: the frontend's report failed on 1 file(s)", res.stdout
        )
        self.assertNotIn("OK    Python coverage", res.stdout)

    def test_missing_interpreter_skips_coverage(self) -> None:
        res = self.run_on("# FAIL\n", LEANSEM_PYTHON=str(self.root / "no-such-python"))
        self.assertIn("STOP  Python interpreter:", res.stdout)
        self.assertNotIn("Python coverage", res.stdout)

    def test_frontend_without_report_notes(self) -> None:
        (self.sem_dir / "Languages" / "Python" / "Frontend" / "py2lhl.py").write_text("# stub\n")
        res = self.run_on("# FAIL\n")
        self.assertIn(
            "NOTE  Python coverage: this semantics' frontend has no --report-all", res.stdout
        )


CXX_LANG = SKILL / "scripts" / "cxx-lang.sh"
# The source tree carries the deep C++ semantics' block; the open-source export does not.
DEEP_CXX = ("bundle:" + "drop-begin") in CXX_LANG.read_text()


def make_lang(sem_dir: Path, lang: str) -> None:
    """A ready language folder: pin, frontend, FEATURES.md and a conformance program."""
    d = sem_dir / "Languages" / lang
    (d / "Frontend").mkdir(parents=True)
    (d / "Conformance" / "handwritten").mkdir(parents=True)
    (d / "Frontend" / "fe.py").write_text("# stub\n")
    (d / "Frontend" / "FEATURES.md").write_text("# features\n")
    (d / "Conformance" / "handwritten" / "a.cpp").write_text("int f() { return 0; }\n")
    (d / "oracle.toml").write_text('compiler = "clang++"\n')


class LangOfTests(unittest.TestCase):
    """lang_of maps the extensions the semantics ships folders for."""

    def test_extensions_map_to_folders(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bin_dir = root / "bin"
            make_stub_bin(bin_dir)
            sem = root / "semantics"
            make_semantics(sem)
            (root / "repo" / ".git").mkdir(parents=True)
            cases = {
                "a.php": "Hack",
                "a.hack": "Hack",
                "a.hhi": "Hack",
                "a.cs": "CSharp",
                "a.erl": "Erlang",
                "a.hrl": "Erlang",
                "a.ptx": "Ptx",
            }
            for name, lang in cases.items():
                with self.subTest(name=name):
                    target = root / "repo" / name
                    target.write_text("x\n")
                    res = run_preflight(
                        ["--lane", "flight", str(target)], bin_dir=bin_dir, sem_dir=sem
                    )
                    self.assertIn(f"{lang}: missing", res.stdout, res.stdout)


class CxxFolderTests(unittest.TestCase):
    """C++ sources go to the folder scripts/cxx-lang.sh names."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.bin_dir = self.root / "bin"
        make_stub_bin(self.bin_dir)
        self.target = self.root / "repo" / "a.cpp"
        (self.root / "repo" / ".git").mkdir(parents=True)
        self.target.write_text("int f() { return 0; }\n")

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def folder(self, *langs: str) -> str:
        sem = self.root / ("sem-" + "-".join(langs or ("none",)))
        make_semantics(sem)
        for lang in langs:
            make_lang(sem, lang)
        return subprocess.run(
            ["bash", "-c", f'source "{CXX_LANG}" && cxx_lang "$1"', "_", str(sem)],
            capture_output=True,
            text=True,
            check=True,
        ).stdout.strip()

    def test_cpp_alone(self) -> None:
        self.assertEqual(self.folder("Cpp"), "Cpp")

    def test_deep_cxx_first_where_shipped(self) -> None:
        self.assertEqual(self.folder("Cxx", "Cpp"), "Cpp")
        self.assertEqual(self.folder(), "Cpp")

    def test_preflight_reports_the_cpp_folder(self) -> None:
        sem = self.root / "semantics"
        make_semantics(sem)
        make_lang(sem, "Cpp")
        res = run_preflight(
            ["--lane", "flight", str(self.target)], bin_dir=self.bin_dir, sem_dir=sem
        )
        self.assertIn("OK    Cpp: ready", res.stdout, res.stdout + res.stderr)
        self.assertNotIn("Cxx:", res.stdout)


if __name__ == "__main__":
    unittest.main()
