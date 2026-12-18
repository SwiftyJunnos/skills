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

"""Unit tests for `Languages/Python/Frontend/py2lhl.py --report-all [--json]`
and for operator rejection line numbers.

Runs under any Python 3 that can parse the files (does not require the pinned
oracle interpreter). Standard library only.
"""

from __future__ import annotations

import ast
import glob
import json
import os
import re
import subprocess
import sys
import tempfile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PY = os.path.join(REPO, "Languages", "Python")
PY2LHL = os.path.join(PY, "Frontend", "py2lhl.py")
sys.path.insert(0, os.path.join(PY, "Frontend"))
import py2lhl  # noqa: E402


def run_cli(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, PY2LHL, *args],
        capture_output=True,
        text=True,
    )


def write_tmp(tmpdir: str, name: str, src: str) -> str:
    path = os.path.join(tmpdir, name)
    with open(path, "w") as f:
        f.write(src)
    return path


def test_mixed_module(tmpdir: str) -> None:
    src = (
        "import os\n"                                  # line 1: Import
        "\n"                                           # line 2
        "def good(a, b):\n"                            # line 3: translates
        "    x = a + b\n"                              # line 4
        "    return x\n"                               # line 5
        "\n"                                           # line 6
        "def bad_sig(x: int = 1) -> int:\n"            # line 7: default args + annotations
        "    return x\n"                               # line 8
        "\n"                                           # line 9
        "def bad_body(xs, cb):\n"                      # line 10
        "    f = lambda v: v + 1\n"                    # line 11: Lambda
        "    y = cb(1)\n"                              # line 12: call of a local
        "    z = list()\n"                             # line 13: call of list
        "    q = y // 2\n"                             # line 14: FloorDiv
        "    i = j = 0\n"                              # line 15: chained assignment
        "    xs.append(i)\n"                           # line 16: Attribute (.append)
        "    return q + j\n"                           # line 17
    )
    path = write_tmp(tmpdir, "mixed.py", src)

    r = run_cli("--src", path, "--report-all", "--json")
    assert r.returncode == 3, f"expected rc=3, got {r.returncode}: {r.stderr}"
    rep = json.loads(r.stdout)

    assert rep["file"] == "mixed.py"
    assert rep["translates"] is False
    assert rep["interpreter"]["running"] == sys.version.split()[0]
    assert rep["interpreter"]["pinned"] == py2lhl.pinned_builds()
    assert rep["interpreter"]["is_pinned"] == (
        rep["interpreter"]["running"] in rep["interpreter"]["pinned"]
    )

    assert rep["module_rejections"] == [
        {"line": 1, "construct": "Import", "reason": "import (Import)"},
    ], rep["module_rejections"]

    funcs = {f["name"]: f for f in rep["functions"]}
    assert list(funcs) == ["good", "bad_sig", "bad_body"]

    assert funcs["good"] == {
        "name": "good",
        "line": 3,
        "translates": True,
        "rejections": [],
    }, funcs["good"]

    assert funcs["bad_sig"]["line"] == 7
    assert funcs["bad_sig"]["translates"] is False
    assert funcs["bad_sig"]["rejections"] == [
        {"line": 7, "construct": "annotations", "reason": "annotations"},
        {
            "line": 7,
            "construct": "non-positional parameters",
            "reason": "parameters other than plain positional ones",
        },
    ], funcs["bad_sig"]["rejections"]

    assert funcs["bad_body"]["line"] == 10
    assert funcs["bad_body"]["translates"] is False
    assert funcs["bad_body"]["rejections"] == [
        {"line": 11, "construct": "Lambda", "reason": "lambda (Lambda)"},
        {"line": 12, "construct": "call of a local", "reason": "call of a local"},
        {
            "line": 13,
            "construct": "Call",
            "reason": "call of list, neither a module function nor a builtin of the slice",
        },
        {"line": 14, "construct": "FloorDiv", "reason": "floor division (FloorDiv)"},
        {"line": 15, "construct": "chained assignment", "reason": "chained assignment"},
        {
            "line": 16,
            "construct": "Attribute",
            "reason": "attribute access (methods, modules) (Attribute)",
        },
    ], funcs["bad_body"]["rejections"]

    assert rep["totals"] == {
        "functions_translating": 1,
        "functions_total": 3,
        "module_rejections": 1,
        "function_rejections": 8,
        "distinct_constructs": [
            "Attribute",
            "Call",
            "FloorDiv",
            "Import",
            "Lambda",
            "annotations",
            "call of a local",
            "chained assignment",
            "non-positional parameters",
        ],
    }, rep["totals"]

    # Human-readable report (without --json) includes the key details.
    rt = run_cli("--src", path, "--report-all")
    assert rt.returncode == 3, rt.stderr
    assert "pinned:" in rt.stdout
    assert "version gate skipped" in rt.stdout
    assert "line 1: import (Import)" in rt.stdout
    assert "function good (line 3): translates" in rt.stdout
    assert "line 14: floor division (FloorDiv)" in rt.stdout
    assert "line 15: chained assignment" in rt.stdout
    assert "functions translating 1/3" in rt.stdout


def test_operator_line_numbers(tmpdir: str) -> None:
    cases = [
        ("floordiv", "def f(a):\n    return a // 2\n", 2, "floor division (FloorDiv)"),
        ("truediv", "def f(a):\n    return a / 2\n", 2, "true division (float) (Div)"),
        ("mod", "def f(a):\n    return a % 2\n", 2, "% (Mod)"),
        ("pow", "def f(a):\n    return a ** 2\n", 2, "** (Pow)"),
        ("lshift", "def f(a):\n    return a << 1\n", 2, "<< (LShift)"),
        ("invert", "def f(a):\n    return ~a\n", 2, "~ (Invert)"),
        ("in_op", "def f(a, xs):\n    return a in xs\n", 2, "in (In)"),
        ("not_in_op", "def f(a, xs):\n    return a not in xs\n", 2, "not in (NotIn)"),
        ("aug_floordiv", "def f(a):\n    a //= 2\n    return a\n", 2, "floor division (FloorDiv)"),
    ]
    for label, src, want_line, want_reason in cases:
        # Normal translate() path must report the enclosing node's line, never `line ?`.
        try:
            py2lhl.translate(src, "T", None, f"{label}.py")
        except py2lhl.Reject as e:
            msg = str(e)
            assert "line ?" not in msg, f"{label}: got {msg!r}"
            assert msg == f"line {want_line}: {want_reason}", f"{label}: got {msg!r}"
        else:
            raise AssertionError(f"{label}: expected Reject")

        # --report-all path must agree on line and reason.
        path = write_tmp(tmpdir, f"{label}.py", src)
        r = run_cli("--src", path, "--report-all", "--json")
        assert r.returncode == 3, label
        rep = json.loads(r.stdout)
        rejs = rep["functions"][0]["rejections"]
        assert rejs == [{
            "line": want_line,
            "construct": rejs[0]["construct"],
            "reason": want_reason,
        }], (label, rejs)


def test_func_filtering_and_clean_module(tmpdir: str) -> None:
    src = (
        "def ok(x):\n"
        "    return x + 1\n"
        "\n"
        "def calls_bad(x):\n"
        "    return bad(x)\n"
        "\n"
        "def bad(x):\n"
        "    return x // 2\n"
    )
    path = write_tmp(tmpdir, "filter.py", src)

    # Selecting `ok` still rejects because Translator.__init__ runs `check()`
    # across the whole module body (including `bad`'s FloorDiv) -> exit 3.
    r = run_cli("--src", path, "--report-all", "--json", "--func", "ok")
    assert r.returncode == 3, f"expected rc=3, got {r.returncode}: {r.stdout} {r.stderr}"
    rep = json.loads(r.stdout)
    assert rep["translates"] is False
    assert [f["name"] for f in rep["functions"]] == ["ok"]
    assert rep["functions"][0]["translates"] is True
    assert rep["module_rejections"] == [
        {"line": 8, "construct": "FloorDiv", "reason": "floor division (FloorDiv)"},
    ], rep["module_rejections"]
    assert rep["totals"]["functions_translating"] == 1
    assert rep["totals"]["functions_total"] == 1
    assert rep["totals"]["distinct_constructs"] == ["FloorDiv"]

    # Selecting `calls_bad` follows the reach set into `bad` -> exit 3,
    # with the FloorDiv attributed to `bad` rather than module_rejections.
    r2 = run_cli("--src", path, "--report-all", "--json", "--func", "calls_bad")
    assert r2.returncode == 3
    rep2 = json.loads(r2.stdout)
    assert rep2["translates"] is False
    assert rep2["module_rejections"] == []
    funcs2 = {f["name"]: f for f in rep2["functions"]}
    assert list(funcs2) == ["calls_bad", "bad"]
    assert funcs2["calls_bad"]["translates"] is True
    assert funcs2["bad"]["translates"] is False
    assert funcs2["bad"]["rejections"][0]["line"] == 8

    # Selecting a missing function reports both the missing function and the
    # unvisited module-wide FloorDiv in module_rejections -> exit 3.
    r3 = run_cli("--src", path, "--report-all", "--json", "--func", "nope")
    assert r3.returncode == 3
    rep3 = json.loads(r3.stdout)
    assert rep3["translates"] is False
    assert rep3["module_rejections"] == [
        {"line": 8, "construct": "FloorDiv", "reason": "floor division (FloorDiv)"},
        {"line": None, "construct": "missing function", "reason": "no function nope"},
    ], rep3["module_rejections"]

    # When another unreached function only fails in `func()` (not `__init__`),
    # selecting `ok` translates cleanly in both normal mode and --report-all.
    clean_src = (
        "def ok(x):\n"
        "    return x + 1\n"
        "\n"
        "def bad_sig(x=1):\n"
        "    return x\n"
    )
    clean_path = write_tmp(tmpdir, "filter_clean.py", clean_src)
    r4 = run_cli("--src", clean_path, "--report-all", "--json", "--func", "ok")
    assert r4.returncode == 0, f"expected rc=0, got {r4.returncode}: {r4.stdout} {r4.stderr}"
    rep4 = json.loads(r4.stdout)
    assert rep4["translates"] is True
    assert rep4["module_rejections"] == []
    assert [f["name"] for f in rep4["functions"]] == ["ok"]
    assert rep4["totals"]["distinct_constructs"] == []

    # Duplicate `def` or builtin shadowing in another function still rejects
    # `--func ok` (matching Translator.__init__).
    dup_path = write_tmp(
        tmpdir,
        "dup_other.py",
        "def ok(x):\n    return x\ndef f():\n    return 1\ndef f():\n    return 2\n",
    )
    r5 = run_cli("--src", dup_path, "--report-all", "--json", "--func", "ok")
    assert r5.returncode == 3
    rep5 = json.loads(r5.stdout)
    assert rep5["translates"] is False
    assert rep5["module_rejections"] == [
        {"line": 5, "construct": "duplicate function", "reason": "function f defined twice"},
    ], rep5["module_rejections"]

    shadow_path = write_tmp(
        tmpdir,
        "shadow_other.py",
        "def ok(x):\n    return x\ndef len(x):\n    return x\n",
    )
    r6 = run_cli("--src", shadow_path, "--report-all", "--json", "--func", "ok")
    assert r6.returncode == 3
    rep6 = json.loads(r6.stdout)
    assert rep6["translates"] is False
    assert rep6["module_rejections"] == [
        {"line": 3, "construct": "shadowing builtin", "reason": "function len shadows a builtin name"},
    ], rep6["module_rejections"]


def test_syntax_and_compile_errors(tmpdir: str) -> None:
    # Parse error
    bad_syntax = write_tmp(tmpdir, "syn.py", "def f(:\n    pass\n")
    r = run_cli("--src", bad_syntax, "--report-all", "--json")
    assert r.returncode == 3
    rep = json.loads(r.stdout)
    assert rep["translates"] is False
    assert rep["module_rejections"][0]["construct"] == "SyntaxError"
    assert rep["module_rejections"][0]["line"] == 1

    # Compile-time error (`break` outside loop) plus an AST rejection in the same function.
    bad_compile = write_tmp(
        tmpdir,
        "brk.py",
        "def f(a):\n    break\n    return a // 2\n",
    )
    r2 = run_cli("--src", bad_compile, "--report-all", "--json")
    assert r2.returncode == 3
    rep2 = json.loads(r2.stdout)
    assert rep2["translates"] is False
    rejs = rep2["functions"][0]["rejections"]
    assert len(rejs) == 2, rejs
    assert rejs[0]["line"] == 2 and rejs[0]["construct"] == "SyntaxError"
    assert rejs[1]["line"] == 3 and rejs[1]["construct"] == "FloorDiv"


def test_cli_validation(tmpdir: str) -> None:
    p = write_tmp(tmpdir, "empty.py", "def f():\n    return 1\n")
    # --json without --report-all is an error.
    r1 = run_cli("--src", p, "--module", "T", "--json")
    assert r1.returncode == 2
    # Missing --module without --report-all is an error.
    r2 = run_cli("--src", p)
    assert r2.returncode == 2


def test_agrees_with_conformance_corpus() -> None:
    # Every handwritten program translates cleanly under --report-all.
    hw = sorted(glob.glob(os.path.join(PY, "Conformance", "handwritten", "*.py")))
    assert hw, "no handwritten programs found"
    for p in hw:
        r = run_cli("--src", p, "--report-all", "--json")
        assert r.returncode == 0, f"{p}: rc={r.returncode} {r.stdout} {r.stderr}"
        rep = json.loads(r.stdout)
        assert rep["translates"] is True, (p, rep)

    # Every rejection program fails under --report-all with its expected reason.
    rejs = sorted(glob.glob(os.path.join(PY, "Conformance", "reject", "*.py")))
    assert rejs, "no rejection programs found"
    for p in rejs:
        want = re.match(r"# expect-reject: (.*)", open(p).read())
        assert want, f"{p}: missing # expect-reject"
        r = run_cli("--src", p, "--report-all", "--json")
        assert r.returncode == 3, f"{p}: expected rc=3, got {r.returncode}"
        rep = json.loads(r.stdout)
        assert rep["translates"] is False, (p, rep)
        all_reasons = [x["reason"] for x in rep["module_rejections"]] + [
            x["reason"] for fn in rep["functions"] for x in fn["rejections"]
        ]
        all_constructs = [x["construct"] for x in rep["module_rejections"]] + [
            x["construct"] for fn in rep["functions"] for x in fn["rejections"]
        ]
        pat = r"(?<!\w)" + re.escape(want.group(1).strip()) + r"(?!\w)"
        # CPython's own SyntaxError wording can vary across minor versions
        # (e.g. "duplicate argument" in 3.12 vs "duplicate parameter" in 3.15);
        # require exact wording under the pinned interpreter and for all
        # non-SyntaxError rejections.
        if rep["interpreter"]["is_pinned"] or "SyntaxError" not in all_constructs:
            assert any(re.search(pat, reason) for reason in all_reasons), (
                f"{p}: want '{want.group(1)}', got {all_reasons}"
            )


def _translate_succeeds(src: str, roots: list[str] | None, name: str) -> bool:
    try:
        py2lhl.translate(src, "T", roots, name)
        return True
    except (py2lhl.Reject, SyntaxError):
        return False


def _top_level_func_names(src: str) -> list[str]:
    try:
        tree = ast.parse(src)
    except SyntaxError:
        return []
    seen: list[str] = []
    for s in tree.body:
        if isinstance(s, ast.FunctionDef) and s.name not in seen:
            seen.append(s.name)
    return seen


def test_parity_with_translate(tmpdir: str) -> None:
    """`report_all(...)[translates]` agrees with whether `translate()` succeeds
    across every handwritten/reject program and every `--func` on test fixtures."""
    hw = sorted(glob.glob(os.path.join(PY, "Conformance", "handwritten", "*.py")))
    rejs = sorted(glob.glob(os.path.join(PY, "Conformance", "reject", "*.py")))
    assert hw and rejs

    for path in [*hw, *rejs]:
        src = open(path).read()
        name = os.path.basename(path)
        for roots in [None, *([f] for f in _top_level_func_names(src))]:
            want = _translate_succeeds(src, roots, name)
            got = py2lhl.report_all(src, roots, name)["translates"]
            assert got is want, f"{path} roots={roots}: report_all={got}, translate={want}"

    fixtures = sorted(glob.glob(os.path.join(tmpdir, "*.py")))
    assert fixtures, "expected test fixtures in tmpdir"
    for path in fixtures:
        src = open(path).read()
        name = os.path.basename(path)
        root_sets: list[list[str] | None] = [
            None,
            *([f] for f in _top_level_func_names(src)),
            ["__nonexistent__"],
        ]
        for roots in root_sets:
            want = _translate_succeeds(src, roots, name)
            got = py2lhl.report_all(src, roots, name)["translates"]
            assert got is want, f"{path} roots={roots}: report_all={got}, translate={want}"


def main() -> None:
    with tempfile.TemporaryDirectory() as tmpdir:
        test_mixed_module(tmpdir)
        test_operator_line_numbers(tmpdir)
        test_func_filtering_and_clean_module(tmpdir)
        test_syntax_and_compile_errors(tmpdir)
        test_cli_validation(tmpdir)
        test_parity_with_translate(tmpdir)
    test_agrees_with_conformance_corpus()
    print("pyreport_test: ok")


if __name__ == "__main__":
    main()
