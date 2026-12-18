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

"""Unit tests of `tools/langdriver.py`'s verdict logic, with Python's hooks and
the frontend, oracle and Lean layers stubbed (no Lean, no results store writes
outside a temporary directory). Run by `ci/check.sh`. Standard library only."""

from __future__ import annotations

import os
import shutil
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
os.environ["LEANSEM_RESULTS"] = tempfile.mkdtemp(prefix="langdriver-test-")
sys.path.insert(0, HERE)
import langdriver  # noqa: E402


def program(text: str) -> str:
    fd, p = tempfile.mkstemp(suffix=".py")
    with os.fdopen(fd, "w") as f:
        f.write(text)
    return p


TWO = "def f():\n    return 1\n\n# lhl-case: f []\n# lhl-case: g []\n"


class Stubbed(unittest.TestCase):
    def setUp(self) -> None:
        self.d = langdriver.Driver("Python")
        self.lean: list[str] = []
        self.oracle_calls: list[int] = []
        self.d.translate = lambda p: {"rc": 0, "stdout": "", "stderr": ""}  # type: ignore[method-assign]
        self.d.lean_text = lambda t, cases: ""  # type: ignore[method-assign]
        self._run_lean = langdriver.run_lean
        langdriver.run_lean = lambda text: self.lean

    def tearDown(self) -> None:
        langdriver.run_lean = self._run_lean

    def oracle(self, fn) -> None:
        def run(path, cases):
            self.oracle_calls.append(len(cases))
            return fn(cases)
        self.d.run_oracle = run  # type: ignore[method-assign]

    # core_case_count: one outcome line per case on each side, else `error`.
    def test_short_output_is_error(self) -> None:
        self.oracle(lambda cases: ["OK 1"])
        self.lean = ["OK 1"]
        self.assertEqual(self.d.one(program(TWO))["verdict"], "error")

    def test_long_output_is_error(self) -> None:
        self.oracle(lambda cases: ["OK 1", "OK 1", "OK 1"])
        self.lean = ["OK 1", "OK 1", "EXC TypeError"]
        self.assertEqual(self.d.one(program(TWO))["verdict"], "error")

    def test_empty_output_is_error(self) -> None:
        self.oracle(lambda cases: [])
        self.lean = []
        self.assertEqual(self.d.one(program(TWO))["verdict"], "error")

    def test_lean_short_is_error(self) -> None:
        self.oracle(lambda cases: ["OK 1", "OK 1"])
        self.lean = ["OK 1"]
        self.assertEqual(self.d.one(program(TWO))["verdict"], "error")

    def test_equal_counts_compare(self) -> None:
        self.oracle(lambda cases: ["OK 1", "OK 2"])
        self.lean = ["OK 1", "OK 3"]
        self.assertEqual(self.d.one(program(TWO))["verdict"], "diverge")
        self.lean = ["OK 1", "OK 2"]
        self.assertEqual(self.d.one(program(TWO))["verdict"], "agree")

    # core_oracle_discard: a whole-program timeout reruns each case alone.
    def test_whole_timeout_reruns_cases(self) -> None:
        # g is slow (times out even alone); f really diverges.
        self.oracle(lambda cases: None if len(cases) > 1 or cases[0][0] == "g" else ["OK 1"])
        self.lean = ["OK 2", "FUEL"]
        r = self.d.one(program(TWO))
        self.assertEqual(r["verdict"], "diverge")
        self.assertEqual(r["diffs"], [{"case": ("f", []), "cpython": "OK 1", "lean": "OK 2"}])
        self.assertEqual(self.oracle_calls, [2, 1, 1])

    def test_whole_timeout_then_agree_and_drop(self) -> None:
        self.oracle(lambda cases: None if len(cases) > 1 or cases[0][0] == "g" else ["OK 1"])
        self.lean = ["OK 1", "FUEL"]   # FUEL against TIMEOUT: undecided, dropped
        r = self.d.one(program(TWO))
        self.assertEqual((r["verdict"], r["cases"], r["discarded_cases"]), ("agree", 1, 1))

    def test_timeout_against_a_value_diverges(self) -> None:
        self.oracle(lambda cases: None if len(cases) > 1 or cases[0][0] == "g" else ["OK 1"])
        self.lean = ["OK 1", "OK 5"]   # TIMEOUT against a value: never dropped
        self.assertEqual(self.d.one(program(TWO))["verdict"], "diverge")

    # An oracle line with a note (`hooks.split_outcome`, C's `EXC ub [modes]`):
    # only the compared part is compared; the note stays visible.
    def with_split(self) -> None:
        def split(line: str):
            head, _, note = line.partition(" [")
            return (head, note[:-1]) if note else (line, None)
        self.d.h.split_outcome = split  # type: ignore[attr-defined]
        self.addCleanup(delattr, self.d.h, "split_outcome")

    def test_note_kept_on_agree(self) -> None:
        self.with_split()
        self.oracle(lambda cases: ["EXC ub [O0=CRASH SIGFPE|O2=OK 5|san=EXC ub]", "OK 1"])
        self.lean = ["EXC ub", "OK 1"]
        r = self.d.one(program(TWO))
        self.assertEqual(r["verdict"], "agree")
        self.assertEqual(r["oracle_notes"], [{"case": ("f", []), "note": "O0=CRASH SIGFPE|O2=OK 5|san=EXC ub"}])

    def test_note_shown_whole_on_diverge(self) -> None:
        self.with_split()
        self.oracle(lambda cases: ["EXC ub [O0=OK 5|O2=OK 5|san=EXC ub]", "OK 1"])
        self.lean = ["OK 5", "OK 1"]
        r = self.d.one(program(TWO))
        self.assertEqual(r["verdict"], "diverge")
        self.assertEqual(r["diffs"], [{"case": ("f", []), "cpython": "EXC ub [O0=OK 5|O2=OK 5|san=EXC ub]",
                                       "lean": "OK 5"}])

    def test_no_split_compares_whole_line(self) -> None:
        self.oracle(lambda cases: ["EXC ub [x]", "OK 1"])
        self.lean = ["EXC ub", "OK 1"]
        self.assertEqual(self.d.one(program(TWO))["verdict"], "diverge")


class Frontend(unittest.TestCase):
    # core_frontend_crash: only exit 3 is a rejection.
    def crash(self, src: str) -> dict:
        d = langdriver.Driver("Python")
        d.translate = lambda p: {"rc": 1, "stdout": "", "stderr": "SyntaxError: invalid syntax"}  # type: ignore[method-assign]
        return d.one(program(src))

    def test_crash_on_rejection_program_is_error(self) -> None:
        self.assertEqual(self.crash("# expect-reject: SyntaxError\nx = (\n")["verdict"], "error")

    def test_crash_on_accepted_program_is_error(self) -> None:
        self.assertEqual(self.crash(TWO)["verdict"], "error")

    def test_rejection_still_rejection(self) -> None:
        d = langdriver.Driver("Python")
        d.translate = lambda p: {"rc": 3, "stdout": "", "stderr": "REJECT SyntaxError"}  # type: ignore[method-assign]
        self.assertEqual(d.one(program("# expect-reject: SyntaxError\nx = (\n"))["verdict"], "reject-ok")
        self.assertEqual(d.one(program(TWO))["verdict"], "unexpected-reject")

    # The reason is matched word-bounded in the one REJECT line.
    def reject(self, stderr: str, src: str = "# expect-reject: in\nx = 1 in y\n") -> str:
        d = langdriver.Driver("Python")
        d.translate = lambda p: {"rc": 3, "stdout": "", "stderr": stderr}  # type: ignore[method-assign]
        return d.one(program(src))["verdict"]

    def test_reason_word_bounded(self) -> None:
        self.assertEqual(self.reject("REJECT line 1: in (In)"), "reject-ok")
        self.assertEqual(self.reject("REJECT line 1: internal error KeyError"), "reject-wrong")
        self.assertEqual(self.reject("warning: in\nREJECT line 1: something else"), "reject-wrong")
        self.assertEqual(self.reject("line 1: in (In)"), "reject-wrong")

    # core_emitter_stale: the shared emitter is part of every frontend key.
    def test_emitter_in_frontend_key(self) -> None:
        tmp = tempfile.mkdtemp()
        try:
            for rel in ("Languages/Python/Frontend/py2lhl.py", "Languages/Python/oracle.toml",
                        "Core/Frontend/lean_module.py"):
                os.makedirs(os.path.dirname(os.path.join(tmp, rel)), exist_ok=True)
                shutil.copy(os.path.join(ROOT, rel), os.path.join(tmp, rel))
            fe = os.path.join(tmp, "Languages/Python/Frontend/py2lhl.py")
            before = langdriver.Driver("Python", fe).fid
            with open(os.path.join(tmp, "Core/Frontend/lean_module.py"), "a") as f:
                f.write("\n# edited\n")
            langdriver.results.file_hash.cache_clear()
            after = langdriver.Driver("Python", fe).fid
            self.assertNotEqual(before, after)
        finally:
            shutil.rmtree(tmp)


if __name__ == "__main__":
    unittest.main()
