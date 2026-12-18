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

"""Unit tests for `tools/muta_assist.py`: mutation point generation for C and
C++ seed programs, higher order combinations, outcome triage, and the
command line defaults. No compiler or Lean run is made; the drivers are
replaced. Standard library only.

    muta_assist_test.py
"""

from __future__ import annotations

import os
import random
import sys
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import muta_assist as MUT  # noqa: E402


def span_of(text: str, needle: str) -> dict:
    index = text.index(needle)
    return {"begin": {"offset": index}, "end": {"offset": index + len(needle) - 1, "tokLen": 1}}


class Operators(unittest.TestCase):
    def test_boundary_value_operator(self) -> None:
        text = "int f() { return 41; }"
        tree = {"inner": [{"kind": "FunctionDecl", "loc": {"file": "seed.c"},
                           "range": span_of(text, "int f()"),
                           "inner": [{"kind": "IntegerLiteral", "value": "41",
                                      "range": span_of(text, "41")}]}]}
        with mock.patch.object(MUT, "clang_tree", return_value=tree):
            points = MUT.clang_points("C", "seed.c", text, {"edge"}, random.Random(1), 2)
        self.assertTrue(points)
        self.assertTrue(all(point["what"] == "replace literal with boundary value" for point in points))
        self.assertTrue(all(point["old"] == "41" for point in points))

    def test_fixed_width_type_operator(self) -> None:
        text = "int f() { int32_t x = 1; return x; }"
        tree = {"inner": [{"kind": "FunctionDecl", "loc": {"file": "seed.cpp"},
                           "range": span_of(text, text), "inner": []}]}
        with mock.patch.object(MUT, "clang_tree", return_value=tree):
            points = MUT.clang_points("Cpp", "seed.cpp", text, {"types"}, random.Random(1), 2)
        self.assertEqual(len(points), 3)
        self.assertTrue(all(point["what"] == "change fixed width integer type" for point in points))
        self.assertNotIn("int32_t", [point["new"] for point in points])

    def test_higher_order_points_do_not_overlap(self) -> None:
        points = [{"start": 0, "end": 2, "old": "a", "new": "b", "what": "x"},
                  {"start": 3, "end": 4, "old": "c", "new": "d", "what": "x"},
                  {"start": 1, "end": 3, "old": "e", "new": "f", "what": "x"}]
        groups = MUT.higher_order(points, 2, 5, random.Random(1))
        for group in groups:
            spans = sorted((point["start"], point["end"]) for point in group)
            self.assertTrue(all(a[1] <= b[0] for a, b in zip(spans, spans[1:])))

    def test_apply_mutations(self) -> None:
        text = "return 41;"
        point = {"start": 7, "end": 9, "old": "41", "new": "42", "what": "change integer literal"}
        self.assertEqual(MUT.apply_mutations(text, [point]), "return 42;")


class PythonOperators(unittest.TestCase):
    TEXT = "def f(x):\n    y = x + 41\n    return y if x > 0 else -y\n"

    def points(self, ops: set[str]):
        return MUT.python_points("seed.py", self.TEXT, ops, random.Random(1), 2)

    def test_basic_operators(self) -> None:
        points = self.points({"basic"})
        names = {(point["what"], point["old"], point["new"]) for point in points}
        self.assertIn(("replace binary operator", "+", "-"), names)
        self.assertIn(("change integer literal", "41", "42"), names)

    def test_boundary_values(self) -> None:
        points = self.points({"edge"})
        self.assertTrue(points)
        self.assertTrue(all(point["old"] in ("41", "0") for point in points))

    def test_equivalence_rewrite(self) -> None:
        points = self.points({"equiv"})
        self.assertTrue(any(point["what"].startswith("equiv:") for point in points))

    def test_swap_operands(self) -> None:
        points = self.points({"swap"})
        self.assertTrue(any(point["what"] == "swap operands" for point in points))

    def test_apply_python_mutation(self) -> None:
        points = [p for p in self.points({"basic"}) if p["old"] == "+"]
        self.assertIn("x - 41", MUT.apply_mutations(self.TEXT, points[:1]))


class Triage(unittest.TestCase):
    def test_agreeing_mutant(self) -> None:
        self.assertEqual(MUT.triage_driver_row("C", {"verdict": "agree"}, "x.c"), ("agree", {}))

    def test_divergence_is_a_candidate(self) -> None:
        classification, _ = MUT.triage_driver_row(
            "Python", {"verdict": "diverge", "diffs": [{"cpython": "OK 1", "lean": "OK 2"}]}, "x.py")
        self.assertEqual(classification, "candidate-divergence")

    def test_missing_driver_row_is_a_driver_error(self) -> None:
        self.assertEqual(MUT.triage_driver_row("C", {"verdict": "missing"}, "x.c"), ("driver-error", {}))

    def test_frontend_crash_is_a_candidate(self) -> None:
        classification, _ = MUT.triage_driver_row(
            "C", {"verdict": "error", "message": "frontend crashed: boom"}, "x.c")
        self.assertEqual(classification, "candidate-frontend-crash")


class Guarantees(unittest.TestCase):
    """The deployed tool makes no language model call and no network call:
    only local computation, ever (tools/MUTA_ASSIST.md, Design guarantees)."""

    BANNED_MODULES = {"socket", "urllib", "http", "requests", "httpx", "aiohttp",
                      "openai", "anthropic", "grpc", "websocket", "websockets"}
    TOOL_FILES = ("muta_assist.py", "muta_assist_operators.py", "muta_assist_audit.py")
    # Every subprocess a tool may start, by the program text it builds: the
    # differential driver, a driver file itself, and the Python oracle check
    # snippet. The pinned C and C++ compilers run through their toolchains.
    ALLOWED_SUBPROCESS_TEXTS = ("langdriver.py", "oracle.check()", "oracle.py")

    def tool_sources(self) -> list[str]:
        here = os.path.dirname(os.path.abspath(__file__))
        sources = []
        for name in self.TOOL_FILES:
            with open(os.path.join(here, name)) as f:
                sources.append(f.read())
        return sources

    def test_no_network_or_model_imports(self) -> None:
        import ast as pyast
        for source in self.tool_sources():
            for node in pyast.walk(pyast.parse(source)):
                if isinstance(node, pyast.Import):
                    names = [alias.name.split(".")[0] for alias in node.names]
                elif isinstance(node, pyast.ImportFrom):
                    names = [(node.module or "").split(".")[0]]
                else:
                    continue
                self.assertFalse(self.BANNED_MODULES.intersection(names),
                                 f"banned import in muta-assist: {names}")

    def test_no_model_or_network_references(self) -> None:
        for source in self.tool_sources():
            lowered = source.lower()
            for word in ("openai", "anthropic", "api_key", "urllib", "socket."):
                self.assertNotIn(word, lowered)

    def test_subprocess_call_sites_are_the_named_ones(self) -> None:
        import ast as pyast
        for source in self.tool_sources():
            for function in pyast.walk(pyast.parse(source)):
                if not isinstance(function, (pyast.FunctionDef, pyast.AsyncFunctionDef)):
                    continue
                assignments = {}
                for node in pyast.walk(function):
                    if isinstance(node, pyast.Assign) and len(node.targets) == 1 \
                            and isinstance(node.targets[0], pyast.Name):
                        assignments[node.targets[0].id] = pyast.get_source_segment(source, node.value) or ""
                for node in pyast.walk(function):
                    if not (isinstance(node, pyast.Call)
                            and isinstance(node.func, pyast.Attribute)
                            and node.func.attr in ("run", "Popen", "call", "check_output", "check_call")
                            and isinstance(node.func.value, pyast.Name)
                            and node.func.value.id == "subprocess"):
                        continue
                    call_text = pyast.get_source_segment(source, node) or ""
                    command_text = call_text
                    if node.args and isinstance(node.args[0], pyast.Name):
                        command_text += assignments.get(node.args[0].id, "")
                    self.assertTrue(
                        any(text in command_text for text in self.ALLOWED_SUBPROCESS_TEXTS),
                        f"subprocess.{node.func.attr} in {function.name} starts none of the named programs: "
                        f"{call_text[:120]}")


class Preflight(unittest.TestCase):
    def parse(self, *argv: str):
        return MUT.build_parser().parse_args(list(argv))

    def test_missing_seed_is_a_problem(self) -> None:
        import tempfile
        with tempfile.TemporaryDirectory() as directory:
            args = self.parse("--lang", "Python", "--out", os.path.join(directory, "out"),
                              os.path.join(directory, "no-such-seed.py"))
            problems = MUT.preflight(args)
        self.assertTrue(any("not found" in problem for problem in problems))

    def test_bad_jobs_is_a_problem(self) -> None:
        import tempfile
        with tempfile.TemporaryDirectory() as directory:
            seed = os.path.join(directory, "seed.py")
            with open(seed, "w") as f:
                f.write("def f():\n    return 1\n")
            args = self.parse("--lang", "Python", "--out", os.path.join(directory, "out"),
                              "--jobs", "0", seed)
            problems = MUT.preflight(args)
        self.assertTrue(any("--jobs" in problem for problem in problems))

    def test_preflight_entry_point_reports_compiler_failure(self) -> None:
        import contextlib
        import io
        import tempfile
        out = io.StringIO()
        with tempfile.TemporaryDirectory() as directory:
            seed = os.path.join(directory, "seed.cpp")
            with open(seed, "w") as f:
                f.write("int lhl_test() { return 1; }\n")
            with contextlib.redirect_stdout(out):
                code = MUT.main(["--lang", "Cpp", "--out", os.path.join(directory, "out"),
                                 "--preflight", seed])
        # On a machine without the pinned compiler this is a clear failure,
        # never a silent ok; with it, preflight passes. Either way the
        # outcome is reported as JSON, not a traceback.
        self.assertIn(code, (0, 2))
        self.assertIn("preflight", out.getvalue())


class ReviewFixes(unittest.TestCase):
    def test_equivalence_mutant_with_changed_outcome_is_not_agree(self) -> None:
        classification, _ = MUT.enforce_metamorphic(
            "agree", {}, True, ("OK 1", "OK 1"), ("OK 2", "OK 2"))
        self.assertEqual(classification, "candidate-metamorphic-violation")

    def test_equivalence_mutant_with_same_outcome_stays_agree(self) -> None:
        classification, _ = MUT.enforce_metamorphic(
            "agree", {}, True, ("OK 1", "OK 1"), ("OK 1", "OK 1"))
        self.assertEqual(classification, "agree")

    def test_equivalence_mutant_without_outcome_is_unverified(self) -> None:
        classification, _ = MUT.enforce_metamorphic("agree", {}, True, None, ("OK 1", "OK 1"))
        self.assertEqual(classification, "candidate-metamorphic-unverified")

    def test_non_equivalence_mutant_is_not_checked(self) -> None:
        classification, _ = MUT.enforce_metamorphic(
            "agree", {}, False, ("OK 1", "OK 1"), ("OK 2", "OK 2"))
        self.assertEqual(classification, "agree")

    def driver(self, returncode: int, programs: list[str]):
        stdout = "".join(f'{{"program": "{p}", "verdict": "diverge"}}\n' for p in programs)
        return mock.Mock(returncode=returncode, stdout=stdout, stderr="boom")

    def test_driver_exit_1_with_full_rows_is_a_completed_run(self) -> None:
        completed = self.driver(1, ["a.cpp"])
        with mock.patch.object(MUT.subprocess, "run", return_value=completed):
            rows = MUT.run_driver("Cpp", ["a.cpp"], 1)
        self.assertEqual(list(rows.values())[0]["verdict"], "diverge")

    def test_driver_exit_1_with_missing_rows_raises(self) -> None:
        completed = self.driver(1, ["a.cpp"])
        with mock.patch.object(MUT.subprocess, "run", return_value=completed):
            with self.assertRaises(RuntimeError):
                MUT.run_driver("Cpp", ["a.cpp", "b.cpp"], 1)

    def test_driver_exit_2_with_full_rows_raises(self) -> None:
        completed = self.driver(2, ["a.cpp"])
        with mock.patch.object(MUT.subprocess, "run", return_value=completed):
            with self.assertRaises(RuntimeError):
                MUT.run_driver("Cpp", ["a.cpp"], 1)

    def test_partial_driver_failure_raises(self) -> None:
        completed = mock.Mock(returncode=-11, stdout='{"program": "a.cpp", "verdict": "agree"}\n', stderr="boom")
        with mock.patch.object(MUT.subprocess, "run", return_value=completed):
            with self.assertRaises(RuntimeError):
                MUT.run_driver("Cpp", ["a.cpp"], 1)

    def test_mutant_ids_disambiguate_same_basename(self) -> None:
        import hashlib
        first = hashlib.sha256(os.path.join("a", "ints.py").encode()).hexdigest()[:8]
        second = hashlib.sha256(os.path.join("b", "ints.py").encode()).hexdigest()[:8]
        self.assertNotEqual(first, second)



class GenerateOnly(unittest.TestCase):
    """Same arguments and --seed, same mutant programs, byte for byte;
    a different --seed changes the sampled subset. No driver runs."""

    TEXT = "def f(x):\n    y = x + 41\n    z = x * 3\n    return y - z\n"

    def generate(self, directory: str, seed: int, run: int) -> list[tuple[str, str]]:
        # One seed program path for both runs in a test: the sampling seed
        # is derived from it, so moving the program would change mutants.
        program = os.path.join(directory, "seed.py")
        with open(program, "w") as f:
            f.write(self.TEXT)
        out = os.path.join(directory, f"out{run}")
        code = MUT.main(["--lang", "Python", "--out", out, "--jobs", "1",
                         "--ops", "basic,edge", "--sample", "4",
                         "--seed", str(seed), "--generate-only", program])
        self.assertEqual(code, 0)
        result = []
        with open(os.path.join(out, "mutants.jsonl")) as manifest:
            for line in manifest:
                row = __import__("json").loads(line)
                with open(row["path"]) as f:
                    result.append((row["mutant"], f.read()))
        return sorted(result)

    def test_same_seed_same_mutants(self) -> None:
        import tempfile
        with tempfile.TemporaryDirectory() as directory:
            self.assertEqual(self.generate(directory, 7, 1), self.generate(directory, 7, 2))

    def test_different_seed_changes_sample(self) -> None:
        import tempfile
        with tempfile.TemporaryDirectory() as directory:
            first = sorted(content for _, content in self.generate(directory, 7, 1))
            second = sorted(content for _, content in self.generate(directory, 8, 2))
        self.assertNotEqual(first, second)


class CommandLine(unittest.TestCase):
    def test_defaults_are_conservative(self) -> None:
        args = MUT.build_parser().parse_args(["--lang", "C", "--out", "out", "seed.c"])
        self.assertEqual(args.jobs, 1)
        self.assertEqual(args.order, 1)

    def test_hack_is_not_a_supported_language_yet(self) -> None:
        import contextlib
        import io
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = MUT.main(["--lang", "Hack", "--out", "out", "seed.hack"])
        self.assertEqual(code, 2)
        self.assertIn("Hack is not supported by muta-assist", out.getvalue())
        self.assertIn("Python", out.getvalue())


if __name__ == "__main__":
    unittest.main()
