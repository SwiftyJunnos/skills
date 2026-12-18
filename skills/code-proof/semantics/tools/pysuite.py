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

"""Run the trusted suite (CPython `Lib/test` at the pinned tag,
`corpora/manifest.toml` `[cpython]`) against the Python slice.

    pysuite.py [--corpus DIR] [--run-oracle]

Two layers:

1. `--run-oracle`: each selected test module runs whole under the pinned
   interpreter (`python3 -m test MODULE`), so the oracle is shown to pass its own
   implementers' suite for the selected parts.
2. Extraction: every closed assertion in the selected modules whose expressions
   the frontend accepts becomes a zero-argument slice function, run by
   `langdriver.run_programs` (Python's hooks) under the oracle and the Lean
   interpreter:
     - `self.assertEqual(a, b)` / `assertNotEqual` / `assertIs(a, b)` -> `return (a, b)`
     - `self.assertTrue(e)` / `assertFalse(e)` -> `return e`
     - `self.assertRaises(E, f, *args)` for a builtin `f` of the slice ->
       `return f(*args)` (expected to raise `E` in both)
   An expression with any free name (other than a slice builtin) is not closed
   and is skipped; anything the frontend rejects is counted as `rejected`.
Prints the verdict lines and a summary; exit 1 on a divergence.
"""

from __future__ import annotations

import argparse
import ast
import json
import os
import subprocess
import sys
import shutil
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(REPO, "Languages", "Python", "Frontend"))
sys.path.insert(0, HERE)
import langdriver  # noqa: E402
import py2lhl  # noqa: E402
import results  # noqa: E402

PIN_PY = os.environ.get("LEANSEM_PYTHON", "python3")
# The selected modules: the tests of the slice's types, builtins, grammar and exceptions.
# WHOLE: the modules run whole under the oracle (list_tests and seq_tests are imported by others).
MODULES = ["test_list", "list_tests", "seq_tests", "test_slice", "test_int",
           "test_builtin", "test_grammar", "test_exceptions", "test_tuple",
           "test_bool"]
WHOLE = ["test_list", "test_slice", "test_int", "test_builtin", "test_grammar",
         "test_exceptions", "test_tuple", "test_bool"]


def closed(e: ast.expr) -> bool:
    for n in ast.walk(e):
        if isinstance(n, ast.Name) and n.id not in py2lhl.BUILTINS:
            return False
    return True


def extract(path: str) -> list[tuple[int, str]]:
    tree = ast.parse(open(path).read())
    out = []
    for n in ast.walk(tree):
        if not (isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                and isinstance(n.func.value, ast.Name) and n.func.value.id == "self"):
            continue
        m, args = n.func.attr, n.args
        body = None
        if m in ("assertEqual", "assertNotEqual", "assertIs", "assertIsNot") and len(args) >= 2:
            if closed(args[0]) and closed(args[1]):
                body = f"({ast.unparse(args[0])}, {ast.unparse(args[1])})"
        elif m in ("assertTrue", "assertFalse") and len(args) >= 1 and closed(args[0]):
            body = ast.unparse(args[0])
        elif m == "assertRaises" and len(args) >= 2 and isinstance(args[1], ast.Name) \
                and args[1].id in py2lhl.BUILTINS and all(closed(a) for a in args[2:]):
            body = f"{args[1].id}({', '.join(ast.unparse(a) for a in args[2:])})"
        if body is not None:
            out.append((n.lineno, body))
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--corpus", default=os.path.join(
        os.environ.get("LEANSEM_CORPORA", os.path.join(REPO, "corpora", "fetched")), "cpython"))
    ap.add_argument("--run-oracle", action="store_true")
    ap.add_argument("--jobs", type=int, default=1)
    a = ap.parse_args()
    lib = os.path.join(a.corpus, "Lib", "test")
    if not os.path.isdir(lib):
        sys.exit(f"pysuite.py: no corpus at {lib} (corpora/manifest.toml, cpython)")
    if a.run_oracle:
        # Keyed by the selected modules' sources and the interpreter: the suite's own
        # verdict on its implementation does not change unless one of them does.
        who = subprocess.run([PIN_PY, "-c", "import sys; print(sys.version); print(sys._git)"],
                             capture_output=True, text=True, check=True).stdout
        # Every file of the fetched Lib/test (the modules import list_tests, seq_tests
        # and test/support/*), the corpus pin and the oracle pin.
        tree = sorted(
            (os.path.relpath(os.path.join(dp, f), lib), results.file_hash(os.path.join(dp, f)))
            for dp, _, fs in os.walk(lib) for f in fs if f.endswith(".py"))
        k = results.key("pysuite-oracle", who, WHOLE, tree,
                        results.file_hash(os.path.join(REPO, "corpora", "manifest.toml")),
                        results.file_hash(os.path.join(REPO, "Languages", "Python", "oracle.toml")))
        hit = results.get("oracle", k)
    if a.run_oracle and hit is not None:
        print(json.dumps(hit))
    elif a.run_oracle:
        # The fetched, pinned suite (not the installation's copy): run from the
        # corpus's Lib/, so `test` is the fetched package.
        r = subprocess.run([PIN_PY, "-m", "test", "-q", *WHOLE], capture_output=True, text=True,
                           timeout=1800,
                           cwd=os.path.join(a.corpus, "Lib"),
                           env={**os.environ, "PYTHONHASHSEED": "0",
                                "PYTHONPATH": os.path.join(a.corpus, "Lib")})
        res = {"layer": "oracle-runs-suite", "modules": WHOLE, "suite": a.corpus,
               "ok": r.returncode == 0, "tail": r.stdout.strip().splitlines()[-3:]}
        print(json.dumps(res))
        if r.returncode != 0:
            sys.exit(1)
        results.put("oracle", k, res)
    stats = {"extracted": 0, "accepted": 0, "rejected": 0}
    progs = []
    tmp = tempfile.mkdtemp(prefix="pysuite-")
    for mod in MODULES:
        p = os.path.join(lib, mod + ".py")
        if not os.path.exists(p):
            continue
        funcs = []
        for line, body in extract(p):
            stats["extracted"] += 1
            src = f"def case():\n    return {body}\n"
            try:
                py2lhl.Translator(ast.parse(src)).run(None)
            except (py2lhl.Reject, SyntaxError):
                stats["rejected"] += 1
                continue
            stats["accepted"] += 1
            funcs.append(f"def case_{line}():\n    return {body}\n\n# lhl-case: case_{line} []\n")
        if funcs:
            out = os.path.join(tmp, f"{mod}.py")
            open(out, "w").write(f'"""Closed assertions of Lib/test/{mod}.py at the pinned tag."""\n\n\n'
                                 + "\n\n".join(funcs))
            progs.append(out)
    print(json.dumps({"layer": "extraction", **stats}), flush=True)
    rows = langdriver.run_programs(progs, "Python", a.jobs)
    shutil.rmtree(tmp, ignore_errors=True)
    for r in rows:
        print(json.dumps(r), flush=True)
    sys.exit(1 if any(r["verdict"] in langdriver.FAILING for r in rows) else 0)


if __name__ == "__main__":
    main()
