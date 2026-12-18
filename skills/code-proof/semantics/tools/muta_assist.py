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

"""muta-assist: mutation testing of the translation from a source language to
the Lean model, by mutating seed programs.

    muta_assist.py --lang {Cpp,C,Python} --out DIR [options] PROGRAM ...

A seed program is a program whose translation agrees with the reference
compiler. A mutant program is a seed changed at one or more mutation points
by mutation operators. Each mutant program runs through the language's
differential driver, which compares the reference compiler's outcome with
the Lean interpreter's outcome on the translated mutant. A mutant whose
two outcomes disagree is a candidate for human triage: it may show a
translation bug, a Lean semantics divergence, or behaviour the reference
leaves undefined.

Mutation operators (--ops, a comma list; default `ctypes,types,edge`):

  basic   one binary, overloaded or unary operator, integer or Boolean
          literal, or conditional changed (tools/muta_assist_operators.py)
  edge    an integer literal replaced by a boundary value
  types   a fixed width integer type replaced by another
  ctypes  a builtin scalar type replaced by another
  equiv   a meaning preserving rewrite: the metamorphic operators. The
          metamorphic relation is that the reference outcome and the Lean
          outcome must both be unchanged by the rewrite
  swap    the operands of a non-commutative operator swapped
  delete  an expression statement deleted

--order K above 1 combines K non-overlapping mutation points in one mutant
program, --combos of them per seed. --sample N keeps at most N mutant
programs per seed.

Results are written to DIR/results.jsonl, one row per mutant program, with
the mutant programs under DIR/progs. Rows whose class begins candidate-
need a human. This is a testing tool, not a proof, not a security sandbox
and not a release gate: it compiles and executes the programs it is given,
so give it only programs you trust. The repository is not modified.
Standard library only.
"""

from __future__ import annotations

import argparse
import ast as pyast
import collections
import hashlib
import json
import os
import random
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
sys.path[:0] = [HERE]
import muta_assist_operators as MO  # noqa: E402

EXT = {"Cpp": ".cpp", "C": ".c", "Python": ".py"}
EDGE_PY = ["0", "1", "-1", "255", "256", "2147483647", "2147483648", "4294967296",
           "9223372036854775807", "9223372036854775808", "10**30", "-(10**30)"]
PY_OPS = {pyast.Add: "+", pyast.Sub: "-", pyast.Mult: "*", pyast.FloorDiv: "//", pyast.Mod: "%",
          pyast.Lt: "<", pyast.LtE: "<=", pyast.Gt: ">", pyast.GtE: ">=", pyast.Eq: "==",
          pyast.NotEq: "!=", pyast.BitAnd: "&", pyast.BitOr: "|", pyast.BitXor: "^",
          pyast.LShift: "<<", pyast.RShift: ">>"}
EDGE_C = ["0", "1", "2", "127", "128", "255", "256", "32767", "32768", "65535", "65536",
          "2147483647", "2147483648", "4294967295", "4294967296", "9223372036854775807"]
FIXED = ["int8_t", "uint8_t", "int16_t", "uint16_t", "int32_t", "uint32_t", "int64_t", "uint64_t"]
BUILTIN = re.compile(r"\b(unsigned char|signed char|unsigned short|unsigned long|unsigned int"
                     r"|long long|unsigned|short|long|char|int|_Bool|bool)\b")
NONCOMMUTATIVE = {"-", "/", "%", "<<", ">>", "<", "<=", ">", ">="}
NEGATED = {"<": ">=", "<=": ">", ">": "<=", ">=": "<", "==": "!=", "!=": "=="}
DELETABLE = {"CallExpr", "CXXMemberCallExpr", "CXXOperatorCallExpr", "CompoundAssignOperator", "UnaryOperator"}
OPERATORS = ("basic", "edge", "types", "ctypes", "equiv", "swap", "delete")


def make_point(text: str, start: int, end: int, replacement: str, operator: str) -> dict:
    return {"start": start, "end": end, "old": text[start:end], "new": replacement, "what": operator}


def clang_tree(lang: str, source_path: str) -> dict:
    if lang == "Cpp":
        return MO.clang_ast(source_path)
    sys.path.insert(0, os.path.join(REPO, "Languages", "C", "Frontend"))
    import toolchain

    result = toolchain.ast_json(source_path)
    if result.returncode:
        raise RuntimeError(result.stderr[-300:])
    return json.loads(result.stdout)


def clang_points(lang: str, source_path: str, text: str, ops: set[str], rng: random.Random, edge_k: int) -> list[dict]:
    tree = clang_tree(lang, source_path)
    points = MO.mutation_points(tree, source_path, text) if "basic" in ops else []
    functions = MO.own_functions(tree, source_path)

    def child_spans(node: dict) -> list:
        return [MO.source_span(child.get("range", {})) for child in node.get("inner", [])]

    def equivalent_points(node: dict, kind: str, span: tuple, spans: list) -> None:
        if kind == "CompoundAssignOperator" and len(spans) == 2 and all(spans):
            if node["inner"][0].get("kind") == "DeclRefExpr":
                lhs, rhs = text[spans[0][0]:spans[0][1]], text[spans[1][0]:spans[1][1]]
                operator = node["opcode"][:-1]
                points.append(make_point(text, *span, f"{lhs} = {lhs} {operator} ({rhs})",
                                         "equiv: expand compound assignment"))
        elif kind == "BinaryOperator" and node.get("opcode") in NEGATED and len(spans) == 2 and all(spans):
            a, b = spans
            if text[a[1]:b[0]].strip() == node["opcode"]:
                points.append(make_point(text, *span,
                                         f"!({text[a[0]:a[1]]} {NEGATED[node['opcode']]} {text[b[0]:b[1]]})",
                                         "equiv: negate comparison twice"))
        elif kind == "ConditionalOperator" and len(spans) == 3 and all(spans):
            condition, then, otherwise = (text[s[0]:s[1]] for s in spans)
            points.append(make_point(text, *span, f"!({condition}) ? {otherwise} : {then}",
                                     "equiv: invert conditional"))
        elif kind == "IfStmt" and node.get("hasElse") and len(spans) == 3 and all(spans):
            if node["inner"][2].get("kind") != "IfStmt":
                condition, then, otherwise = (text[s[0]:s[1]] for s in spans)
                if then.startswith("{") and otherwise.startswith("{"):
                    points.append(make_point(text, *span, f"if (!({condition})) {otherwise} else {then}",
                                             "equiv: invert if"))

    def walk(node: dict, parent: str | None) -> None:
        kind, span = node.get("kind"), MO.source_span(node.get("range", {}))
        if span:
            literal = text[span[0]:span[1]]
            if "edge" in ops and kind == "IntegerLiteral" and literal.isdigit():
                values = [value for value in EDGE_C if value != literal]
                points.extend(make_point(text, *span, value, "replace literal with boundary value")
                              for value in rng.sample(values, min(edge_k, len(values))))
            spans = child_spans(node)
            if "swap" in ops and kind == "BinaryOperator" and node.get("opcode") in NONCOMMUTATIVE and len(spans) == 2:
                a, b = spans
                if a and b and a[1] <= b[0]:
                    points.append(make_point(text, a[0], b[1],
                                             text[b[0]:b[1]] + text[a[1]:b[0]] + text[a[0]:a[1]],
                                             "swap operands"))
            if "delete" in ops and parent == "CompoundStmt" and (
                    kind in DELETABLE or (kind == "BinaryOperator" and node.get("opcode") == "=")):
                semicolon = text.find(";", span[1])
                if semicolon != -1 and not text[span[1]:semicolon].strip():
                    points.append(make_point(text, span[0], semicolon + 1, ";", "delete statement"))
            if "equiv" in ops:
                equivalent_points(node, kind, span, spans)
        for child in node.get("inner", []):
            walk(child, kind)

    for function in functions:
        walk(function, None)
    for function in functions:
        span = MO.source_span(function.get("range", {}))
        if not span:
            continue
        body = text[span[0]:span[1]]
        if "types" in ops:
            for match in re.finditer(r"\b(u?int(?:8|16|32|64)_t)\b", body):
                start = span[0] + match.start()
                for replacement in rng.sample([t for t in FIXED if t != match.group(1)], 3):
                    points.append(make_point(text, start, start + len(match.group(1)), replacement,
                                             "change fixed width integer type"))
        if "ctypes" in ops:
            boolean = "_Bool" if lang == "C" else "bool"
            alternatives = ["unsigned char", "signed char", "unsigned short", "unsigned long",
                            "long long", "unsigned", "short", "long", "char", "int"]
            for match in BUILTIN.finditer(body):
                start = span[0] + match.start()
                picks = rng.sample([t for t in alternatives if t != match.group(1)], 2)
                if match.group(1) not in ("bool", "_Bool"):
                    picks.append(boolean)
                for replacement in picks:
                    points.append(make_point(text, start, start + len(match.group(1)), replacement,
                                             "change builtin scalar type"))
    return points


def python_points(source_path: str, text: str, ops: set[str], rng: random.Random, edge_k: int) -> list[dict]:
    """Mutation points in a Python seed program, from its abstract syntax
    tree. Byte offsets: the text is read as Latin-1, the tree wants the
    real encoding."""
    starts = [0]
    for line in text.splitlines(keepends=True):
        starts.append(starts[-1] + len(line))

    def span_of(node: pyast.AST) -> tuple[int, int]:
        return (starts[node.lineno - 1] + node.col_offset,
                starts[node.end_lineno - 1] + node.end_col_offset)

    replacements = {**MO.OPERATOR_REPLACEMENTS, "//": ["*"], "and": ["or"], "or": ["and"]}
    points: list[dict] = []

    def between(left_end: int, right_start: int, token: str, operator: str) -> None:
        gap = text[left_end:right_start]
        index = gap.find(token)
        if index >= 0 and gap.strip() == token:
            points.extend(make_point(text, left_end + index, left_end + index + len(token), new, operator)
                          for new in replacements.get(token, []))

    tree = pyast.parse(text.encode("latin-1").decode("utf-8"))
    for function in [node for node in tree.body if isinstance(node, pyast.FunctionDef)]:
        for node in pyast.walk(function):
            if "basic" in ops:
                if isinstance(node, pyast.BinOp) and type(node.op) in PY_OPS:
                    between(span_of(node.left)[1], span_of(node.right)[0], PY_OPS[type(node.op)],
                            "replace binary operator")
                elif isinstance(node, pyast.Compare):
                    operands = [node.left, *node.comparators]
                    for operator_node, left, right in zip(node.ops, operands, operands[1:]):
                        if type(operator_node) in PY_OPS:
                            between(span_of(left)[1], span_of(right)[0], PY_OPS[type(operator_node)],
                                    "replace comparison operator")
                elif isinstance(node, pyast.BoolOp):
                    token = "and" if isinstance(node.op, pyast.And) else "or"
                    for left, right in zip(node.values, node.values[1:]):
                        between(span_of(left)[1], span_of(right)[0], token, "replace Boolean operator")
                elif isinstance(node, pyast.UnaryOp) and isinstance(node.op, (pyast.Not, pyast.USub)):
                    start, operand_start = span_of(node)[0], span_of(node.operand)[0]
                    if text[start:operand_start].strip() in ("not", "-"):
                        points.append(make_point(text, start, operand_start, "", "drop unary operator"))
                elif isinstance(node, pyast.Constant) and type(node.value) is int and text[slice(*span_of(node))].isdigit():
                    points.extend(make_point(text, *span_of(node), new, "change integer literal")
                                  for new in (str(node.value + 1), "0" if node.value else "1"))
                elif isinstance(node, pyast.Constant) and type(node.value) is bool:
                    points.append(make_point(text, *span_of(node), "False" if node.value else "True",
                                             "change Boolean literal"))
            if "edge" in ops and isinstance(node, pyast.Constant) and type(node.value) is int:
                start, end = span_of(node)
                if text[start:end].isdigit():
                    values = [value for value in EDGE_PY if value != text[start:end]]
                    points.extend(make_point(text, start, end, value if value.isdigit() else f"({value})",
                                             "replace literal with boundary value")
                                  for value in rng.sample(values, min(edge_k, len(values))))
            if "swap" in ops:
                pair = None
                if isinstance(node, pyast.BinOp) and isinstance(node.op, (pyast.Sub, pyast.FloorDiv, pyast.Mod,
                                                                          pyast.LShift, pyast.RShift, pyast.Pow)):
                    pair = node.left, node.right
                elif isinstance(node, pyast.Compare) and len(node.ops) == 1 and isinstance(
                        node.ops[0], (pyast.Lt, pyast.LtE, pyast.Gt, pyast.GtE)):
                    pair = node.left, node.comparators[0]
                if pair:
                    a, b = span_of(pair[0]), span_of(pair[1])
                    points.append(make_point(text, a[0], b[1],
                                             text[b[0]:b[1]] + text[a[1]:b[0]] + text[a[0]:a[1]],
                                             "swap operands"))
            if "equiv" in ops:
                if isinstance(node, pyast.AugAssign) and isinstance(node.target, pyast.Name):
                    token = {pyast.Add: "+", pyast.Sub: "-", pyast.Mult: "*", pyast.FloorDiv: "//",
                             pyast.Mod: "%"}.get(type(node.op))
                    if token:
                        value = text[slice(*span_of(node.value))]
                        points.append(make_point(text, *span_of(node),
                                                 f"{node.target.id} = {node.target.id} {token} ({value})",
                                                 "equiv: expand augmented assignment"))
                elif isinstance(node, pyast.Compare) and len(node.ops) == 1:
                    negated = {pyast.Lt: ">=", pyast.LtE: ">", pyast.Gt: "<=", pyast.GtE: "<",
                               pyast.Eq: "!=", pyast.NotEq: "=="}.get(type(node.ops[0]))
                    if negated:
                        left = text[slice(*span_of(node.left))]
                        right = text[slice(*span_of(node.comparators[0]))]
                        points.append(make_point(text, *span_of(node), f"(not ({left} {negated} {right}))",
                                                 "equiv: negate comparison twice"))
                elif isinstance(node, pyast.IfExp):
                    body = text[slice(*span_of(node.body))]
                    test = text[slice(*span_of(node.test))]
                    otherwise = text[slice(*span_of(node.orelse))]
                    points.append(make_point(text, *span_of(node), f"({otherwise} if not ({test}) else {body})",
                                             "equiv: invert conditional"))
            if "delete" in ops and isinstance(getattr(node, "body", None), list) and len(node.body) > 1:
                for statement in node.body:
                    if isinstance(statement, (pyast.Assign, pyast.AugAssign, pyast.Expr)) \
                            and statement.lineno == statement.end_lineno:
                        points.append(make_point(text, *span_of(statement), "pass", "delete statement"))
    return points


def mutation_points_for(lang: str, source_path: str, text: str, ops: set[str],
                        rng: random.Random, edge_k: int) -> list[dict]:
    if lang == "Python":
        return python_points(source_path, text, ops, rng, edge_k)
    return clang_points(lang, source_path, text, ops, rng, edge_k)


def apply_mutations(text: str, points: list[dict]) -> str:
    return MO.apply_mutations(text, points)


def higher_order(points: list[dict], order: int, combos: int, rng: random.Random) -> list[list[dict]]:
    groups: list[list[dict]] = []
    for _ in range(combos * 5):
        if len(groups) >= combos or len(points) < order:
            break
        pick = rng.sample(points, order)
        spans = sorted((point["start"], point["end"]) for point in pick)
        if all(a[1] <= b[0] for a, b in zip(spans, spans[1:])):
            groups.append(pick)
    return groups


def run_driver(lang: str, files: list[str], jobs: int) -> dict[str, dict]:
    cmd = [sys.executable, os.path.join(HERE, "langdriver.py"), "--lang", lang, "--jobs", str(jobs), *files]
    completed = subprocess.run(cmd, capture_output=True, text=True, timeout=6 * 3600, cwd=REPO)
    rows = {}
    for line in completed.stdout.splitlines():
        if line.startswith("{"):
            row = json.loads(line)
            rows[os.path.abspath(os.path.join(REPO, row["program"]))] = row
    # Exit 1 is the drivers' designed signal for a completed run containing
    # a divergence, an error row or a missed undefined behaviour report:
    # that is the tool's purpose, not a failure, and its rows are triaged.
    # Any other non-zero exit is a crash, and a requested file missing from
    # the rows is the signature of a crash part way through a batch: both
    # raise, so an incomplete campaign is never reported as success.
    if completed.returncode not in (0, 1):
        raise RuntimeError(f"driver failed for {lang} (exit {completed.returncode}): "
                           f"{completed.stderr[-500:] or completed.stdout[-500:]}")
    missing = [path for path in files if os.path.abspath(path) not in rows]
    if missing:
        raise RuntimeError(f"driver failed for {lang} (exit {completed.returncode}): "
                           f"no row for {len(missing)} of {len(files)} programs, "
                           f"first: {missing[0]}")
    return rows


def langdriver_outcomes(lang: str, path: str) -> tuple | None:
    """The (reference, Lean) outcome lines of an agreeing program, from the
    language driver's own cached layers. Used only to check the metamorphic
    relation of equivalence mutants, whose rows carry no outcomes."""
    try:
        import langdriver

        driver = langdriver.Driver(lang)
        with open(path) as f:
            source = f.read()
        translation = driver.translate(path)
        if translation["rc"] != 0:
            return None
        cases = driver.cases_of(source)
        reference = driver.run_oracle(path, cases)
        lean = langdriver.run_lean(driver.lean_text(translation["stdout"], cases))
        if reference is None:
            return None
        return reference, lean
    except Exception:  # noqa: BLE001
        return None


def enforce_metamorphic(classification: str, extra: dict, equiv_only: bool,
                        seed_outcome: object, mutant_outcome: object) -> tuple[str, dict]:
    """An equivalence mutant may be reported as agreeing only if neither
    outcome changed from its seed program, on the executions run. A change
    on both sides is not a divergence and not an equivalent mutant: the
    rewrite's claimed relation is violated, and a human must decide whether
    the operator's assumption or something else is at fault. An outcome
    that cannot be checked is never claimed as equivalence."""
    if not equiv_only or classification != "agree":
        return classification, extra
    if seed_outcome is None or mutant_outcome is None:
        return "candidate-metamorphic-unverified", {"why": "equivalence outcome could not be checked"}
    if seed_outcome != mutant_outcome:
        return "candidate-metamorphic-violation", {
            "seed_outcome": str(seed_outcome)[:300], "mutant_outcome": str(mutant_outcome)[:300]}
    return classification, extra


def triage_driver_row(lang: str, row: dict, path: str) -> tuple[str, dict]:
    verdict = row.get("verdict")
    if verdict == "agree":
        return "agree", {}
    if verdict in ("unexpected-reject", "rejected"):
        return "outside-slice", {}
    if verdict == "discarded":
        return "undecided", {}
    if verdict == "diverge":
        real = []
        for diff in row.get("diffs", []):
            reference = str(next((diff[key] for key in ("oracle", "clang", "cpython") if key in diff), ""))
            if str(diff.get("lean", "")) in ("FUEL", "RESOURCE") and ("TIMEOUT" in reference or "MemoryError" in reference):
                continue
            real.append(diff)
        if not real:
            return "undecided", {}
        if any(str(diff.get("lean", "")).startswith(("STUCK", "ABRUPT")) for diff in real):
            return "candidate-stuck", {"diffs": real[:3]}
        return "candidate-divergence", {"diffs": real[:3]}
    if verdict == "error":
        message = str(row.get("message", ""))
        if message.startswith("frontend crashed"):
            return "candidate-frontend-crash", {"message": message[-600:]}
        if message.startswith("lean-timeout"):
            return "lean-timeout", {}
        return "error-other", {"message": message[:400]}
    if verdict == "missing":
        return "driver-error", {}
    return f"other-{verdict}", {}


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Mutation testing of a source to Lean translation: mutate seed programs "
                    "and compare the reference compiler with the Lean interpreter on each mutant program. "
                    "Memory use grows with --jobs: each Lean run may take several gigabytes, "
                    "so the default is one job.")
    parser.add_argument("--lang", required=True, choices=sorted(EXT))
    parser.add_argument("--out", required=True, help="output directory for mutant programs and results.jsonl")
    parser.add_argument("--ops", default="ctypes,types,edge",
                        help=f"comma list of mutation operators, from {','.join(OPERATORS)}")
    parser.add_argument("--order", type=int, default=1, help="mutation points combined in one mutant program")
    parser.add_argument("--combos", type=int, default=30, help="higher order mutant programs per seed")
    parser.add_argument("--sample", type=int, default=0, help="at most this many mutant programs per seed (0: all)")
    parser.add_argument("--edge-k", type=int, default=4, help="boundary values tried per integer literal")
    parser.add_argument("--seed", type=int, default=1, help="seed for mutant selection")
    parser.add_argument("--jobs", type=int, default=1, help="parallel driver jobs; each may use several gigabytes")
    parser.add_argument("--batch", type=int, default=300, help="mutant programs per driver run")
    parser.add_argument("--preflight", action="store_true",
                        help="check assets, tools, platform and output directory, then stop")
    parser.add_argument("--generate-only", action="store_true",
                        help="write mutant programs and mutants.jsonl, then stop: no differential "
                             "driver, no oracle execution and no Lean run, and no seed agreement "
                             "check; C and C++ still invoke clang once to read the tree")
    parser.add_argument("programs", nargs="+", help="seed programs")
    return parser


UNSUPPORTED_LANGUAGES = {
    "Hack": "Hack is not supported by muta-assist in this release: no publicly "
            "obtainable Hack toolchain is pinned and conformance tested for "
            "mutation testing here. Use C, Cpp or Python.",
}


def unsupported_language(argv: list[str] | None) -> str | None:
    tokens = list(sys.argv[1:] if argv is None else argv)
    for index, token in enumerate(tokens):
        value = None
        if token == "--lang" and index + 1 < len(tokens):
            value = tokens[index + 1]
        elif token.startswith("--lang="):
            value = token.split("=", 1)[1]
        if value in UNSUPPORTED_LANGUAGES:
            return value
    return None


REQUIRED_ASSETS = {
    "Cpp": ("tools/langdriver.py", "Languages/Cpp/Frontend/cpp2lhl.py",
            "Languages/Cpp/Frontend/toolchain.py", "Languages/Cpp/oracle.toml", "lean-toolchain"),
    "C": ("tools/langdriver.py", "Languages/C/Frontend/c2lhl.py",
          "Languages/C/Frontend/toolchain.py", "Languages/C/oracle.toml", "lean-toolchain"),
    "Python": ("tools/langdriver.py", "Languages/Python/Frontend/py2lhl.py",
               "Languages/Python/oracle.toml", "lean-toolchain"),
}


def preflight(args: argparse.Namespace, check_tools: bool = True) -> list[str]:
    """Problems that would make a campaign misleading, checked before any
    program is compiled or run: a missing asset, a missing seed, an
    unwritable output directory, an unsupported platform, or (unless
    check_tools is false, for --generate-only) a tool whose version
    identity does not match its pin. An empty list means ready."""
    problems: list[str] = []
    if check_tools and (sys.platform != "linux" or os.uname().machine not in ("x86_64", "AMD64")):
        problems.append(f"unsupported platform {sys.platform}/{os.uname().machine}: "
                        "this release is Linux x86-64 only")
    for asset in REQUIRED_ASSETS[args.lang]:
        if not os.path.exists(os.path.join(REPO, asset)):
            problems.append(f"missing required asset: {asset}")
    for program in args.programs:
        if not os.path.isfile(program):
            problems.append(f"seed program not found: {program}")
    if args.jobs < 1:
        problems.append("--jobs must be at least 1")
    if args.batch < 1:
        problems.append("--batch must be at least 1")
    if args.order < 1:
        problems.append("--order must be at least 1")
    try:
        os.makedirs(args.out, exist_ok=True)
        probe = os.path.join(args.out, ".muta-assist-preflight")
        with open(probe, "w") as handle:
            handle.write("ok\n")
        os.unlink(probe)
    except OSError as error:
        problems.append(f"output directory is not writable: {args.out}: {error}")
    if check_tools and not problems:
        try:
            if args.lang in ("C", "Cpp"):
                sys.path.insert(0, os.path.join(REPO, "Languages", args.lang, "Frontend"))
                import toolchain
                toolchain.check()
            elif args.lang == "Python":
                sys.path.insert(0, os.path.join(REPO, "Languages", "Python", "Conformance", "oracle"))
                import hooks

                oracle_path = os.path.join(REPO, "Languages", "Python", "Conformance", "oracle", "oracle.py")
                checked = subprocess.run(
                    [hooks.PIN_PY, "-c", "import oracle; oracle.check()"],
                    cwd=os.path.dirname(oracle_path), env=hooks.oracle_env(),
                    capture_output=True, text=True, timeout=120)
                if checked.returncode != 0:
                    raise RuntimeError((checked.stderr or checked.stdout).strip()[:300])
        except SystemExit as error:
            problems.append(f"pinned compiler check failed for {args.lang}: {str(error)[:300]}")
        except Exception as error:  # noqa: BLE001
            problems.append(f"pinned compiler check failed for {args.lang}: {str(error)[:300]}")
    return problems


def main(argv: list[str] | None = None) -> int:
    unsupported = unsupported_language(argv)
    if unsupported is not None:
        print(json.dumps({"error": UNSUPPORTED_LANGUAGES[unsupported],
                          "lang": unsupported, "supported": sorted(EXT)}), flush=True)
        return 2
    args = build_parser().parse_args(argv)
    ops = set(args.ops.split(","))
    unknown = ops - set(OPERATORS)
    if unknown:
        print(json.dumps({"error": f"unknown mutation operators: {','.join(sorted(unknown))}"}), flush=True)
        return 2
    problems = preflight(args, check_tools=not getattr(args, "generate_only", False))
    if problems:
        print(json.dumps({"preflight": "failed", "lang": args.lang, "problems": problems}), flush=True)
        return 2
    if args.preflight:
        print(json.dumps({"preflight": "ok", "lang": args.lang,
                          "jobs": args.jobs, "note": "each Lean run may use several gigabytes; "
                          "keep --jobs small unless the machine has the memory"}), flush=True)
        return 0
    os.makedirs(os.path.join(args.out, "progs"), exist_ok=True)
    results_path = os.path.join(args.out, "results.jsonl")
    done = set()
    if os.path.exists(results_path):
        with open(results_path) as f:
            done = {json.loads(line)["mutant"] for line in f if line.strip()}
    seeds = [os.path.abspath(program) for program in args.programs]
    if args.generate_only:
        agreeing = seeds
        baseline = {}
    else:
        try:
            baseline = run_driver(args.lang, seeds, args.jobs)
        except Exception as error:  # noqa: BLE001
            print(json.dumps({"error": f"driver failed on seed programs: {str(error)[:400]}"}), flush=True)
            return 2
        agreeing = [seed for seed in seeds if baseline.get(seed, {}).get("verdict") == "agree"]
    # The seed outcomes an equivalence mutant must reproduce, per seed: read
    # from the language driver's own cached layers, only when equiv is in use.
    seed_outcomes: dict[str, object] = {}
    for seed in agreeing:
        if args.generate_only:
            seed_outcomes[seed] = None
        elif "equiv" in ops:
            seed_outcomes[seed] = langdriver_outcomes(args.lang, seed)
    print(json.dumps({"seeds_agreeing": len(agreeing), "of": len(seeds)}), flush=True)
    if not agreeing:
        print(json.dumps({"error": "no seed program agrees unmutated; mutant programs would carry no information"}),
              flush=True)
        return 2
    mutants: list[tuple[str, str, dict, str]] = []
    for source_path in agreeing:
        rng = random.Random(f"{args.seed}:{os.path.relpath(source_path, REPO)}")
        with open(source_path, encoding="latin-1") as source_file:
            text = source_file.read()
        try:
            points = mutation_points_for(args.lang, source_path, text, ops, rng, args.edge_k)
        except Exception as error:  # noqa: BLE001
            print(json.dumps({"seed_skipped": source_path, "why": str(error)[:200]}), flush=True)
            continue
        seen, unique = set(), []
        for point in points:
            key = (point["start"], point["end"], point["new"])
            if key not in seen and point["new"] != point["old"]:
                seen.add(key)
                unique.append(point)
        groups = [[point] for point in unique] if args.order == 1 else higher_order(unique, args.order, args.combos, rng)
        if args.sample and len(groups) > args.sample:
            groups = rng.sample(groups, args.sample)
        stem = os.path.splitext(os.path.basename(source_path))[0]
        # Two seed programs in different directories may share a file name:
        # the relative path, hashed, keeps mutant identifiers and files apart.
        path_key = hashlib.sha256(
            os.path.relpath(source_path, REPO).encode()).hexdigest()[:8]
        stem = f"{stem}-{path_key}"
        for index, group in enumerate(groups):
            mutant_id = f"{stem}__{args.seed}_{index:04d}"
            if mutant_id in done:
                continue
            path = os.path.join(args.out, "progs", mutant_id + EXT[args.lang])
            with open(path, "w", encoding="latin-1") as mutant_file:
                mutant_file.write(apply_mutations(text, group))
            changes = [{"what": point["what"], "old": point["old"], "new": point["new"],
                        "line": text.count("\n", 0, point["start"]) + 1} for point in group]
            mutants.append((mutant_id, path, {"seed": os.path.relpath(source_path, REPO), "changes": changes},
                            source_path))
    print(json.dumps({"mutants": len(mutants)}), flush=True)
    if args.generate_only:
        manifest_path = os.path.join(args.out, "mutants.jsonl")
        with open(manifest_path, "w") as manifest:
            for mutant_id, path, meta, _seed_path in mutants:
                manifest.write(json.dumps({"mutant": mutant_id, "lang": args.lang, "ops": args.ops,
                                           "order": args.order, "path": path, **meta}) + "\n")
        print(json.dumps({"generate_only": True, "manifest": manifest_path}), flush=True)
        return 0
    counts: collections.Counter = collections.Counter()
    for start in range(0, len(mutants), args.batch):
        chunk = mutants[start:start + args.batch]
        try:
            rows = run_driver(args.lang, [path for _, path, _, _ in chunk], args.jobs)
        except Exception as error:  # noqa: BLE001
            print(json.dumps({"error": f"driver failed on a mutant batch: {str(error)[:400]}"}), flush=True)
            return 2
        with open(results_path, "a") as f:
            for mutant_id, path, meta, seed_path in chunk:
                row = rows.get(os.path.abspath(path), {"verdict": "missing"})
                classification, extra = triage_driver_row(args.lang, row, path)
                equiv_only = bool(meta["changes"]) and all(
                    change["what"].startswith("equiv:") for change in meta["changes"])
                if equiv_only and classification == "agree":
                    mutant_outcome = langdriver_outcomes(args.lang, path)
                    classification, extra = enforce_metamorphic(
                        classification, extra, equiv_only,
                        seed_outcomes.get(seed_path), mutant_outcome)
                counts[classification] += 1
                f.write(json.dumps({"mutant": mutant_id, "lang": args.lang, "ops": args.ops,
                                    "order": args.order, **meta, "class": classification,
                                    "verdict": row.get("verdict"), **extra,
                                    **({"path": path} if classification.startswith("candidate-") else {})}) + "\n")
        print(json.dumps({"batch": start // args.batch + 1, "of": -(-len(mutants) // args.batch)}), flush=True)
    print(json.dumps({"summary": dict(counts.most_common()),
                      "candidates": sum(count for name, count in counts.items() if name.startswith("candidate-"))}))
    if counts.get("driver-error"):
        print(json.dumps({"error": "some mutant programs have no driver row; the campaign is incomplete"}),
              flush=True)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
