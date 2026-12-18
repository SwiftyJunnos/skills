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

"""Audit the mutation operator coverage of seed programs.

    muta_assist_audit.py --lang {Cpp,C,Python} PROGRAM ...

Reports, for the given seed programs, every abstract syntax node kind
that occurs in their own functions, and which of those kinds no mutation
operator in tools/muta_assist.py or tools/muta_assist_operators.py can touch.
This is the early warning for new language features and new languages:
a feature that lands in seed programs but has no operator appears here
by name instead of being silently unmutated. The audit runs no program,
calls no compiler except to read the C and C++ trees, and always exits 0:
it is a report, not a gate. Output is one JSON object. Standard library
only, and no language model.
"""

from __future__ import annotations

import argparse
import ast as pyast
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
sys.path[:0] = [HERE]
import muta_assist as MUT  # noqa: E402
import muta_assist_operators as MO  # noqa: E402

COVERED_CLANG_KINDS = {
    "BinaryOperator",          # basic, swap, equiv
    "CXXOperatorCallExpr",     # basic (overloaded operators)
    "UnaryOperator",           # basic
    "IntegerLiteral",          # basic, edge
    "CXXBoolLiteralExpr",      # basic
    "ConditionalOperator",     # basic, equiv
    "CompoundAssignOperator",  # equiv
    "IfStmt",                  # equiv
    "CallExpr", "CXXMemberCallExpr", "CompoundStmt",  # delete (in a statement list)
}
COVERED_PYTHON_KINDS = {
    "BinOp", "Compare", "BoolOp", "UnaryOp", "Constant",
    "AugAssign", "IfExp", "Assign", "Expr",
}
# Kinds that structure a program rather than compute in it: no operator is
# expected to touch them, and they are not gaps. A kind in neither set is a
# gap by name, which is how a new construct announces itself.
STRUCTURAL_CLANG_KINDS = {
    "FunctionDecl", "CXXRecordDecl", "NamespaceDecl", "ParmVarDecl", "VarDecl",
    "DeclRefExpr", "ImplicitCastExpr", "MemberExpr", "ReturnStmt", "DeclStmt",
    "CXXConstructExpr", "MaterializeTemporaryExpr", "ExprWithCleanups", "Decl",
}
STRUCTURAL_PYTHON_KINDS = {
    "FunctionDef", "arguments", "arg", "Return", "Load", "Store", "Name",
    "Module", "Param", "keyword",
    # Operator and context tokens an operator replaces on its parent node.
    # A token with no replacement there (true division, unary plus, invert,
    # identity and membership tests) is not listed: it reports as uncovered.
    "Add", "Sub", "Mult", "FloorDiv", "Mod", "Pow", "LShift", "RShift",
    "BitAnd", "BitOr", "BitXor", "Lt", "LtE", "Gt", "GtE", "Eq", "NotEq",
    "And", "Or", "Not", "USub",
}


def clang_node_kinds(lang: str, source_path: str) -> dict[str, int]:
    tree = MUT.clang_tree(lang, source_path)
    counts: dict[str, int] = {}

    def walk(node: dict) -> None:
        kind = node.get("kind")
        if kind:
            counts[kind] = counts.get(kind, 0) + 1
        for child in node.get("inner", []):
            walk(child)

    for declaration in MO.own_functions(tree, source_path):
        walk(declaration)
    return counts


def python_node_kinds(source_path: str) -> dict[str, int]:
    with open(source_path, encoding="latin-1") as f:
        text = f.read()
    tree = pyast.parse(text.encode("latin-1").decode("utf-8"))
    counts: dict[str, int] = {}
    # The whole module, not only top-level functions: classes, async
    # functions and module-level constructs are counted too, so a kind
    # the mutation operators cannot reach reports as uncovered.
    for node in pyast.walk(tree):
        kind = type(node).__name__
        counts[kind] = counts.get(kind, 0) + 1
    return counts


def audit(lang: str, programs: list[str]) -> dict:
    counts: dict[str, int] = {}
    for program in programs:
        kinds = python_node_kinds(program) if lang == "Python" else clang_node_kinds(lang, program)
        for kind, count in kinds.items():
            counts[kind] = counts.get(kind, 0) + count
    covered_kinds = COVERED_PYTHON_KINDS if lang == "Python" else COVERED_CLANG_KINDS
    structural_kinds = STRUCTURAL_PYTHON_KINDS if lang == "Python" else STRUCTURAL_CLANG_KINDS
    present = sorted(counts)
    return {
        "lang": lang,
        "programs": programs,
        "node_kinds": {kind: counts[kind] for kind in present},
        "covered": [kind for kind in present if kind in covered_kinds],
        "uncovered": [kind for kind in present
                      if kind not in covered_kinds and kind not in structural_kinds],
        "structural": [kind for kind in present if kind in structural_kinds],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--lang", required=True, choices=sorted(MUT.EXT))
    parser.add_argument("programs", nargs="+")
    args = parser.parse_args(argv)
    print(json.dumps(audit(args.lang, [os.path.abspath(p) for p in args.programs]), indent=1, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
