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

"""Unit tests for the mutation operators in `tools/muta_assist_operators.py`:
every operator is found at the right byte offsets in a hand-built compiler
tree, declarations outside the seed program contribute no mutation points,
and applying a point produces the mutant program. No compiler is run.
Standard library only.

    muta_assist_operators_test.py
"""

from __future__ import annotations

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import muta_assist_operators as MO  # noqa: E402

SOURCE_PATH = "/tmp/seed.cpp"


def span_of(text: str, needle: str, start: int = 0) -> tuple[int, int]:
    index = text.index(needle, start)
    return index, index + len(needle)


def node_range(text: str, needle: str, start: int = 0) -> dict:
    begin, end = span_of(text, needle, start)
    return {"begin": {"offset": begin}, "end": {"offset": end - 1, "tokLen": 1}}


def function(text: str, needle: str, children: list[dict]) -> dict:
    return {"kind": "FunctionDecl", "loc": {"file": SOURCE_PATH},
            "range": node_range(text, needle), "inner": children}


def tree(*declarations: dict) -> dict:
    return {"inner": list(declarations)}


def operators(points: list[dict]) -> list[tuple[str, str, str]]:
    return sorted((p["what"], p["old"], p["new"]) for p in points)


class MutationPoints(unittest.TestCase):
    def test_replace_binary_operator(self) -> None:
        text = "int f() { return 1 + 2; }"
        left = {"kind": "IntegerLiteral", "value": "1", "range": node_range(text, "1")}
        right = {"kind": "IntegerLiteral", "value": "2", "range": node_range(text, "2")}
        binary = {"kind": "BinaryOperator", "opcode": "+",
                  "range": node_range(text, "1 + 2"), "inner": [left, right]}
        points = MO.mutation_points(tree(function(text, "int f()", [binary])), SOURCE_PATH, text)
        self.assertIn(("replace binary operator", "+", "-"), operators(points))

    def test_change_integer_literal(self) -> None:
        text = "int f() { return 41; }"
        literal = {"kind": "IntegerLiteral", "value": "41", "range": node_range(text, "41")}
        points = MO.mutation_points(tree(function(text, "int f()", [literal])), SOURCE_PATH, text)
        self.assertEqual(operators(points),
                         [("change integer literal", "41", "0"), ("change integer literal", "41", "42")])

    def test_change_zero_literal(self) -> None:
        text = "int f() { return 0; }"
        literal = {"kind": "IntegerLiteral", "value": "0", "range": node_range(text, "0")}
        points = MO.mutation_points(tree(function(text, "int f()", [literal])), SOURCE_PATH, text)
        self.assertEqual(operators(points), [("change integer literal", "0", "1")])

    def test_non_decimal_literal_is_not_a_point(self) -> None:
        text = "int f() { return 0x10; }"
        literal = {"kind": "IntegerLiteral", "value": "16", "range": node_range(text, "0x10")}
        points = MO.mutation_points(tree(function(text, "int f()", [literal])), SOURCE_PATH, text)
        self.assertEqual(points, [])

    def test_change_boolean_literal(self) -> None:
        text = "bool f() { return true; }"
        literal = {"kind": "CXXBoolLiteralExpr", "value": True, "range": node_range(text, "true")}
        points = MO.mutation_points(tree(function(text, "bool f()", [literal])), SOURCE_PATH, text)
        self.assertEqual(operators(points), [("change Boolean literal", "true", "false")])

    def test_drop_unary_operator(self) -> None:
        text = "bool f(bool b) { return !b; }"
        operand = {"kind": "DeclRefExpr", "range": node_range(text, "b;")}
        unary = {"kind": "UnaryOperator", "opcode": "!", "range": node_range(text, "!b"),
                 "inner": [operand]}
        points = MO.mutation_points(tree(function(text, "bool f(bool b)", [unary])), SOURCE_PATH, text)
        self.assertEqual(len(points), 1)
        self.assertEqual(points[0]["what"], "drop unary operator")
        self.assertEqual(points[0]["new"], "")
        self.assertEqual(MO.apply_mutation(text, points[0]), "bool f(bool b) { return b; }")

    def test_postfix_operator_is_not_dropped(self) -> None:
        text = "int f(int i) { return i++; }"
        operand = {"kind": "DeclRefExpr", "range": node_range(text, "i++")}
        unary = {"kind": "UnaryOperator", "opcode": "++", "isPostfix": True,
                 "range": node_range(text, "i++"), "inner": [operand]}
        points = MO.mutation_points(tree(function(text, "int f(int i)", [unary])), SOURCE_PATH, text)
        self.assertEqual(points, [])

    def test_swap_conditional_branches(self) -> None:
        text = "int f(bool b) { return b ? 1 : 2; }"
        cond = {"kind": "DeclRefExpr", "range": node_range(text, "b ?")}
        then = {"kind": "IntegerLiteral", "value": "1", "range": node_range(text, "1")}
        otherwise = {"kind": "IntegerLiteral", "value": "2", "range": node_range(text, "2")}
        conditional = {"kind": "ConditionalOperator", "range": node_range(text, "b ? 1 : 2"),
                       "inner": [cond, then, otherwise]}
        points = MO.mutation_points(tree(function(text, "int f(bool b)", [conditional])), SOURCE_PATH, text)
        swaps = [p for p in points if p["what"] == "swap conditional branches"]
        self.assertEqual(len(swaps), 1)
        self.assertEqual(MO.apply_mutation(text, swaps[0]), "int f(bool b) { return b ? 2 : 1; }")

    def test_replace_overloaded_operator(self) -> None:
        text = "bool f() { return a < b; }"
        callee = {"kind": "DeclRefExpr", "referencedDecl": {"name": "operator<"},
                  "range": node_range(text, "<")}
        call = {"kind": "CXXOperatorCallExpr", "range": node_range(text, "a < b"),
                "inner": [callee]}
        points = MO.mutation_points(tree(function(text, "bool f()", [call])), SOURCE_PATH, text)
        self.assertIn(("replace overloaded operator", "<", "<="), operators(points))
        self.assertIn(("replace overloaded operator", "<", ">"), operators(points))

    def test_other_files_contribute_no_points(self) -> None:
        text = "int f() { return 41; }"
        literal = {"kind": "IntegerLiteral", "value": "41", "range": node_range(text, "41")}
        included = {"kind": "FunctionDecl", "loc": {"file": "/usr/include/header.h"},
                    "range": node_range(text, "int f()"), "inner": [literal]}
        points = MO.mutation_points(tree(included), SOURCE_PATH, text)
        self.assertEqual(points, [])

    def test_macro_range_is_not_a_point(self) -> None:
        text = "int f() { return 41; }"
        begin, _ = span_of(text, "41")
        literal = {"kind": "IntegerLiteral", "value": "41",
                   "range": {"begin": {"offset": begin, "spellingLoc": {"offset": 0}},
                             "end": {"offset": begin + 1, "tokLen": 1}}}
        points = MO.mutation_points(tree(function(text, "int f()", [literal])), SOURCE_PATH, text)
        self.assertEqual(points, [])

    def test_points_are_unique(self) -> None:
        text = "int f() { return 41; }"
        literal = {"kind": "IntegerLiteral", "value": "41", "range": node_range(text, "41")}
        duplicate = {"kind": "ConditionalOperator", "range": node_range(text, "41"),
                     "inner": [literal, literal, literal]}
        points = MO.mutation_points(tree(function(text, "int f()", [duplicate])), SOURCE_PATH, text)
        keys = [(p["start"], p["end"], p["new"]) for p in points]
        self.assertEqual(len(keys), len(set(keys)))

    def test_apply_mutations_applies_each_point_once(self) -> None:
        text = "int f() { return 1 + 2; }"
        left = {"kind": "IntegerLiteral", "value": "1", "range": node_range(text, "1")}
        right = {"kind": "IntegerLiteral", "value": "2", "range": node_range(text, "2")}
        binary = {"kind": "BinaryOperator", "opcode": "+",
                  "range": node_range(text, "1 + 2"), "inner": [left, right]}
        points = MO.mutation_points(tree(function(text, "int f()", [binary])), SOURCE_PATH, text)
        literals = [p for p in points if p["what"] == "change integer literal" and p["old"] == "1"]
        mutant = MO.apply_mutations(text, literals[:1])
        self.assertIn("return 2 + 2;", mutant)


if __name__ == "__main__":
    unittest.main()
