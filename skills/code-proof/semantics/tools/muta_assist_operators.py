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

"""Mutation operators on C++ seed programs, for mutation testing of the
translation from C++ to the Lean model.

A seed program is a program that already agrees with the reference compiler.
A mutant program is a seed program changed at exactly one mutation point by
one mutation operator. Running a mutant program through the differential
driver shows whether the Lean model registers the same behavioural change
as the reference compiler, or the same absence of change.

This module finds the mutation points. It reads them from the reference
compiler's abstract syntax tree, in the seed program's own functions only:
binary and overloaded operators, unary operators, integer and Boolean
literals, and conditional expressions. It does not run any program, decide
whether a mutant program is equivalent to its seed, or classify outcomes;
the muta-assist driver does that. Standard library only.
"""

from __future__ import annotations

import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)

# Replacement texts for a mutation point, by the operator text it replaces.
OPERATOR_REPLACEMENTS = {
    "+": ["-"], "-": ["+"], "*": ["/"], "/": ["*"], "%": ["*"],
    "<": ["<=", ">"], "<=": ["<", ">="], ">": [">=", "<"], ">=": [">", "<="],
    "==": ["!="], "!=": ["=="], "&&": ["||"], "||": ["&&"],
    "&": ["|"], "|": ["&"], "^": ["|"], "<<": [">>"], ">>": ["<<"],
}
OVERLOADED_OPERATOR_REPLACEMENTS = {
    "operator" + operator: replacements
    for operator, replacements in OPERATOR_REPLACEMENTS.items()
    if operator in ("<", "<=", ">", ">=", "==", "!=", "+", "-")
}


def clang_ast(source_path: str) -> dict:
    """The reference compiler's abstract syntax tree for a seed program."""
    sys.path.insert(0, os.path.join(REPO, "Languages", "Cpp", "Frontend"))
    import toolchain

    result = toolchain.ast_json(source_path)
    if result.returncode != 0:
        raise RuntimeError(f"{source_path}: clang failed: {result.stderr[-500:]}")
    return json.loads(result.stdout)


def own_functions(tree: dict, source_path: str) -> list[dict]:
    """Top-level declarations spelled in the seed program itself. The
    compiler's tree omits a location's file when it is the previous one's."""
    current_file, declarations = None, []
    for node in tree.get("inner", []):
        current_file = node.get("loc", {}).get("file", current_file)
        if (current_file == source_path
                and node.get("kind") in ("FunctionDecl", "CXXRecordDecl", "NamespaceDecl")
                and not node.get("isImplicit")):
            declarations.append(node)
    return declarations


def source_span(source_range: dict) -> tuple[int, int] | None:
    """[begin, end) byte offsets of a source range, or None inside a macro."""
    begin, end = source_range.get("begin", {}), source_range.get("end", {})
    if "spellingLoc" in begin or "spellingLoc" in end or "offset" not in begin or "offset" not in end:
        return None
    return begin["offset"], end["offset"] + end.get("tokLen", 0)


def mutation_points(tree: dict, source_path: str, source_text: str) -> list[dict]:
    """Every mutation point in a seed program's own functions.

    Each point is a dict with byte offsets `start` and `end`, the `old` text
    they span, the `new` replacement text, and `what`, the mutation operator
    applied. No two points in the result are identical.
    """
    points: list[dict] = []

    def add(start: int, end: int, replacements: list[str], operator: str) -> None:
        old = source_text[start:end]
        for replacement in replacements:
            if replacement != old:
                points.append({"start": start, "end": end, "old": old,
                               "new": replacement, "what": operator})

    def walk(node: dict) -> None:
        kind = node.get("kind")
        children = node.get("inner", [])
        span = source_span(node.get("range", {}))
        if span is not None:
            if kind == "BinaryOperator" and len(children) == 2 and node.get("opcode") in OPERATOR_REPLACEMENTS:
                left, right = (source_span(child.get("range", {})) for child in children)
                if left and right:
                    gap = source_text[left[1]:right[0]]
                    index = gap.find(node["opcode"])
                    if index >= 0 and gap.strip() == node["opcode"]:
                        add(left[1] + index, left[1] + index + len(node["opcode"]),
                            OPERATOR_REPLACEMENTS[node["opcode"]], "replace binary operator")
            elif kind == "CXXOperatorCallExpr" and children:
                callee = children[0]
                while callee.get("kind") == "ImplicitCastExpr" and callee.get("inner"):
                    callee = callee["inner"][0]
                name = callee.get("referencedDecl", {}).get("name", "")
                callee_span = source_span(callee.get("range", {}))
                if (name in OVERLOADED_OPERATOR_REPLACEMENTS and callee_span
                        and source_text[callee_span[0]:callee_span[1]] == name[len("operator"):]):
                    add(callee_span[0], callee_span[1],
                        OVERLOADED_OPERATOR_REPLACEMENTS[name], "replace overloaded operator")
            elif kind == "UnaryOperator" and node.get("opcode") in ("!", "-") and not node.get("isPostfix") and children:
                operand = source_span(children[0].get("range", {}))
                if operand and source_text[span[0]:operand[0]].strip() == node["opcode"]:
                    add(span[0], operand[0], [""], "drop unary operator")
            elif kind == "IntegerLiteral":
                value = int(node["value"])
                literal = source_text[span[0]:span[1]]
                if literal.isdigit():
                    add(span[0], span[1], [str(value + 1)] + (["0"] if value != 0 else ["1"]),
                        "change integer literal")
            elif kind == "CXXBoolLiteralExpr":
                add(span[0], span[1], ["false" if node.get("value") else "true"],
                    "change Boolean literal")
            elif kind == "ConditionalOperator" and len(children) == 3:
                then_span = source_span(children[1].get("range", {}))
                else_span = source_span(children[2].get("range", {}))
                if then_span and else_span and then_span[1] <= else_span[0]:
                    points.append({
                        "start": then_span[0], "end": else_span[1],
                        "old": source_text[then_span[0]:else_span[1]],
                        "new": (source_text[else_span[0]:else_span[1]]
                                + source_text[then_span[1]:else_span[0]]
                                + source_text[then_span[0]:then_span[1]]),
                        "what": "swap conditional branches"})
        for child in children:
            walk(child)

    for declaration in own_functions(tree, source_path):
        walk(declaration)
    seen, unique = set(), []
    for point in points:
        key = (point["start"], point["end"], point["new"])
        if key not in seen:
            seen.add(key)
            unique.append(point)
    return unique


def apply_mutation(source_text: str, point: dict) -> str:
    """The mutant program made by applying one mutation point to a seed."""
    return source_text[:point["start"]] + point["new"] + source_text[point["end"]:]


def apply_mutations(source_text: str, points: list[dict]) -> str:
    """The mutant program made by applying non-overlapping mutation points
    to a seed, in any order."""
    for point in sorted(points, key=lambda p: -p["start"]):
        source_text = apply_mutation(source_text, point)
    return source_text
