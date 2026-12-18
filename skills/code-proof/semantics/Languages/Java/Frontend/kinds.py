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

"""The classification of every `com.sun.source.tree.Tree.Kind` of the pinned javac
(117 kinds; `JavaDump.java --kinds` lists them by program, and
`Conformance/features_test.py` checks this table against that list and against
`FEATURES.md`).

Verdicts: `modelled` (translated to a construct of the Lean slice with its full
meaning), `pattern` (accepted only in the shapes `java2lhl.py` names, anything
else of that kind is a rejection), `structural` (no run-time meaning of its own:
declarations, type syntax, modifiers; checked where it occurs), `rejected` (a
rejection naming the construct)."""

MODELLED, PATTERN, STRUCTURAL, REJECTED = "modelled", "pattern", "structural", "rejected"

NODES: dict[str, str] = {
    # declarations and structure
    "COMPILATION_UNIT": PATTERN, "IMPORT": PATTERN, "CLASS": PATTERN, "RECORD": PATTERN,
    "METHOD": PATTERN, "VARIABLE": PATTERN, "MODIFIERS": STRUCTURAL,
    # type syntax (the attributed type decides; checked against the slice's types)
    "PRIMITIVE_TYPE": STRUCTURAL, "PARAMETERIZED_TYPE": STRUCTURAL,
    # statements
    "BLOCK": MODELLED, "EMPTY_STATEMENT": MODELLED, "EXPRESSION_STATEMENT": PATTERN,
    "IF": MODELLED, "WHILE_LOOP": MODELLED, "FOR_LOOP": PATTERN, "BREAK": PATTERN,
    "CONTINUE": PATTERN, "RETURN": MODELLED, "THROW": PATTERN,
    # expressions
    "IDENTIFIER": PATTERN, "MEMBER_SELECT": PATTERN, "METHOD_INVOCATION": PATTERN,
    "NEW_CLASS": PATTERN, "PARENTHESIZED": MODELLED, "CONDITIONAL_EXPRESSION": MODELLED,
    "TYPE_CAST": PATTERN, "ASSIGNMENT": PATTERN, "PLUS_ASSIGNMENT": PATTERN,
    "MINUS_ASSIGNMENT": PATTERN, "POSTFIX_INCREMENT": PATTERN, "POSTFIX_DECREMENT": PATTERN,
    "PREFIX_INCREMENT": PATTERN, "PREFIX_DECREMENT": PATTERN, "UNARY_MINUS": MODELLED,
    "LOGICAL_COMPLEMENT": MODELLED, "PLUS": PATTERN, "MINUS": MODELLED, "LESS_THAN": MODELLED,
    "GREATER_THAN": MODELLED, "LESS_THAN_EQUAL": MODELLED, "GREATER_THAN_EQUAL": MODELLED,
    "EQUAL_TO": PATTERN, "NOT_EQUAL_TO": PATTERN, "CONDITIONAL_AND": MODELLED,
    "CONDITIONAL_OR": MODELLED, "INT_LITERAL": PATTERN, "LONG_LITERAL": PATTERN,
    "BOOLEAN_LITERAL": MODELLED, "NULL_LITERAL": MODELLED, "STRING_LITERAL": PATTERN,
}

REJECT_REASON: dict[str, str] = {
    "ANNOTATED_TYPE": "annotations", "ANNOTATION": "annotations",
    "TYPE_ANNOTATION": "annotations", "ANNOTATION_TYPE": "annotations",
    "ARRAY_ACCESS": "arrays", "ARRAY_TYPE": "arrays", "NEW_ARRAY": "arrays",
    "ASSERT": "assert statements", "CASE": "switch", "SWITCH": "switch",
    "SWITCH_EXPRESSION": "switch", "YIELD": "switch", "DEFAULT_CASE_LABEL": "switch",
    "CONSTANT_CASE_LABEL": "switch", "PATTERN_CASE_LABEL": "switch",
    "CATCH": "try/catch", "TRY": "try/catch", "UNION_TYPE": "try/catch",
    "DO_WHILE_LOOP": "do-while loops", "ENHANCED_FOR_LOOP": "enhanced for loops (iterators)",
    "MEMBER_REFERENCE": "method references (lambdas)", "LAMBDA_EXPRESSION": "lambdas",
    "INSTANCE_OF": "instanceof and patterns", "ANY_PATTERN": "instanceof and patterns",
    "BINDING_PATTERN": "instanceof and patterns", "DECONSTRUCTION_PATTERN": "instanceof and patterns",
    "LABELED_STATEMENT": "labels", "PACKAGE": "packages", "SYNCHRONIZED": "synchronized",
    "INTERSECTION_TYPE": "generics", "TYPE_PARAMETER": "generics",
    "UNBOUNDED_WILDCARD": "generics", "EXTENDS_WILDCARD": "generics", "SUPER_WILDCARD": "generics",
    "UNARY_PLUS": "unary +", "BITWISE_COMPLEMENT": "bitwise operators",
    "MULTIPLY": "multiplication", "DIVIDE": "division", "REMAINDER": "remainder",
    "LEFT_SHIFT": "shifts", "RIGHT_SHIFT": "shifts", "UNSIGNED_RIGHT_SHIFT": "shifts",
    "AND": "bitwise operators", "XOR": "bitwise operators", "OR": "bitwise operators",
    "MULTIPLY_ASSIGNMENT": "multiplication", "DIVIDE_ASSIGNMENT": "division",
    "REMAINDER_ASSIGNMENT": "remainder", "LEFT_SHIFT_ASSIGNMENT": "shifts",
    "RIGHT_SHIFT_ASSIGNMENT": "shifts", "UNSIGNED_RIGHT_SHIFT_ASSIGNMENT": "shifts",
    "AND_ASSIGNMENT": "bitwise operators", "XOR_ASSIGNMENT": "bitwise operators",
    "OR_ASSIGNMENT": "bitwise operators",
    "FLOAT_LITERAL": "floating point", "DOUBLE_LITERAL": "floating point",
    "CHAR_LITERAL": "char", "ERRONEOUS": "erroneous trees (javac error)",
    "INTERFACE": "interfaces", "ENUM": "enums", "MODULE": "modules", "EXPORTS": "modules",
    "OPENS": "modules", "PROVIDES": "modules", "REQUIRES": "modules", "USES": "modules",
    "OTHER": "trees outside com.sun.source (OTHER)",
}
for _k in REJECT_REASON:
    NODES.setdefault(_k, REJECTED)
