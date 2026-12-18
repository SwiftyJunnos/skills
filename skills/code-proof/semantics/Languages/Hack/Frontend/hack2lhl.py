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

"""Translate a Hack file's functions into the Lean Hack slice
(`Languages/Hack/Semantics/Syntax.lean`).

    hack2lhl.py --src FILE.hack --module NS > out.lean

Compile first, fail-closed:

1. the raw text: ASCII only, no `<?hh` header, at most MAX_BYTES, bracket
   nesting at most MAX_BRACKETS, measured past comments and strings with
   brackets matched (`check_brackets`; the parser is quadratic on deep
   parentheses);
2. the pinned `hh_parse --full-fidelity-json` tree (`hacktool.parse`); a tree
   deeper than MAX_DEPTH syntax nodes (measured iteratively, before any
   recursion) is a rejection;
3. every node kind, token kind and trivia kind of the tree is looked up in
   NODES, TOKENS and TRIVIA (every kind of the pinned schema, `FEATURES.md`);
4. the pinned HHVM's compile check (`hhvm -l`) and the pinned typechecker
   (`hh_server --check`) must accept the file;
5. the translation, with the slice's own static rules (kinds below), the
   resource bounds, and names checked on the raw token text.

Static kinds (`kind_of`): every expression has one of INT, NINT (an int or
null), NULL, BOOL, VEC (`vec<int>`), TUPLE (a tuple of the others), or VOID. A
local has one kind for the whole function (the join of everything assigned to
it; INT, NULL and NINT join to NINT, anything else must agree). The
typechecker establishes that an operand is non-null where an int is needed (its
null refinement); the kinds rule out what the typechecker admits but the slice
does not model: `min` is only `(int)min(...)` on INT arguments (HHVM's `min`
takes `mixed` and compares across types), `(int)` casts nothing else, vec
elements and appended values are INT, an indexed value is a VEC or a TUPLE
(with a literal index), `==`/`!=` (loose comparison) are rejected.

Exit 0 a translation; 3 a rejection, one stderr line `REJECT <reason>`
(including a pinned tool that gives no verdict: `REJECT <tool> failed:
<reason>`); 1 a toolchain not the pin (`ERROR toolchain not the pin ...`) or an
internal error, never 3.
Standard library only, plus the pinned toolchain.
"""

from __future__ import annotations

import argparse
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "Core", "Frontend"))
import lean_module  # noqa: E402
sys.path.insert(0, HERE)
import hacktool  # noqa: E402

MAX_BYTES = 200_000
MAX_BRACKETS = 200
MAX_DEPTH = 150           # syntax nodes (list and list_item nodes not counted)
MAX_NODES = 20_000        # syntax nodes in the file
MAX_FUNCS = 64            # Lean: the lookup lemmas are quadratic in the count
MAX_NAME = 32             # Lean: and linear in the shared length of names
MAX_LOCALS = 128          # per function
MAX_ITEMS = 64            # elements of a vec or tuple literal, arguments of a call
STACK_BUDGET = 8_000      # summed frame weight along a call path (README "Limits")
FRAME_EXTRA = 16

MAX_REC_DEPTH = "set_option maxRecDepth 100000\n"
RESERVED_PREFIX = "lhl_"  # the oracle harness's names (Conformance/oracle/hooks.py)
INT_MIN, INT_MAX = -(2 ** 63), 2 ** 63 - 1

HANDLED, STRUCTURAL = "handled", "structural"

# Every AST kind of the pinned hh_parse schema (`hh_parse --schema`, "AST",
# `type_name`): handled, structural (no meaning of its own), or rejected with a
# reason. features_test.py checks this table against the schema and FEATURES.md.
_HANDLED = {
    "script", "end_of_file", "function_declaration", "function_declaration_header",
    "parameter_declaration", "compound_statement", "expression_statement",
    "if_statement", "else_clause", "while_statement", "for_statement",
    "break_statement", "continue_statement", "return_statement", "throw_statement",
    "literal_expression", "variable_expression", "binary_expression",
    "prefix_unary_expression", "postfix_unary_expression", "parenthesized_expression",
    "conditional_expression", "function_call_expression", "cast_expression",
    "subscript_expression", "vector_intrinsic_expression", "tuple_expression",
    "list_expression", "object_creation_expression", "constructor_call",
    "simple_type_specifier", "vector_type_specifier", "nullable_type_specifier",
    "tuple_type_specifier", "tuple_or_union_or_intersection_element_type_specifier",
    "namespace_use_declaration", "namespace_group_use_declaration",
    "namespace_use_clause", "qualified_name",
}
_STRUCTURAL = {"token", "missing", "syntax_list", "list_item"}
_GROUPS: list[tuple[str, set[str]]] = [
    ("classes, interfaces, traits, enums and their members are outside the slice", {
        "classish_declaration", "classish_body", "class_alias_declaration", "methodish_declaration",
        "methodish_trait_resolution", "trait_use", "require_clause", "require_clause_constraint",
        "const_declaration", "constant_declarator", "type_const_declaration",
        "context_const_declaration", "property_declaration", "property_declarator",
        "enum_declaration", "enum_use", "enumerator", "enum_class_declaration",
        "enum_class_enumerator", "enum_class_label_expression", "anonymous_class",
        "scope_resolution_expression", "member_selection_expression",
        "safe_member_selection_expression", "embedded_member_selection_expression",
        "xhp_children_declaration", "xhp_children_parenthesized_list", "xhp_category_declaration",
        "xhp_enum_type", "xhp_lateinit", "xhp_required", "xhp_class_attribute_declaration",
        "xhp_class_attribute", "xhp_simple_class_attribute", "xhp_simple_attribute",
        "xhp_spread_attribute", "xhp_open", "xhp_expression", "xhp_close"}),
    ("namespaces, modules, packages, type aliases and file attributes are outside the slice", {
        "namespace_declaration", "namespace_declaration_header", "namespace_body",
        "namespace_empty_body", "module_name", "module_declaration",
        "module_membership_declaration", "package_expression", "alias_declaration",
        "context_alias_declaration", "case_type_declaration", "case_type_variant",
        "file_attribute_specification", "inclusion_expression", "inclusion_directive",
        "markup_section", "markup_suffix"}),
    ("closures, generators, async, attributes and contexts are outside the slice", {
        "anonymous_function", "anonymous_function_use_clause", "lambda_expression",
        "lambda_signature", "awaitable_creation_expression", "yield_expression",
        "yield_break_statement", "concurrent_statement", "old_attribute_specification",
        "attributized_specifier", "contexts", "where_clause", "where_constraint",
        "function_pointer_expression", "decorated_expression", "named_argument",
        "simple_initializer", "et_splice_expression", "prefixed_code_expression",
        "eval_expression", "nameof_expression", "pipe_variable_expression"}),
    ("statements outside the slice (switch, match, try, foreach, do, echo, unset, using)", {
        "switch_statement", "switch_section", "switch_fallthrough", "case_label",
        "default_label", "match_statement", "match_statement_arm", "try_statement",
        "catch_clause", "finally_clause", "foreach_statement", "do_statement",
        "echo_statement", "unset_statement", "using_statement_block_scoped",
        "using_statement_function_scoped", "variable_pattern", "constructor_pattern",
        "refinement_pattern"}),
    ("expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces)", {
        "prefixed_string_expression", "is_expression", "as_expression",
        "nullable_as_expression", "upcast_expression", "isset_expression",
        "braced_expression", "embedded_braced_expression", "collection_literal_expression",
        "darray_intrinsic_expression", "dictionary_intrinsic_expression",
        "keyset_intrinsic_expression", "varray_intrinsic_expression", "element_initializer",
        "embedded_subscript_expression", "shape_expression", "shape_splat_expression",
        "field_initializer"}),
    ("types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void)", {
        "type_constant", "keyset_type_specifier", "tuple_type_explicit_specifier",
        "varray_type_specifier", "function_ctx_type_specifier", "type_parameter",
        "type_constraint", "context_constraint", "darray_type_specifier",
        "dictionary_type_specifier", "closure_type_specifier",
        "closure_parameter_type_specifier", "type_refinement", "type_in_refinement",
        "ctx_in_refinement", "classname_type_specifier", "class_ptr_type_specifier",
        "field_specifier", "absent_field_specifier", "shape_type_specifier",
        "shape_splat_specifier", "generic_type_specifier", "like_type_specifier",
        "reified_type_argument", "type_arguments", "type_parameters",
        "union_type_specifier", "intersection_type_specifier"}),
    ("a syntax error", {"error"}),
]
NODES: dict[str, str] = {k: HANDLED for k in _HANDLED} | {k: STRUCTURAL for k in _STRUCTURAL}
REJECT_REASON: dict[str, str] = {}
for _reason, _kinds in _GROUPS:
    for _k in _kinds:
        NODES[_k] = "rejected"
        REJECT_REASON[_k] = _reason

# Tokens of the pinned schema (`tokens`, `token_kind`) the slice handles; every
# other token kind is rejected ("token outside the slice").
TOKENS_HANDLED = {
    "Bool", "Break", "Continue", "Else", "For", "Function", "If", "Int", "List", "Namespace",
    "New", "Return", "Throw", "Tuple", "Use", "Vec", "Void", "While", "NullLiteral",
    "LeftBracket", "RightBracket", "LeftParen", "RightParen", "LeftBrace", "RightBrace",
    "PlusPlus", "MinusMinus", "Plus", "Minus", "Exclamation", "LessThan", "GreaterThan",
    "LessThanEqual", "GreaterThanEqual", "EqualEqualEqual", "ExclamationEqualEqual",
    "AmpersandAmpersand", "BarBar", "Question", "Colon", "Semicolon", "Equal", "PlusEqual",
    "MinusEqual", "Comma", "Backslash", "Name", "Variable", "DecimalLiteral",
    "SingleQuotedStringLiteral", "BooleanLiteral", "EndOfFile",
}
TRIVIA_HANDLED = {"WhiteSpace", "EndOfLine", "DelimitedComment", "SingleLineComment"}

# The exception classes `throw new C(...)` may name (their runtime class names on
# the pinned HHVM, measured with get_class).
EXCEPTIONS = {
    "Exception", "InvalidArgumentException", "RuntimeException", "LogicException",
    "OutOfBoundsException", "DomainException", "LengthException", "OutOfRangeException",
    "RangeException", "UnexpectedValueException", "OverflowException", "UnderflowException",
}
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*", re.ASCII)
VAR = re.compile(r"\$[A-Za-z_][A-Za-z0-9_]*", re.ASCII)
DECIMAL = re.compile(r"0|[1-9][0-9]*", re.ASCII)
MESSAGE = re.compile(r"'[ -&(-\[\]-~]*'", re.ASCII)   # printable ASCII without ' and \


class Reject(Exception):
    pass


def snake(name: str) -> str:
    return re.sub(r"(?<!^)(?=[A-Z])", "_", name).lower()


def json_kinds(schema: dict) -> tuple[dict[str, str], dict[str, str], dict[str, str]]:
    """The JSON `kind` of every AST, token and trivia kind of the schema:
    AST by `description` ("list" for syntax_list), tokens by their fixed text or
    the snake-cased kind name, trivia by `trivia_type_name`."""
    ast = {("list" if a["type_name"] == "syntax_list" else a["description"]): a["type_name"]
           for a in schema["AST"]}
    toks = {(t["token_text"] if t["token_text"] else snake(t["token_kind"])): t["token_kind"]
            for t in schema["tokens"]}
    triv = {t["trivia_type_name"]: t["trivia_kind_name"] for t in schema["trivia"]}
    return ast, toks, triv


# ---------------------------------------------------------------- tree access

def is_missing(n) -> bool:
    return isinstance(n, dict) and n.get("kind") == "missing"


def tok(n) -> dict | None:
    return n["token"] if isinstance(n, dict) and n.get("kind") == "token" else None


def tok_text(n) -> str | None:
    t = tok(n)
    return t["text"] if t else None


def items(n) -> list:
    """The items of a (possibly missing) syntax list, list_item wrappers removed."""
    if is_missing(n):
        return []
    if n.get("kind") != "list":
        return [n]
    return [e["list_item"] if e.get("kind") == "list_item" else e for e in n["elements"]]


def line(n) -> int:
    stack = [n]
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            if x.get("kind") == "token":
                return x["token"].get("line_number", 0)
            stack.extend(reversed([v for v in x.values() if isinstance(v, (dict, list))]))
        elif isinstance(x, list):
            stack.extend(reversed(x))
    return 0


def rej(msg: str, n=None):
    raise Reject(f"{msg}" + (f" (line {line(n)})" if n is not None else ""))


# ---------------------------------------------------------------- checks before translation

def check_raw(src: bytes) -> str:
    if len(src) > MAX_BYTES:
        rej(f"program too large (more than {MAX_BYTES} bytes)")
    if any(b > 0x7F for b in src):
        rej("non-ASCII source (identifiers and strings must be ASCII)")
    text = src.decode("ascii")
    check_brackets(text)
    return text


CLOSES = {")": "(", "]": "[", "}": "{"}


def _is_open_tag(text: str, i: int, stack: list[str]) -> bool:
    """Whether `text[i:i+2] == "<?"` is an opening tag, not `<` next to `?`.
    A tag is `<?` and a letter that is not part of a generic (`<?hh`,
    `<?php`: the `<` before a generic's `?` is itself nested inside one, so
    `<` with no unmatched `<` before it on the bracket stack starts one),
    or `<?` and `=` (`<?=`), `?` (`<??`), or nothing (`<?` at the end of the
    file). Anything else after `<?` (`vec<?int>`, `$a<$b?1:0`) is two
    operators, which `hhvm -l` accepts (measured)."""
    assert text.startswith("<?", i)
    n = len(text)
    if i + 2 >= n:
        return True
    c = text[i + 2]
    if c in "=?":
        return True
    return c.isalpha() and not stack


def check_brackets(text: str) -> None:
    """The bracket nesting of the code, before the parser (quadratic on deep
    parentheses) runs. A small lexer, as the pinned hh_parse lexes (measured):
    `// ...` to the next \\n or \\r, `/* ... */` (not nested; unterminated: to the
    end), `'...'` with backslash escapes (unterminated: to the end), a `#!`
    hashbang at offset 0 to the end of its line; `#` is not a comment (a token).
    The other lexical forms that hide brackets from the parser are rejected
    (all outside the slice): double-quoted strings (and their embedded code),
    backticks, heredoc/nowdoc. An opening tag at a code position is a rejection
    too: `<?` and a letter with no unmatched bracket open (`<?hh`, `<?php`),
    or `<?` and `=`, `?`, or the end of the file (`<?=`, `<?` at EOF). A header
    or markup anywhere in the code is refused, while `<?` inside a comment or
    a single-quoted string is skipped and `<` next to `?` (`vec<?int>`,
    `$a<$b?1:0`: `hhvm -l` accepts both) passes.
    Brackets are matched on a stack: a closer that
    does not close the innermost opener is a rejection, so the depth is never
    negative. Whether `<` opens an XHP element (whose body hides brackets and
    quotes from the parser) depends on the parser's context, not on the text
    around it; XHP is rejected after parsing, and a parse that outlasts
    hacktool.TIMEOUT is a rejection too (`hh_parse failed: ...`, README
    "Limits")."""
    i, n = 0, len(text)
    stack: list[str] = []
    top = 0
    if text.startswith("#!"):
        while i < n and text[i] not in "\n\r":
            i += 1
    while i < n:
        c = text[i]
        if text.startswith("//", i):
            while i < n and text[i] not in "\n\r":
                i += 1
            continue
        if text.startswith("/*", i):
            j = text.find("*/", i + 2)
            i = n if j < 0 else j + 2
            continue
        if c == "'":
            i += 1
            while i < n and text[i] != "'":
                i += 2 if text[i] == "\\" else 1
            i += 1
            continue
        if c == '"':
            rej("a double-quoted string (outside the slice)")
        if c == "`":
            rej("a backtick (shell execution, outside the slice)")
        if text.startswith("<<<", i):
            rej("a heredoc or nowdoc string (outside the slice)")
        if c in "([{":
            stack.append(c)
            top = max(top, len(stack))
            if top > MAX_BRACKETS:
                rej(f"nesting deeper than {MAX_BRACKETS} brackets")
        elif c in CLOSES:
            if not stack:
                rej(f"unbalanced brackets: `{c}` closes nothing open")
            if stack[-1] != CLOSES[c]:
                rej(f"unbalanced brackets: `{c}` closes `{stack[-1]}`")
            stack.pop()
        elif c == "<" and text.startswith("<?", i) and _is_open_tag(text, i, stack):
            rej("a <?hh header or markup (the slice's files are .hack files without one)")
        i += 1


def walk_kinds(tree: dict, schema: dict) -> int:
    """Iteratively: the node depth and count bounds, and every node, token and
    trivia kind classified. Returns the node count."""
    ast, toks, triv = json_kinds(schema)
    stack = [(tree, 0)]
    count = 0
    while stack:
        n, d = stack.pop()
        if isinstance(n, list):
            stack.extend((x, d) for x in n)
            continue
        if not isinstance(n, dict):
            continue
        k = n.get("kind")
        if k == "token":
            t = n["token"]
            tk = toks.get(t["kind"])
            if tk is None or tk not in TOKENS_HANDLED:
                rej(f"token outside the slice: {tk or t['kind']} `{t.get('text')}`", n)
            for tr in t.get("leading", []) + t.get("trailing", []):
                trk = triv.get(tr["kind"])
                if trk not in TRIVIA_HANDLED:
                    rej(f"trivia outside the slice: {trk or tr['kind']} (HH_FIXME/HH_IGNORE and the like)", n)
            continue
        name = ast.get(k)
        if name is None:
            rej(f"unknown syntax kind {k}")
        verdict = NODES[name]
        if verdict == "rejected":
            rej(f"{REJECT_REASON[name]}: {name}", n)
        nd = d if name in ("syntax_list", "list_item", "missing") else d + 1
        if name not in ("syntax_list", "list_item", "missing"):
            count += 1
        if nd > MAX_DEPTH:
            rej(f"nesting deeper than {MAX_DEPTH} syntax nodes", n)
        if count > MAX_NODES:
            rej(f"more than {MAX_NODES} syntax nodes")
        for key, v in n.items():
            if key != "kind" and isinstance(v, (dict, list)):
                stack.append((v, nd))
    return count


# ---------------------------------------------------------------- kinds

INT, NINT, NULL, BOOL, VEC, VOID = "int", "?int", "null", "bool", "vec<int>", "void"


def tuple_kind(ks: list) -> tuple:
    return ("tuple", tuple(ks))


def is_tuple(k) -> bool:
    return isinstance(k, tuple) and k[0] == "tuple"


def join(a, b, n):
    if a is None:
        return b
    if b is None or a == b:
        return a
    if {a, b} <= {INT, NINT, NULL}:
        return NINT
    if is_tuple(a) and is_tuple(b) and len(a[1]) == len(b[1]):
        return tuple_kind([join(x, y, n) for x, y in zip(a[1], b[1])])
    rej(f"a local holding values of different types ({kind_str(a)} and {kind_str(b)})", n)


def kind_str(k) -> str:
    return f"({', '.join(kind_str(x) for x in k[1])})" if is_tuple(k) else str(k)


INTISH = (INT, NINT)


# ---------------------------------------------------------------- types

def parse_type(n, where: str):
    k = n.get("kind")
    if k == "simple_type_specifier":
        t = tok_text(n["simple_type_specifier"])
        if t == "int":
            return INT
        if t == "bool":
            return BOOL
        if t == "void" and where == "return":
            return VOID
        rej(f"type outside the slice: {t}", n)
    if k == "nullable_type_specifier":
        inner = n["nullable_type"]
        if inner.get("kind") == "simple_type_specifier" and tok_text(inner["simple_type_specifier"]) == "int":
            return NINT
        rej("type outside the slice: a nullable type other than ?int", n)
    if k == "vector_type_specifier":
        inner = n["vector_type_type"]
        if inner.get("kind") == "simple_type_specifier" and tok_text(inner["simple_type_specifier"]) == "int" \
                and is_missing(n["vector_type_trailing_comma"]):
            return VEC
        rej("type outside the slice: a vec of other than int", n)
    if k == "tuple_type_specifier" and where == "return":
        ks = []
        for e in items(n["tuple_types"]):
            if e.get("kind") != "tuple_or_union_or_intersection_element_type_specifier" or \
                    not is_missing(e["tuple_or_union_or_intersection_element_optional"]) or \
                    not is_missing(e["tuple_or_union_or_intersection_element_pre_ellipsis"]) or \
                    not is_missing(e["tuple_or_union_or_intersection_element_ellipsis"]):
                rej("type outside the slice: an optional or variadic tuple element", n)
            ks.append(parse_type(e["tuple_or_union_or_intersection_element_type"], "element"))
        if len(ks) > MAX_ITEMS:
            rej(f"a tuple of more than {MAX_ITEMS} elements", n)
        return tuple_kind(ks)
    rej(f"type outside the slice ({where}): {k}", n)


def lean_ty(k) -> str:
    if is_tuple(k):
        return "(.tuple [" + ", ".join(lean_ty(x) for x in k[1]) + "])"
    return {INT: ".int", NINT: ".nint", BOOL: ".bool", VEC: ".vecInt", VOID: ".void"}[k]


# ---------------------------------------------------------------- the translator

class Func:
    def __init__(self, name: str, node: dict, params: list, ret):
        self.name, self.node, self.params, self.ret = name, node, params, ret
        self.slots: dict[str, int] = {}
        self.kinds: dict[str, object] = {}
        self.calls: set[str] = set()
        self.nodes = 0


class Translator:
    def __init__(self, tree: dict):
        self.funcs: dict[str, Func] = {}
        self.uses: set[str] = set()
        decls = items(tree["parse_tree"]["script_declarations"])
        for d in decls:
            k = d.get("kind")
            if k == "end_of_file":
                continue
            if k == "namespace_use_declaration":
                self.use_decl(d)
            elif k == "namespace_group_use_declaration":
                self.group_use(d)
            elif k == "function_declaration":
                self.declare(d)
            else:
                rej(f"a top-level {k}", d)
        if not self.funcs:
            rej("no functions")
        if len(self.funcs) > MAX_FUNCS:
            rej(f"more than {MAX_FUNCS} functions")

    # -- declarations
    def use_decl(self, d):
        if tok_text(d["namespace_use_kind"]) != "namespace":
            rej("a use declaration other than `use namespace HH\\Lib\\...`", d)
        for c in items(d["namespace_use_clauses"]):
            self.use_clause(c, [])

    def group_use(self, d):
        if tok_text(d["namespace_group_use_kind"]) != "namespace":
            rej("a use declaration other than `use namespace HH\\Lib\\{...}`", d)
        pre = d["namespace_group_use_prefix"]
        parts = [tok_text(p) for p in items(pre["qualified_name_parts"])] \
            if pre.get("kind") == "qualified_name" else []
        if [p for p in parts if p] != ["HH", "Lib"]:
            rej("a group use other than `use namespace HH\\Lib\\{C, Vec}`", d)
        for c in items(d["namespace_group_use_clauses"]):
            self.use_clause(c, ["HH", "Lib"])

    def use_clause(self, c, base):
        if c.get("kind") != "namespace_use_clause" or not is_missing(c["namespace_use_clause_kind"]) \
                or not is_missing(c["namespace_use_as"]):
            rej("a use clause with a kind or an alias", c)
        nm = c["namespace_use_name"]
        parts = [tok_text(nm)] if tok(nm) else [tok_text(p) for p in items(nm["qualified_name_parts"])]
        full = base + parts
        if full not in (["HH", "Lib", "C"], ["HH", "Lib", "Vec"]):
            shown = "\\".join(p or "" for p in full)
            rej(f"a use of a namespace other than HH\\Lib\\C and HH\\Lib\\Vec: {shown}", c)
        self.uses.add(full[-1])

    def declare(self, d):
        if not is_missing(d["function_attribute_spec"]):
            rej("attributes are outside the slice", d)
        h = d["function_declaration_header"]
        for f in ("function_modifiers", "function_type_parameter_list", "function_contexts",
                  "function_readonly_return", "function_where_clause"):
            if not is_missing(h[f]):
                rej(f"a function header with {f.removeprefix('function_').replace('_', ' ')}", d)
        name = tok_text(h["function_name"])
        if name is None or not IDENT.fullmatch(name):
            rej(f"function name outside the slice: {name!r} (ASCII identifiers only)", d)
        if name.lower().startswith(RESERVED_PREFIX):
            rej(f"function name {name} uses the reserved prefix {RESERVED_PREFIX}", d)
        if len(name) > MAX_NAME:
            rej(f"function name longer than {MAX_NAME} characters: {name}", d)
        if name.lower() in hacktool.builtins():
            rej(f"function name {name} is a builtin of the pinned HHVM (HHVM: Cannot redeclare)", d)
        if name.lower() in (n.lower() for n in self.funcs):
            rej(f"function {name} declared twice", d)
        params = []
        for p in items(h["function_parameter_list"]):
            if p.get("kind") != "parameter_declaration":
                rej("a parameter outside the slice", p)
            for f in ("parameter_attribute", "parameter_visibility", "parameter_optional",
                      "parameter_call_convention", "parameter_named", "parameter_readonly",
                      "parameter_pre_ellipsis", "parameter_ellipsis", "parameter_default_value",
                      "parameter_parameter_end"):
                if not is_missing(p[f]):
                    rej(f"a parameter with {f.removeprefix('parameter_').replace('_', ' ')}", p)
            if is_missing(p["parameter_type"]):
                rej("a parameter without a type", p)
            pn = self.var_name(p["parameter_name"])
            params.append((pn, parse_type(p["parameter_type"], "parameter")))
        if len(params) > MAX_ITEMS:
            rej(f"more than {MAX_ITEMS} parameters", d)
        if is_missing(h["function_type"]):
            rej("a function without a return type", d)
        ret = parse_type(h["function_type"], "return")
        if d["function_body"].get("kind") != "compound_statement":
            rej("a function without a body", d)
        self.funcs[name] = Func(name, d, params, ret)

    def var_name(self, n) -> str:
        t = tok(n)
        if n.get("kind") == "variable":
            t = tok(n["variable_expression"])
        if t is None or t["kind"] != "variable":
            rej("a variable expected", n)
        v = t["text"]
        if not VAR.fullmatch(v):
            rej(f"variable name outside the slice: {v!r}", n)
        if v in ("$this", "$_"):
            rej(f"the special variable {v}", n)
        return v

    # -- pass 1 (`emit` False): locals, their kinds (joined to a fixpoint) and the
    # call graph; pass 2: the emission, with every check again.
    def translate_all(self) -> list[str]:
        for f in self.funcs.values():
            self.collect(f)
        self.check_calls()
        self.emit = True
        out = []
        for f in self.funcs.values():
            self.cur = f
            self.params = {p for p, _ in f.params}
            f.nodes = 0
            body = self.stmt(f.node["function_body"])
            params = ", ".join(f"({f.slots[p]}, {lean_ty(k)})" for p, k in f.params)
            out.append(f"{{ name := {lean_module.lean_str(f.name)}, params := [{params}], "
                       f"ret := {lean_ty(f.ret)}, body := {body} }}")
        self.check_calls()   # with the node counts of this pass
        return out

    def collect(self, f: Func):
        for p, k in f.params:
            if p in f.slots:
                rej(f"parameter {p} declared twice", f.node)
            f.slots[p] = len(f.slots)
            f.kinds[p] = k
        self.cur = f
        self.params = {p for p, _ in f.params}
        # Assigned locals: kinds joined to a fixpoint (kinds only grow).
        for _ in range(8):
            before = dict(f.kinds)
            self.emit = False
            self.stmt(f.node["function_body"])
            if f.kinds == before:
                break
        else:
            rej("local types do not settle", f.node)
        if len(f.slots) > MAX_LOCALS:
            rej(f"more than {MAX_LOCALS} locals in {f.name}", f.node)

    def check_calls(self):
        # No recursion (a cycle in the call graph), and the call-path weight bound.
        weight = {n: len(f.slots) + f.nodes + FRAME_EXTRA for n, f in self.funcs.items()}
        state: dict[str, int] = {}
        best: dict[str, int] = {}
        for root in self.funcs:
            if root in state:
                continue
            stack = [(root, iter(sorted(self.funcs[root].calls)))]
            state[root] = 1
            while stack:
                n, it = stack[-1]
                nxt = next(it, None)
                if nxt is None:
                    best[n] = weight[n] + max((best[c] for c in self.funcs[n].calls), default=0)
                    state[n] = 2
                    stack.pop()
                    continue
                if state.get(nxt) == 1:
                    rej(f"recursion (a cycle in the call graph through {nxt})")
                if nxt not in state:
                    state[nxt] = 1
                    stack.append((nxt, iter(sorted(self.funcs[nxt].calls))))
        top = max(best.values())
        if top > STACK_BUDGET:
            rej(f"a call path heavier than the stack bound ({top} > {STACK_BUDGET}: README, Limits)")

    # -- locals
    def slot(self, v: str, n) -> int:
        f = self.cur
        if v not in f.slots:
            f.slots[v] = len(f.slots)
        return f.slots[v]

    def assign_kind(self, v: str, k, n):
        if k == VOID:
            rej("the result of a void function used as a value", n)
        f = self.cur
        if v in self.params:
            k0 = dict(f.params)[v]
            if join(k0, k, n) != k0:
                rej(f"assignment of a {kind_str(k)} to the {kind_str(k0)} parameter {v}", n)
            return
        f.kinds[v] = join(f.kinds.get(v), k, n)

    def local_kind(self, v: str, n):
        k = self.cur.kinds.get(v)
        if k is None:
            if self.emit:
                rej(f"local {v} read before any assignment", n)
            return None
        return k

    # -- statements
    def stmt(self, n) -> str:
        self.cur.nodes += 1 if self.emit else 0
        k = n.get("kind")
        if k == "compound_statement":
            return "(.block [" + ", ".join(self.stmt(s) for s in items(n["compound_statements"])) + "])"
        if k == "expression_statement":
            if is_missing(n["expression_statement_expression"]):
                return ".skip"
            return self.simple(n["expression_statement_expression"])
        if k == "if_statement":
            c = self.cond(n["if_condition"])
            t = self.stmt(n["if_statement"])
            e = ".skip"
            if not is_missing(n["if_else_clause"]):
                e = self.stmt(n["if_else_clause"]["else_statement"])
            return f"(.ite {c} {t} {e})"
        if k == "while_statement":
            c = self.cond(n["while_condition"])
            return f"(.loop (some {c}) .skip {self.stmt(n['while_body'])})"
        if k == "for_statement":
            init = [self.simple(e) for e in items(n["for_initializer"])]
            ctl = items(n["for_control"])
            if len(ctl) > 1:
                rej("a for condition with more than one expression", n)
            c = f"(some {self.cond(ctl[0])})" if ctl else "none"
            post = [self.simple(e) for e in items(n["for_end_of_loop"])]
            body = self.stmt(n["for_body"])
            return f"(.block [{', '.join(init)}{', ' if init else ''}(.loop {c} (.block [{', '.join(post)}]) {body})])"
        if k == "break_statement":
            return ".brk"
        if k == "continue_statement":
            return ".cont"
        if k == "return_statement":
            if is_missing(n["return_expression"]):
                if self.cur.ret != VOID:
                    rej("return without a value in a non-void function", n)
                return "(.ret none)"
            e, ek = self.expr(n["return_expression"])
            if self.cur.ret == VOID:
                rej("a void function returning a value", n)
            return f"(.ret (some {e}))"
        if k == "throw_statement":
            return self.throw(n["throw_expression"])
        rej(f"statement outside the slice: {k}", n)

    def throw(self, n) -> str:
        if n.get("kind") != "object_creation_expression":
            rej("throw of other than `new C(...)`", n)
        c = n["object_creation_object"]
        if c.get("kind") != "constructor_call":
            rej("throw of other than `new C(...)`", n)
        ct = c["constructor_call_type"]
        cls = tok_text(ct["simple_type_specifier"]) if ct.get("kind") == "simple_type_specifier" else None
        if cls is None or tok(ct["simple_type_specifier"])["kind"] != "name":
            rej("exception class outside the slice (a plain class name expected)", n)
        if cls not in EXCEPTIONS:
            rej(f"exception class outside the slice: {cls}", n)
        args = items(c["constructor_call_argument_list"])
        if is_missing(c["constructor_call_left_paren"]):
            rej("`new C` without parentheses", n)
        if len(args) > 1:
            rej("an exception constructor with more than a message", n)
        for a in args:
            lit = a.get("kind") == "literal" and tok(a["literal_expression"])
            if not lit or lit["kind"] != "single_quoted_string_literal" or not MESSAGE.fullmatch(lit["text"]):
                rej("an exception message other than a plain single-quoted literal", a)
        return f"(.throw {lean_module.lean_str(cls)})"

    def simple(self, n) -> str:
        """An expression statement: assignment, increment, or a call."""
        k = n.get("kind")
        if k == "binary_expression":
            op = tok_text(n["binary_operator"])
            lhs, rhs = n["binary_left_operand"], n["binary_right_operand"]
            if op == "=":
                return self.assign(lhs, rhs, n)
            if op in ("+=", "-="):
                v = self.var_name(lhs)
                if v not in self.cur.slots and self.emit:
                    rej(f"local {v} read before any assignment", n)
                lk = self.local_kind(v, n) if v not in self.params else dict(self.cur.params)[v]
                e, ek = self.expr(rhs)
                self.need(ek, INTISH, rhs, f"the operand of {op}")
                if lk is not None:
                    self.need(lk, INTISH, lhs, f"the target of {op}")
                self.assign_kind(v, INT, n)
                s = self.slot(v, n)
                return f"(.assign {s} (.bin .{'add' if op == '+=' else 'sub'} (.var {s}) {e}))"
            rej(f"an expression statement with operator {op}", n)
        if k in ("postfix_unary_expression", "prefix_unary_expression"):
            pre = k == "prefix_unary_expression"
            op = tok_text(n["prefix_unary_operator" if pre else "postfix_unary_operator"])
            if op not in ("++", "--"):
                rej(f"an expression statement with unary {op}", n)
            v = self.var_name(n["prefix_unary_operand" if pre else "postfix_unary_operand"])
            lk = self.local_kind(v, n) if v not in self.params else dict(self.cur.params)[v]
            if lk is not None:
                self.need(lk, INTISH, n, f"the operand of {op}")
            self.assign_kind(v, INT, n)
            s = self.slot(v, n)
            return f"(.assign {s} (.bin .{'add' if op == '++' else 'sub'} (.var {s}) (.const (.int 1))))"
        if k == "function_call_expression":
            e, ek = self.expr(n)
            return f"(.expr {e})"
        if k == "parenthesized_expression":
            rej("a parenthesized expression statement", n)
        rej(f"an expression statement outside the slice: {k}", n)

    def assign(self, lhs, rhs, n) -> str:
        k = lhs.get("kind")
        if k == "variable":
            v = self.var_name(lhs)
            e, ek = self.expr(rhs)
            self.assign_kind(v, ek, n)
            return f"(.assign {self.slot(v, n)} {e})"
        if k == "subscript_expression":
            v = self.var_name(lhs["subscript_receiver"]) if lhs["subscript_receiver"].get("kind") == "variable" \
                else rej("an element store into other than a local", lhs)
            vk = self.local_kind(v, n) if v not in self.params else dict(self.cur.params)[v]
            if vk is not None and vk != VEC:
                rej(f"an element store into a {kind_str(vk)}", lhs)
            if is_missing(lhs["subscript_index"]):
                e, ek = self.expr(rhs)
                self.need(ek, (INT,), rhs, "a vec element")
                return f"(.append {self.slot(v, n)} {e})"
            i, ik = self.expr(lhs["subscript_index"])
            self.need(ik, INTISH, lhs["subscript_index"], "an index")
            e, ek = self.expr(rhs)
            self.need(ek, (INT,), rhs, "a vec element")
            return f"(.setIndex {self.slot(v, n)} {i} {e})"
        if k == "list_expression":
            e, ek = self.expr(rhs)
            ms = items(lhs["list_members"])
            if ek is not None and (not is_tuple(ek) or len(ek[1]) != len(ms)):
                rej("list() of other than a tuple of the same arity", n)
            slots = []
            for j, m in enumerate(ms):
                if is_missing(m) or m.get("kind") != "variable":
                    rej("list() with other than variables", lhs)
                v = self.var_name(m)
                if ek is not None:
                    self.assign_kind(v, ek[1][j], n)
                slots.append(f"some {self.slot(v, n)}")
            if len(set(slots)) != len(slots):
                rej("list() naming a variable twice", lhs)
            return f"(.destructure [{', '.join(slots)}] {e})"
        rej(f"assignment to {k}", n)

    def need(self, k, allowed, n, what: str):
        if k is not None and k not in allowed:
            rej(f"{what} of type {kind_str(k)} (the slice has no coercions)", n)

    def cond(self, n) -> str:
        e, k = self.expr(n)
        self.need(k, (BOOL,), n, "a condition")
        return e

    # -- expressions: (lean, kind)
    def expr(self, n):
        if self.emit:
            self.cur.nodes += 1
        k = n.get("kind")
        t = tok(n)
        if t is not None:
            if t["kind"] == "name" and t["text"] in ("PHP_INT_MAX", "PHP_INT_MIN"):
                return f"(.const (.int ({INT_MAX if t['text'] == 'PHP_INT_MAX' else INT_MIN})))", INT
            if t["kind"] == "null":
                if t["text"] != "null":
                    rej(f"null spelled {t['text']}", n)
                return "(.const .null)", NULL
            rej(f"a name outside the slice: {t['text']}", n)
        if k == "qualified_name":
            parts = [tok_text(p) for p in items(n["qualified_name_parts"])]
            if len(parts) == 2 and not parts[0] and parts[1] in ("PHP_INT_MAX", "PHP_INT_MIN"):
                return f"(.const (.int ({INT_MAX if parts[1] == 'PHP_INT_MAX' else INT_MIN})))", INT
            rej(f"a qualified name outside the slice: {'/'.join(p or '' for p in parts)}", n)
        if k == "literal":
            lt = tok(n["literal_expression"])
            if lt["kind"] == "decimal_literal":
                if not DECIMAL.fullmatch(lt["text"]) or int(lt["text"]) > INT_MAX:
                    rej(f"integer literal outside the slice: {lt['text']}", n)
                return f"(.const (.int {int(lt['text'])}))", INT
            if lt["kind"] == "boolean_literal":
                if lt["text"] not in ("true", "false"):
                    rej(f"boolean literal spelled {lt['text']}", n)
                return f"(.const (.bool {lt['text']}))", BOOL
            if lt["kind"] == "null":
                if lt["text"] != "null":
                    rej(f"null spelled {lt['text']}", n)
                return "(.const .null)", NULL
            rej(f"literal outside the slice: {lt['text']}", n)
        if k == "variable":
            v = self.var_name(n)
            if v in self.params:
                return f"(.var {self.cur.slots[v]})", dict(self.cur.params)[v]
            kk = self.local_kind(v, n)
            return f"(.var {self.slot(v, n)})", kk
        if k == "parenthesized_expression":
            return self.expr(n["parenthesized_expression_expression"])
        if k == "binary_expression":
            return self.binary(n)
        if k == "prefix_unary_expression":
            op = tok_text(n["prefix_unary_operator"])
            e, ek = self.expr(n["prefix_unary_operand"])
            if op == "-":
                self.need(ek, INTISH, n, "the operand of unary -")
                return f"(.neg {e})", INT
            if op == "!":
                self.need(ek, (BOOL,), n, "the operand of !")
                return f"(.not {e})", BOOL
            rej(f"unary {op} in an expression (increments are statements)", n)
        if k == "postfix_unary_expression":
            rej("an increment in an expression (increments are statements)", n)
        if k == "conditional_expression":
            if is_missing(n["conditional_consequence"]):
                rej("the short ternary ?:", n)
            c = self.cond(n["conditional_test"])
            a, ak = self.expr(n["conditional_consequence"])
            b, bk = self.expr(n["conditional_alternative"])
            return f"(.cond {c} {a} {b})", join(ak, bk, n)
        if k == "vector_intrinsic_expression":
            if not is_missing(n["vector_intrinsic_explicit_type"]):
                rej("a vec literal with an explicit type", n)
            es = []
            for m in self.args(n["vector_intrinsic_members"], n):
                e, ek = self.expr(m)
                self.need(ek, (INT,), m, "a vec element")
                es.append(e)
            return f"(.vec [{', '.join(es)}])", VEC
        if k == "tuple_expression":
            if not is_missing(n["tuple_expression_ellipsis"]):
                rej("a tuple with a splat", n)
            es, ks = [], []
            for m in self.args(n["tuple_expression_items"], n):
                e, ek = self.expr(m)
                if is_tuple(ek) or ek == VOID:
                    rej("a tuple element of type " + kind_str(ek), m)
                es.append(e)
                ks.append(ek)
            return f"(.vec [{', '.join(es)}])", tuple_kind(ks) if None not in ks else None
        if k == "subscript_expression":
            if is_missing(n["subscript_index"]):
                rej("`$v[]` read", n)
            a, ak = self.expr(n["subscript_receiver"])
            ix = n["subscript_index"]
            if is_tuple(ak):
                lt = ix.get("kind") == "literal" and tok(ix["literal_expression"])
                if not lt or lt["kind"] != "decimal_literal" or not DECIMAL.fullmatch(lt["text"]) \
                        or int(lt["text"]) >= len(ak[1]):
                    rej("a tuple index other than a literal within its arity", n)
                return f"(.index {a} (.const (.int {int(lt['text'])})))", ak[1][int(lt["text"])]
            if ak is not None and ak != VEC:
                rej(f"indexing a {kind_str(ak)}", n)
            i, ik = self.expr(ix)
            self.need(ik, INTISH, ix, "an index")
            return f"(.index {a} {i})", INT if ak is not None else None
        if k == "cast_expression":
            ct = tok_text(n["cast_type"])
            op = n["cast_operand"]
            if ct != "int" or op.get("kind") != "function_call_expression" or tok_text(op["function_call_receiver"]) != "min":
                rej("a cast other than (int)min(...)", n)
            if self.emit:
                self.cur.nodes += 1
            es = []
            margs = self.args(op["function_call_argument_list"], op)
            if len(margs) < 2:
                rej("min with fewer than two arguments", n)
            for m in margs:
                e, ek = self.expr(m)
                self.need(ek, (INT,), m, "an argument of min")
                es.append(e)
            return f"(.min [{', '.join(es)}])", INT
        if k == "function_call_expression":
            return self.call(n)
        rej(f"expression outside the slice: {k}", n)

    def args(self, lst, n) -> list:
        ms = items(lst)
        if len(ms) > MAX_ITEMS:
            rej(f"more than {MAX_ITEMS} elements or arguments", n)
        return ms

    def binary(self, n):
        op = tok_text(n["binary_operator"])
        if op in ("=", "+=", "-="):
            rej("an assignment in an expression (assignments are statements)", n)
        a, ak = self.expr(n["binary_left_operand"])
        b, bk = self.expr(n["binary_right_operand"])
        if op in ("&&", "||"):
            self.need(ak, (BOOL,), n, f"an operand of {op}")
            self.need(bk, (BOOL,), n, f"an operand of {op}")
            return f"(.{'and' if op == '&&' else 'or'} {a} {b})", BOOL
        if op in ("===", "!=="):
            if VOID in (ak, bk):
                rej("a void result compared", n)
            return f"(.bin .{'eq' if op == '===' else 'ne'} {a} {b})", BOOL
        ops = {"+": "add", "-": "sub", "<": "lt", "<=": "le", ">": "gt", ">=": "ge"}
        if op in ops:
            self.need(ak, INTISH, n, f"an operand of {op}")
            self.need(bk, INTISH, n, f"an operand of {op}")
            return f"(.bin .{ops[op]} {a} {b})", INT if op in "+-" else BOOL
        rej(f"binary operator outside the slice: {op}", n)

    def call(self, n):
        if not is_missing(n["function_call_type_args"]):
            rej("a call with type arguments", n)
        r = n["function_call_receiver"]
        args = self.args(n["function_call_argument_list"], n)
        for a in args:
            if a.get("kind") in ("decorated_expression", "named_argument"):
                rej("a call with inout, splat or named arguments", a)
        if tok(r) is not None:
            name = tok_text(r)
            if tok(r)["kind"] != "name":
                rej(f"a call of {name}", n)
            if name == "min":
                rej("min outside (int)min(...)", n)
            if name not in self.funcs:
                rej(f"a call of a function outside the slice: {name}", n)
            f = self.funcs[name]
            self.cur.calls.add(name)
            if len(args) != len(f.params):
                rej(f"a call of {name} with {len(args)} arguments for {len(f.params)} parameters", n)
            es = []
            for a, (_, pk) in zip(args, f.params):
                e, ek = self.expr(a)
                ok = {INT: (INT, NINT), NINT: (INT, NINT, NULL), BOOL: (BOOL,), VEC: (VEC,)}[pk]
                self.need(ek, ok, a, f"an argument for a {kind_str(pk)} parameter")
                es.append(e)
            return f"(.call {lean_module.lean_str(name)} [{', '.join(es)}])", f.ret
        if r.get("kind") != "qualified_name":
            rej("a call of other than a named function", n)
        parts = [tok_text(p) for p in items(r["qualified_name_parts"])]
        if len(parts) != 2 or parts[0] not in self.uses:
            shown = "/".join(p or "" for p in parts)
            rej(f"a call of a function outside the slice: {shown}", n)
        q = parts[0] + "\\" + parts[1]
        ev = [self.expr(a) for a in args]
        if q == "C\\count":
            if len(ev) != 1:
                rej("C\\count with other than one argument", n)
            self.need(ev[0][1], (VEC,), n, "the argument of C\\count")
            return f"(.count {ev[0][0]})", INT
        if q == "Vec\\slice":
            if len(ev) not in (2, 3):
                rej("Vec\\slice with other than two or three arguments", n)
            self.need(ev[0][1], (VEC,), n, "the vec of Vec\\slice")
            self.need(ev[1][1], INTISH, n, "the offset of Vec\\slice")
            ln = "none"
            if len(ev) == 3:
                self.need(ev[2][1], (INT, NINT, NULL), n, "the length of Vec\\slice")
                ln = f"(some {ev[2][0]})"
            return f"(.slice {ev[0][0]} {ev[1][0]} {ln})", VEC
        if q == "Vec\\concat":
            if not ev:
                rej("Vec\\concat without arguments", n)
            for e, ek in ev:
                self.need(ek, (VEC,), n, "an argument of Vec\\concat")
            return f"(.concat [{', '.join(e for e, _ in ev)}])", VEC
        rej(f"a call of a function outside the slice: {q}", n)


def translate(path: str, module: str) -> str:
    src = open(path, "rb").read()
    check_raw(src)
    try:
        tree = hacktool.parse(path)
    except hacktool.TooDeep:
        rej("nesting too deep for the frontend's JSON decoder")
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    walk_kinds(tree["parse_tree"], hacktool.schema())
    ok, msg = hacktool.lint(path)
    if not ok:
        rej("does not compile (hhvm -l): " + (msg.splitlines() or ["?"])[-1][:200])
    ok, msg = hacktool.typecheck(src.decode("ascii"))
    if not ok:   # an error or a warning: the typechecker must be silent
        errs = [l for l in msg.splitlines() if not l.startswith((" ", "\t", "ERROR", "WARN"))]
        rej("does not typecheck (hh_server): " + (errs[0] if errs else msg.splitlines()[0])[:200])
    t = Translator(tree)
    t.emit = False
    funcs = t.translate_all()
    out = lean_module.render(module, os.path.basename(path), "hack2lhl.py", funcs,
                             imports="Hack.Semantics.Interp", opens="Hack")
    head = f"namespace {module}\n"
    return out.replace(head, MAX_REC_DEPTH + head, 1)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--module", required=True)
    a = ap.parse_args()
    # A toolchain that is not the pin is a named error (exit 1), never a
    # rejection. A pinned tool that runs and gives no verdict (a timeout, a
    # crash, a nonzero exit without a verdict) rejects the program, naming the
    # tool and the reason (exit 3). Anything else is a frontend bug (exit 1).
    try:
        hacktool.hhvm(), hacktool.hh_parse(), hacktool.hh_server()
        print(translate(a.src, a.module))
    except hacktool.ToolchainError as e:
        print("ERROR toolchain not the pin (oracle.toml): " + " ".join(str(e).split()), file=sys.stderr)
        sys.exit(1)
    except hacktool.ToolFailure as e:
        print("REJECT " + " ".join(str(e).split()), file=sys.stderr)
        sys.exit(3)
    except Reject as e:
        print("REJECT " + " ".join(str(e).split()), file=sys.stderr)
        sys.exit(3)


if __name__ == "__main__":
    main()
