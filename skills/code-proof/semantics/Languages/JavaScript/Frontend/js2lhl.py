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

"""Translate a strict-mode JavaScript file's functions into the Lean JavaScript
slice (`Languages/JavaScript/Semantics/Syntax.lean`).

    js2lhl.py --src FILE.js --module NS > out.lean

Compile first: the pinned Node (`oracle.toml`; `$LEANSEM_NODE`, default `node`,
checked by its sha256) must accept the file (`node --check` on a `.cjs` copy, with
the oracle's environment), so its early errors (duplicate parameters, `let`
redeclaration, strict-mode errors) are rejections. Then the pinned Acorn
(`acorn_dump.cjs`; the directory `$LEANSEM_NODE_DEPS` holding `node_modules/acorn`) gives
the ESTree, and every node kind, operator and declaration kind is classified in
`NODES`, `OPERATORS` and `DECL_KINDS` below and in `FEATURES.md`; any other, or a
rejected one, is a rejection naming the construct and its line (fail-closed).

Names are resolved statically, which is sound because of what the slice admits:

- the file starts with the directive "use strict" and is otherwise only function
  declarations (no module-level bindings, no `var`, no nested functions, no
  closures), so a function's names are its parameters and its `let`/`const`
  bindings, resolved by block scoping;
- any other name must be a module function (called, never a value), `undefined`,
  `Math` (in `Math.min`) or an error class (in `throw new C(...)`); a binding or
  function with one of those names, or with a name the oracle's CommonJS wrapper
  defines (`module`, `exports`, `require`, ...), is rejected, so the names keep
  their meaning;
- assignment to a `const` binding, to an undeclared name (an implicit global) or
  to a module function is rejected; recursion (a cycle in the call graph) is
  rejected, and so is a call path heavier than STACK_WEIGHT (check_stack), so no
  run reaches V8's stack limit (measured bound, README "Limits").
Standard library only, plus the pinned Node and Acorn.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "Core", "Frontend"))
import lean_module  # noqa: E402
sys.path.insert(0, HERE)
import jstypes  # noqa: E402

PIN = tomllib.load(open(os.path.join(HERE, "..", "oracle.toml"), "rb"))
MAX_SAFE = 2 ** 53 - 1

MODELLED, STRUCTURAL, PATTERN, REJECTED = "modelled", "structural", "pattern", "rejected"
# Every ESTree node type of the pinned Acorn (`acorn.d.ts`: every `type: "..."`):
# its verdict. The features test checks this table against acorn.d.ts and FEATURES.md.
NODES: dict[str, str] = {
    "Program": PATTERN, "FunctionDeclaration": PATTERN, "Identifier": MODELLED,
    "Literal": PATTERN, "ExpressionStatement": PATTERN, "BlockStatement": MODELLED,
    "EmptyStatement": MODELLED, "ReturnStatement": MODELLED, "BreakStatement": PATTERN,
    "ContinueStatement": PATTERN, "IfStatement": MODELLED, "ThrowStatement": PATTERN,
    "WhileStatement": MODELLED, "ForStatement": PATTERN, "VariableDeclaration": PATTERN,
    "VariableDeclarator": PATTERN, "ArrayExpression": PATTERN, "UnaryExpression": PATTERN,
    "UpdateExpression": PATTERN, "BinaryExpression": PATTERN, "AssignmentExpression": PATTERN,
    "LogicalExpression": PATTERN, "MemberExpression": PATTERN, "ConditionalExpression": MODELLED,
    "CallExpression": PATTERN, "NewExpression": PATTERN, "ArrayPattern": PATTERN,
    "SpreadElement": PATTERN,
    # Comments are not nodes of the tree (no `onComment`); listed by acorn.d.ts.
    "Line": STRUCTURAL, "Block": STRUCTURAL,
}
REJECT_REASON: dict[str, str] = {
    "DebuggerStatement": "debugger", "WithStatement": "with",
    "LabeledStatement": "labels", "SwitchStatement": "switch", "SwitchCase": "switch",
    "TryStatement": "try", "CatchClause": "try", "DoWhileStatement": "do-while loops",
    "ForInStatement": "for-in loops", "ForOfStatement": "for-of loops",
    "ThisExpression": "this", "ObjectExpression": "objects", "Property": "objects",
    "ObjectPattern": "object destructuring", "FunctionExpression": "function expressions (closures)",
    "ArrowFunctionExpression": "arrow functions (closures)", "SequenceExpression": "the comma operator",
    "YieldExpression": "generators", "AwaitExpression": "async functions",
    "TemplateLiteral": "template literals (strings)", "TaggedTemplateExpression": "template literals (strings)",
    "TemplateElement": "template literals (strings)", "ClassDeclaration": "classes",
    "ClassExpression": "classes", "ClassBody": "classes", "MethodDefinition": "classes",
    "PropertyDefinition": "classes", "PrivateIdentifier": "classes", "StaticBlock": "classes",
    "Super": "classes", "MetaProperty": "new.target and import.meta",
    "ChainExpression": "optional chaining", "ImportExpression": "modules (import)",
    "ImportDeclaration": "modules (import)", "ImportSpecifier": "modules (import)",
    "ImportDefaultSpecifier": "modules (import)", "ImportNamespaceSpecifier": "modules (import)",
    "ImportAttribute": "modules (import)", "ExportNamedDeclaration": "modules (export)",
    "ExportSpecifier": "modules (export)", "ExportDefaultDeclaration": "modules (export)",
    "ExportAllDeclaration": "modules (export)", "RestElement": "rest elements",
    "AssignmentPattern": "default values", "ParenthesizedExpression": "not produced (preserveParens is off)",
}
for _k in REJECT_REASON:
    NODES.setdefault(_k, REJECTED)

# Every operator of acorn.d.ts's operator types, by type: the slice's meaning or None.
BINOPS = {"+": "add", "-": "sub", "<": "lt", "<=": "le", ">": "gt", ">=": "ge",
          "===": "seq", "!==": "sne"}
UNOPS = {"-": "neg", "!": "not"}
LOGOPS = {"&&": "and", "||": "or"}
OP_REASON = {
    "==": "== (loose equality; use ===)", "!=": "!= (loose inequality; use !==)",
    "*": "* (non-integer Number results)", "/": "/ (division, doubles)", "%": "% (doubles)",
    "**": "** (doubles)", "<<": "bitwise operators (int32)", ">>": "bitwise operators (int32)",
    ">>>": "bitwise operators (uint32)", "|": "bitwise operators (int32)",
    "^": "bitwise operators (int32)", "&": "bitwise operators (int32)", "in": "in (properties)",
    "instanceof": "instanceof (prototypes)", "unary +": "unary + (ToNumber)",
    "~": "bitwise operators (int32)", "typeof": "typeof (strings)", "void": "void",
    "delete": "delete (holes)", "??": "?? (nullish coalescing)",
}
# AssignmentExpression and UpdateExpression: only in statement position (and a
# `for` update), on a `let` binding or parameter.
ASSIGNOPS = {"=": None, "+=": "add", "-=": "sub"}
UPDATEOPS = {"++": "add", "--": "sub"}
OPERATORS: dict[str, dict[str, str]] = {
    "BinaryOperator": {**{o: MODELLED for o in BINOPS},
                       **{o: REJECTED for o in ["==", "!=", "<<", ">>", ">>>", "*", "/", "%", "|", "^", "&", "in", "instanceof", "**"]}},
    "UnaryOperator": {"-": MODELLED, "!": MODELLED, "+": REJECTED, "~": REJECTED,
                      "typeof": REJECTED, "void": REJECTED, "delete": REJECTED},
    "LogicalOperator": {"&&": MODELLED, "||": MODELLED, "??": REJECTED},
    "AssignmentOperator": {**{o: PATTERN for o in ASSIGNOPS},
                           **{o: REJECTED for o in ["*=", "/=", "%=", "<<=", ">>=", ">>>=", "|=", "^=", "&=", "**=", "||=", "&&=", "??="]}},
    "UpdateOperator": {"++": PATTERN, "--": PATTERN},
}
DECL_KINDS = {"let": MODELLED, "const": MODELLED, "var": REJECTED, "using": REJECTED,
              "await using": REJECTED}

ERROR_CLASSES = {"RangeError", "TypeError", "Error"}
METHODS = {"slice", "concat", "push"}
# Names with a fixed meaning in the slice, or defined by the CommonJS wrapper the
# oracle runs the program in: never bound or declared by the program.
RESERVED = {"undefined", "Math", "NaN", "Infinity", "module", "exports", "require",
            "__filename", "__dirname", "globalThis", "arguments", "eval"} | ERROR_CLASSES | \
    {"ReferenceError"}


# The stack bound (`Translator.check_stack`): node count + overhead per frame,
# summed along the heaviest call path.
FRAME_OVERHEAD = 32
STACK_WEIGHT = 20000


class Reject(Exception):
    pass


def line(n: dict) -> object:
    return (n.get("loc") or {}).get("line", "?")


def node_bin() -> str:
    exe = os.environ.get("LEANSEM_NODE", "node")
    p = shutil.which(exe) or exe
    have = hashlib.sha256(open(os.path.realpath(p), "rb").read()).hexdigest()
    if have != PIN["binary_sha256"]:
        raise SystemExit(f"js2lhl: node at {p} has sha256 {have}, not the pinned {PIN['binary_sha256']}")
    return p


def node_deps() -> str:
    """`$LEANSEM_NODE_DEPS`: the directory holding the pinned `node_modules/acorn`."""
    d = os.environ.get("LEANSEM_NODE_DEPS", "")
    if not d:
        raise SystemExit("js2lhl: set LEANSEM_NODE_DEPS to the directory holding node_modules/acorn")
    return d


def check_and_parse(path: str) -> dict:
    """`node --check` on a `.cjs` copy (compile first), then Acorn's ESTree."""
    node = node_bin()
    env = dict(PIN.get("env", {}))
    with tempfile.TemporaryDirectory(prefix="js2lhl-") as d:
        p = os.path.join(d, "prog.cjs")
        shutil.copyfile(path, p)
        r = subprocess.run([node, "--check", p], capture_output=True, text=True, env=env, cwd=d)
        if r.returncode != 0:
            msg = next((x for x in r.stderr.splitlines() if "Error" in x), r.stderr.strip()[-200:])
            raise Reject(f"node --check: {msg}")
    r = subprocess.run([node, os.path.join(HERE, "acorn_dump.cjs"), node_deps(), path],
                       capture_output=True, text=True, env=env)
    if r.returncode == 3:
        raise Reject(r.stderr.strip().removeprefix("REJECT "))
    if r.returncode != 0:
        raise RuntimeError(f"acorn_dump failed: {r.stderr}")
    return json.loads(r.stdout)


# The deepest ESTree nesting translated (the translator recurses on the tree).
MAX_NESTING = 200


def walk(n: object):
    """Every node under `n` (iterative: no Python recursion limit)."""
    stack = [n]
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            if "type" in x:
                yield x
            stack.extend(v for k, v in x.items() if k != "loc")
        elif isinstance(x, list):
            stack.extend(reversed(x))


def check_nesting(tree: dict) -> None:
    stack = [(tree, 0)]
    while stack:
        x, d = stack.pop()
        if isinstance(x, dict):
            if "type" in x:
                d += 1
                if d > MAX_NESTING:
                    raise Reject(f"line {line(x)}: syntax nested deeper than {MAX_NESTING} nodes")
            stack.extend((v, d) for k, v in x.items() if k != "loc")
        elif isinstance(x, list):
            stack.extend((v, d) for v in x)


def check_kinds(tree: dict) -> None:
    for n in walk(tree):
        k = n["type"]
        v = NODES.get(k)
        if v is None:
            raise Reject(f"line {line(n)}: unclassified node {k}")
        if v == REJECTED:
            raise Reject(f"line {line(n)}: {REJECT_REASON[k]} ({k})")
        op = n.get("operator")
        if op is not None:
            key = "unary " + op if k == "UnaryExpression" and op == "+" else op
            if (k == "BinaryExpression" and op not in BINOPS) or (k == "UnaryExpression" and op not in UNOPS) \
                    or (k == "LogicalExpression" and op not in LOGOPS):
                raise Reject(f"line {line(n)}: operator {OP_REASON.get(key, op)}")
            if k == "AssignmentExpression" and op not in ASSIGNOPS:
                raise Reject(f"line {line(n)}: compound assignment {op}")
        if k == "VariableDeclaration" and DECL_KINDS.get(n["kind"]) != MODELLED:
            raise Reject(f"line {line(n)}: {n['kind']} declarations")


class Translator:
    def __init__(self, tree: dict) -> None:
        # Every global of the pinned Node (acorn_dump.cjs, `globalThis`):
        # `Number`, `Math`, `Object`, ... keep their meaning.
        self.reserved = RESERVED | set(tree["lhlGlobals"])
        body = tree["body"]
        if not body or body[0].get("directive") != "use strict":
            raise Reject("line 1: the file must start with the directive \"use strict\" (strict mode only)")
        self.funcs: dict[str, dict] = {}
        for s in body[1:]:
            if s["type"] == "ExpressionStatement" and s.get("directive") is not None:
                raise Reject(f"line {line(s)}: directive {s['directive']!r}")
            if s["type"] != "FunctionDeclaration":
                raise Reject(f"line {line(s)}: module-level statement {s['type']}")
            name = s["id"]["name"]
            if s["async"] or s["generator"]:
                raise Reject(f"line {line(s)}: async functions and generators")
            if name in self.reserved or name.startswith("__lhl"):
                raise Reject(f"line {line(s)}: function {name} shadows a reserved name")
            if name in self.funcs:
                raise Reject(f"line {line(s)}: function {name} declared twice")
            self.funcs[name] = s
        self.graph: dict[str, set[str]] = {f: set() for f in self.funcs}

    # -- scopes -------------------------------------------------------------
    def declare(self, scope: dict, idn: dict, const: bool) -> int:
        x = idn["name"]
        if x in self.reserved or x in self.funcs or x.startswith("__lhl"):
            raise Reject(f"line {line(idn)}: binding {x} shadows a function or reserved name")
        if x in scope:
            raise Reject(f"line {line(idn)}: {x} declared twice in one scope")
        slot = self.next_slot
        self.next_slot += 1
        scope[x] = slot
        self.const[slot] = const
        return slot

    def lookup(self, x: str, n: dict) -> int | None:
        for scope in reversed(self.scopes):
            if x in scope:
                return scope[x]
        return None

    def block_decls(self, stmts: list[dict]) -> dict:
        """The `let`/`const` bindings declared directly in a statement list."""
        scope: dict = {}
        for s in stmts:
            if s["type"] == "VariableDeclaration":
                for d in s["declarations"]:
                    for idn in self.pattern_ids(d["id"]):
                        self.declare(scope, idn, s["kind"] == "const")
            elif s["type"] == "FunctionDeclaration":
                raise Reject(f"line {line(s)}: nested function declarations")
        return scope

    def pattern_ids(self, p: dict) -> list[dict]:
        if p["type"] == "Identifier":
            return [p]
        if p["type"] == "ArrayPattern":
            if any(e is None or e["type"] != "Identifier" for e in p["elements"]):
                raise Reject(f"line {line(p)}: array pattern other than plain names (holes, nesting)")
            return p["elements"]
        raise Reject(f"line {line(p)}: binding pattern {p['type']}")

    # -- functions ----------------------------------------------------------
    # The translation is an IR of tuples mirroring `Syntax.lean` (rendered by
    # `render_stmt`/`render_expr`), so that `Typer` can check it.
    def func(self, fn: dict) -> tuple[str, list[int], tuple]:
        self.cur = fn["id"]["name"]
        self.next_slot = 0
        self.const: dict[int, bool] = {}
        params: dict = {}
        for p in fn["params"]:
            if p["type"] != "Identifier":
                raise Reject(f"line {line(p)}: parameters other than plain names")
            self.declare(params, p, False)
        self.scopes = [params]
        stmts = fn["body"]["body"]
        for s in stmts:
            if s["type"] == "ExpressionStatement" and s.get("directive") is not None:
                raise Reject(f"line {line(s)}: function-level directive {s['directive']!r}")
        body = self.block(stmts)
        return self.cur, list(params.values()), body

    def block(self, stmts: list[dict]) -> tuple:
        scope = self.block_decls(stmts)
        self.scopes.append(scope)
        out = [self.stmt(s) for s in stmts]
        self.scopes.pop()
        return ("block", list(scope.values()), out)

    def sub(self, s: dict) -> tuple:
        """A statement in a sub-statement position (an `if` branch, a loop body)."""
        if s["type"] == "VariableDeclaration":
            raise Reject(f"line {line(s)}: lexical declaration outside a block")
        if s["type"] == "BlockStatement":
            return self.block(s["body"])
        return self.stmt(s)

    def stmt(self, s: dict) -> tuple:  # noqa: C901
        t = s["type"]
        if t == "EmptyStatement":
            return ("skip",)
        if t == "BlockStatement":
            return self.block(s["body"])
        if t == "VariableDeclaration":
            out = []
            for d in s["declarations"]:
                if d["id"]["type"] == "Identifier":
                    slot = self.lookup(d["id"]["name"], d)
                    init = ("const", ("undef",)) if d["init"] is None else self.expr(d["init"])
                    out.append(("decl", slot, init))
                else:
                    slots = [self.lookup(i["name"], i) for i in self.pattern_ids(d["id"])]
                    out.append(("destr", True, slots, self.expr(d["init"])))
            return out[0] if len(out) == 1 else ("block", [], out)
        if t == "ExpressionStatement":
            return self.expr_stmt(s["expression"])
        if t == "ReturnStatement":
            return ("ret", None if s["argument"] is None else self.expr(s["argument"]))
        if t == "IfStatement":
            alt = ("skip",) if s["alternate"] is None else self.sub(s["alternate"])
            return ("ite", self.expr(s["test"]), self.sub(s["consequent"]), alt)
        if t == "WhileStatement":
            return ("while", self.expr(s["test"]), self.sub(s["body"]), ("skip",))
        if t == "ForStatement":
            return self.for_stmt(s)
        if t in ("BreakStatement", "ContinueStatement"):
            if s["label"] is not None:
                raise Reject(f"line {line(s)}: labels")
            return ("brk",) if t == "BreakStatement" else ("cont",)
        if t == "ThrowStatement":
            a = s["argument"]
            if a["type"] != "NewExpression" or a["callee"]["type"] != "Identifier" \
                    or a["callee"]["name"] not in ERROR_CLASSES:
                raise Reject(f"line {line(s)}: throw of something other than new RangeError/TypeError/Error")
            args = a["arguments"]
            if len(args) > 1 or (args and not (args[0]["type"] == "Literal" and args[0]["kind"] == "string")):
                raise Reject(f"line {line(s)}: error constructor arguments other than one string literal")
            return ("throw", a["callee"]["name"])
        raise Reject(f"line {line(s)}: statement {t}")

    def for_stmt(self, s: dict) -> tuple:
        init = s["init"]
        scope: dict = {}
        if init is not None and init["type"] == "VariableDeclaration":
            scope = self.block_decls([init])
        self.scopes.append(scope)
        if init is None:
            first = ("skip",)
        elif init["type"] == "VariableDeclaration":
            first = self.stmt(init)
        else:
            first = self.expr_stmt(init)
        test = ("const", ("bool", True)) if s["test"] is None else self.expr(s["test"])
        step = ("skip",) if s["update"] is None else self.expr_stmt(s["update"])
        body = self.sub(s["body"])
        self.scopes.pop()
        # No closures in the slice, so the per-iteration copies of the loop's `let`
        # bindings (spec 14.7.4.4 CreatePerIterationEnvironment) are unobservable.
        return ("block", list(scope.values()), [first, ("while", test, body, step)])

    def target_slot(self, idn: dict) -> int:
        if idn["type"] != "Identifier":
            raise Reject(f"line {line(idn)}: assignment target {idn['type']}")
        slot = self.lookup(idn["name"], idn)
        if slot is None:
            raise Reject(f"line {line(idn)}: assignment to {idn['name']}, not a local binding (implicit global)")
        if self.const[slot]:
            raise Reject(f"line {line(idn)}: assignment to a const binding {idn['name']}")
        return slot

    def expr_stmt(self, e: dict) -> tuple:
        """An expression statement: assignments and updates are statements here."""
        if e["type"] == "AssignmentExpression":
            if e["left"]["type"] == "ArrayPattern":
                if e["operator"] != "=":
                    raise Reject(f"line {line(e)}: compound assignment to a pattern")
                slots = [self.target_slot(i) for i in self.pattern_ids(e["left"])]
                return ("destr", False, slots, self.expr(e["right"]))
            x = self.target_slot(e["left"])
            op = ASSIGNOPS[e["operator"]]
            rhs = self.expr(e["right"])
            # `x op= e`: x is read before e is evaluated (spec 13.15.2 step 1-2).
            return ("assign", x, rhs if op is None else ("bin", op, ("var", x), rhs, line(e)))
        if e["type"] == "UpdateExpression":
            x = self.target_slot(e["argument"])
            return ("assign", x, ("bin", UPDATEOPS[e["operator"]], ("var", x), ("const", ("num", 1)), line(e)))
        return ("expr", self.expr(e))

    def expr(self, e: dict) -> tuple:  # noqa: C901
        t = e["type"]
        if t == "Literal":
            # By the literal's kind (acorn_dump.cjs, typeof before JSON), never
            # by its JSON value: Infinity and NaN serialise as null.
            kind = e["kind"]
            if kind in ("regex", "bigint"):
                raise Reject(f"line {line(e)}: {'regular expression' if kind == 'regex' else 'BigInt'} literals")
            if kind == "null" and e["raw"] == "null":
                return ("const", ("null",))
            if kind == "boolean" and e["raw"] in ("true", "false"):
                return ("const", ("bool", e["raw"] == "true"))
            if kind == "string":
                raise Reject(f"line {line(e)}: string literals (outside an error constructor)")
            if kind != "number":
                raise Reject(f"line {line(e)}: literal {e['raw'][:40]} of kind {kind}")
            raw = e["raw"]
            # The raw text, not Acorn's (already rounded) double.
            # Pattern and digit count first: never int() on unbounded text
            # (Python refuses over 4300 digits). 2^53 - 1 has 16 digits.
            if not re.fullmatch(r"0|[1-9][0-9]*", raw):
                raise Reject(f"line {line(e)}: numeric literal {raw[:40]} (only decimal integers)")
            if len(raw) > len(str(MAX_SAFE)) or int(raw) > MAX_SAFE:
                raise Reject(f"line {line(e)}: numeric literal {raw[:40]} beyond 2^53 - 1 (unsafe integer)")
            return ("const", ("num", int(raw)))
        if t == "Identifier":
            x = e["name"]
            slot = self.lookup(x, e)
            if slot is not None:
                return ("var", slot)
            if x == "undefined":
                return ("const", ("undef",))
            if x in self.funcs:
                raise Reject(f"line {line(e)}: function {x} used as a value")
            raise Reject(f"line {line(e)}: name {x} is not declared (or not a value in the slice)")
        if t == "BinaryExpression":
            return ("bin", BINOPS[e["operator"]], self.expr(e["left"]), self.expr(e["right"]), line(e))
        if t == "UnaryExpression":
            return ("un", UNOPS[e["operator"]], self.expr(e["argument"]), line(e))
        if t == "LogicalExpression":
            return (LOGOPS[e["operator"]], self.expr(e["left"]), self.expr(e["right"]))
        if t == "ConditionalExpression":
            return ("cond", self.expr(e["test"]), self.expr(e["consequent"]), self.expr(e["alternate"]))
        if t == "ArrayExpression":
            if any(x is None for x in e["elements"]):
                raise Reject(f"line {line(e)}: array holes")
            if any(x["type"] == "SpreadElement" for x in e["elements"]):
                raise Reject(f"line {line(e)}: spread in an array literal")
            return ("mkArr", [self.expr(x) for x in e["elements"]])
        if t == "MemberExpression":
            if e["optional"]:
                raise Reject(f"line {line(e)}: optional chaining")
            if e["computed"]:
                return ("index", self.expr(e["object"]), self.expr(e["property"]), line(e))
            if e["property"]["name"] == "length":
                return ("length", self.expr(e["object"]))
            raise Reject(f"line {line(e)}: property {e['property']['name']} (only .length, and method calls)")
        if t == "CallExpression":
            return self.call(e)
        if t in ("AssignmentExpression", "UpdateExpression"):
            raise Reject(f"line {line(e)}: {t} used as a value (only as a statement)")
        if t == "NewExpression":
            raise Reject(f"line {line(e)}: new outside throw")
        raise Reject(f"line {line(e)}: expression {t}")

    def call(self, e: dict) -> tuple:
        if e["optional"]:
            raise Reject(f"line {line(e)}: optional chaining")
        c, args = e["callee"], e["arguments"]
        spread = [a["type"] == "SpreadElement" for a in args]

        def plain() -> list:
            if any(spread):
                raise Reject(f"line {line(e)}: spread arguments (only in push)")
            return [self.expr(a) for a in args]

        if c["type"] == "Identifier":
            f = c["name"]
            if self.lookup(f, c) is not None:
                raise Reject(f"line {line(e)}: call of a local binding")
            if f not in self.funcs:
                raise Reject(f"line {line(e)}: call of {f}, not a function declared in the file")
            self.graph[self.cur].add(f)
            return ("call", f, plain(), line(e))
        if c["type"] == "MemberExpression" and not c["computed"] and not c["optional"]:
            m = c["property"]["name"]
            o = c["object"]
            if o["type"] == "Identifier" and o["name"] == "Math" and self.lookup("Math", o) is None:
                if m != "min":
                    raise Reject(f"line {line(e)}: Math.{m} (only Math.min)")
                if not args:
                    raise Reject(f"line {line(e)}: Math.min() without arguments (Infinity)")
                return ("min", plain(), line(e))
            if m in ("slice", "concat"):
                return (m, self.expr(o), plain(), line(e))
            if m == "push":
                return ("push", self.expr(o), [(sp, self.expr(a["argument"] if sp else a)) for sp, a in zip(spread, args)])
            raise Reject(f"line {line(e)}: method {m} (only slice, concat, push, Math.min)")
        raise Reject(f"line {line(e)}: call of a {c['type']}")

    def check_recursion(self) -> list[str]:
        """Reject a cycle in the call graph; return the functions callees first
        (iterative depth-first search: no Python recursion limit)."""
        state: dict[str, int] = {}
        order: list[str] = []
        for root in self.funcs:
            if root in state:
                continue
            state[root] = 1
            stack = [(root, iter(sorted(self.graph[root])))]
            while stack:
                f, it = stack[-1]
                g = next(it, None)
                if g is None:
                    state[f] = 2
                    order.append(f)
                    stack.pop()
                elif state.get(g) == 1:
                    path = [h for h, _ in stack] + [g]
                    raise Reject(f"recursion {' -> '.join(path[path.index(g):])} (V8's stack limit is not modelled)")
                elif g not in state:
                    state[g] = 1
                    stack.append((g, iter(sorted(self.graph[g]))))
        return order

    def check_stack(self, order: list[str]) -> None:
        """Reject a program whose heaviest call path may exhaust V8's stack. The
        weight of a path is the sum, over its functions, of the function's ESTree
        node count plus FRAME_OVERHEAD (a frame's registers grow with its code).
        Measured under the pinned Node (README, "Limits"): every chain shape up to
        weight 60 000 with a final push(...65536 elements) runs; a chain of
        200-parameter frames fails at weight 78 000. STACK_WEIGHT is a quarter of
        that. `order` lists callees before callers (check_recursion)."""
        weight: dict[str, int] = {}
        for f in order:
            size = sum(1 for _ in walk(self.funcs[f]))
            weight[f] = size + FRAME_OVERHEAD + max((weight[g] for g in self.graph[f]), default=0)
            if weight[f] > STACK_WEIGHT:
                raise Reject(f"call path from {f} of stack weight {weight[f]} > {STACK_WEIGHT} "
                             "(deep call chains may exhaust V8's stack, not modelled)")

    def run(self) -> list[str]:
        out = [self.func(fn) for fn in self.funcs.values()]
        order = self.check_recursion()
        self.check_stack(order)
        try:
            sigs = jstypes.check_program(out, order)
        except jstypes.TypeReject as e:
            raise Reject(str(e))
        return [f"  {{ name := {lean_module.lean_str(f)}, params := {ps}, sig := {jstypes.render_sig(sigs[f])},\n"
                f"    body := {jstypes.render_stmt(body)} }}" for f, ps, body in out]


def translate(path: str, module: str) -> str:
    tree = check_and_parse(path)
    check_nesting(tree)
    check_kinds(tree)
    t = Translator(tree)
    return lean_module.render(module, os.path.basename(path), "js2lhl.py", t.run(),
                              imports="JavaScript.Semantics.Interp", opens="Js")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--module", required=True)
    a = ap.parse_args()
    # The translator recurses on the tree, at most MAX_NESTING nodes deep
    # (check_nesting), a few Python frames per node.
    sys.setrecursionlimit(20 * MAX_NESTING + 1000)
    # Exit 3 only for a deliberate rejection, as one line `REJECT <reason>`; any
    # other exception is a frontend bug (exit 1, an `error` in the drivers).
    try:
        print(translate(a.src, a.module))
    except Reject as e:
        print("REJECT " + " ".join(str(e).split()), file=sys.stderr)
        sys.exit(3)


if __name__ == "__main__":
    main()
