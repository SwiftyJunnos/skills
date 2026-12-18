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

"""Translate a Python module's functions into the Lean Python slice
(`Languages/Python/Semantics/Syntax.lean`).

    py2lhl.py --src FILE.py --module NS [--func NAME ...] > out.lean
    py2lhl.py --src FILE.py --report-all [--json] [--func NAME ...]

Parses with CPython's own `ast` module. Normal translation runs under the pinned
interpreter (`Languages/Python/oracle.toml`; the version is checked). Every AST
node kind is classified in `NODES` below and in `FEATURES.md`; a node of any
other kind, or of a kind whose verdict is `rejected`, is a hard error naming the
construct and its line (fail-closed). Without `--func`, every module-level
function is translated; with it, the reach set of the named functions (module-
wide checks in `Translator.__init__` still run over the whole module body).

`--report-all` walks the module and requested functions (or reach set) and
collects every rejection without stopping at the first. It skips the
`oracle.toml` interpreter-version gate (it only classifies ASTs and emits no
Lean) and reports both the running and pinned builds. Its overall `translates`
boolean agrees with whether normal translation succeeds for the same `--func`
roots.

Exit codes:
- `0`: translation succeeded (normal mode) or `translates` is `true` (`--report-all`)
- `3`: deliberate rejection (normal mode writes `REJECT <reason>` to stderr;
  `--report-all` emits the report with `translates: false`)
- `2`: CLI usage error (`argparse`)
- `1`: internal frontend error (unhandled exception with traceback)

`--report-all --json` schema:
- `file` (`str`): basename of `--src`
- `interpreter` (`object`):
  - `running` (`str`): running CPython version
  - `pinned` (`list[str]`): pinned versions from `oracle.toml`
  - `is_pinned` (`bool`): whether `running` is in `pinned`
- `translates` (`bool`): `true` iff normal translation succeeds for the requested roots
- `module_rejections` (`list[Rejection]`): module-level rejections, plus module-
  wide `__init__`/compile rejections from functions outside the `--func` reach set
- `functions` (`list[FunctionReport]`): per-function reports for the requested
  functions (and their reach set):
  - `name` (`str`): function name
  - `line` (`int`): 1-based definition line
  - `translates` (`bool`): `true` iff `rejections` is empty
  - `rejections` (`list[Rejection]`): rejections attributed to this function
- `totals` (`object`):
  - `functions_translating` (`int`)
  - `functions_total` (`int`)
  - `module_rejections` (`int`)
  - `function_rejections` (`int`)
  - `distinct_constructs` (`list[str]`): sorted unique `construct` names
- `Rejection` (`object`):
  - `line` (`int | null`): 1-based line number, or `null` if not tied to a line
  - `construct` (`str`): stable AST node or category name (e.g. `FloorDiv`, `Call`)
  - `reason` (`str`): human-readable rejection message

Names are resolved statically, which is sound because of what the slice admits:

- the module body is only `def` statements and a docstring, so module globals are
  exactly the functions and are never rebound;
- `global`, `nonlocal`, nested functions, classes, lambdas and comprehensions
  are rejected, so a function's locals are the names it binds (parameters and
  assignment targets), anywhere in its body (Python's scoping rule);
- a name that is not local must be a module function (called), a builtin of the
  slice (called), or a builtin exception class (raised); anything else is
  rejected, including a module function used as a value, and a module function
  named like a builtin or a builtin exception (it would shadow it).
The program must first compile under the pinned CPython (`compile`), so its
compile-time errors (`break` outside a loop, duplicate parameters) are rejected.
Standard library only.
"""

from __future__ import annotations

import argparse
import ast
import json
import os
import sys
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
# The emitter shared with the other frontends (`Core/Frontend/lean_module.py`).
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "Core", "Frontend"))
import lean_module  # noqa: E402
ORACLE = os.path.join(HERE, "..", "oracle.toml")

# Every concrete `ast` node class of the pinned CPython: its verdict. The
# features test checks this table against the interpreter's `ast` module and
# against FEATURES.md.
MODELLED, STRUCTURAL, PATTERN, REJECTED = "modelled", "structural", "pattern", "rejected"
NODES: dict[str, str] = {
    # module and function structure
    "Module": STRUCTURAL, "FunctionDef": PATTERN, "arguments": PATTERN, "arg": PATTERN,
    "Load": STRUCTURAL, "Store": STRUCTURAL,
    # statements
    "Return": MODELLED, "Assign": MODELLED, "AugAssign": PATTERN, "While": MODELLED,
    "If": MODELLED, "Raise": PATTERN, "Expr": MODELLED, "Pass": MODELLED,
    "Break": MODELLED, "Continue": MODELLED,
    # expressions
    "BoolOp": MODELLED, "And": MODELLED, "Or": MODELLED,
    "BinOp": MODELLED, "Add": MODELLED, "Sub": MODELLED, "Mult": MODELLED,
    "UnaryOp": MODELLED, "USub": MODELLED, "UAdd": MODELLED, "Not": MODELLED,
    "IfExp": MODELLED, "Compare": MODELLED,
    "Eq": MODELLED, "NotEq": MODELLED, "Lt": MODELLED, "LtE": MODELLED,
    "Gt": MODELLED, "GtE": MODELLED, "Is": MODELLED, "IsNot": MODELLED,
    "Call": PATTERN, "Constant": MODELLED, "Subscript": MODELLED, "Slice": PATTERN,
    "Name": MODELLED, "List": MODELLED, "Tuple": MODELLED,
}
REJECT_REASON: dict[str, str] = {
    "AsyncFunctionDef": "async functions", "ClassDef": "classes",
    "Delete": "del", "AnnAssign": "annotated assignment", "For": "for loops",
    "AsyncFor": "async for", "With": "with", "AsyncWith": "async with",
    "Match": "match", "Try": "try", "TryStar": "try/except*", "Assert": "assert",
    "Import": "import", "ImportFrom": "import", "Global": "global",
    "Nonlocal": "nonlocal", "NamedExpr": "the walrus operator", "Lambda": "lambda",
    "Dict": "dict displays", "Set": "set displays", "ListComp": "comprehensions",
    "SetComp": "comprehensions", "DictComp": "comprehensions",
    "GeneratorExp": "generator expressions", "Await": "await", "Yield": "generators",
    "YieldFrom": "generators", "FormattedValue": "f-strings", "JoinedStr": "f-strings",
    "Attribute": "attribute access (methods, modules)", "Starred": "starred expressions",
    "Div": "true division (float)", "FloorDiv": "floor division", "Mod": "%",
    "Pow": "**", "LShift": "<<", "RShift": ">>", "BitOr": "|", "BitXor": "^",
    "BitAnd": "&", "MatMult": "@", "Invert": "~", "In": "in", "NotIn": "not in",
    "comprehension": "comprehensions", "ExceptHandler": "try", "keyword": "keyword arguments",
    "alias": "import", "withitem": "with", "match_case": "match",
    "MatchValue": "match", "MatchSingleton": "match", "MatchSequence": "match",
    "MatchMapping": "match", "MatchClass": "match", "MatchStar": "match",
    "MatchAs": "match", "MatchOr": "match", "TypeIgnore": "type comments",
    "TypeVar": "type parameters", "ParamSpec": "type parameters",
    "TypeVarTuple": "type parameters", "TypeAlias": "type aliases",
    "Interactive": "not a module", "Expression": "not a module",
    "FunctionType": "not a module", "Del": "del",
    # Deprecated compatibility classes: `ast.parse` never produces them in 3.12.
    "AugLoad": "deprecated node", "AugStore": "deprecated node", "ExtSlice": "deprecated node",
    "Index": "deprecated node", "Param": "deprecated node", "Suite": "deprecated node",
    "_ast_Ellipsis": "deprecated node",
}
for _k in REJECT_REASON:
    NODES.setdefault(_k, REJECTED)

BUILTINS = {"len", "min"}
EXCEPTIONS = {"ValueError", "TypeError", "IndexError"}
BINOPS = {"Add": "add", "Sub": "sub", "Mult": "mul"}
CMPOPS = {"Lt": "lt", "LtE": "le", "Gt": "gt", "GtE": "ge", "Eq": "eq",
          "NotEq": "ne", "Is": "is", "IsNot": "isNot"}
UNOPS = {"USub": "neg", "UAdd": "pos", "Not": "not"}
# Syntactic sub-nodes whose rejection reason is identical to their enclosing
# rejected construct; suppressed in `--report-all` so one construct is not
# reported twice on the same node.
SUB_NODES = {
    "alias", "Del", "FormattedValue", "comprehension", "withitem",
    "ExceptHandler", "match_case", "MatchValue", "MatchSingleton",
    "MatchSequence", "MatchMapping", "MatchClass", "MatchStar",
    "MatchAs", "MatchOr",
}


class Reject(Exception):
    pass


def pinned_builds() -> list[str]:
    pin = tomllib.load(open(ORACLE, "rb"))
    return list(pin["builds"])


def check_interpreter() -> None:
    builds = pinned_builds()
    have = sys.version.split()[0]
    if have not in builds:
        raise SystemExit(f"py2lhl: interpreter {have} is not a pinned build {builds}")


# Lean string literals: the shared encoder (exact code points, Lean escapes only).
lean_str = lean_module.lean_str


def lean_int(z: int) -> str:
    return str(z) if z >= 0 else f"({z})"


def bound_names(fn: ast.FunctionDef, include_extra: bool = False) -> list[str]:
    """Parameters, then assignment targets in source order: the function's locals."""
    if include_extra:
        a = fn.args
        names = [p.arg for p in (*a.posonlyargs, *a.args, *a.kwonlyargs)]
        if a.vararg:
            names.append(a.vararg.arg)
        if a.kwarg:
            names.append(a.kwarg.arg)
    else:
        names = [a.arg for a in fn.args.args]

    def add(t: ast.AST) -> None:
        if isinstance(t, ast.Name):
            if t.id not in names:
                names.append(t.id)
        elif isinstance(t, (ast.Tuple, ast.List)):
            for e in t.elts:
                add(e)
        elif include_extra and isinstance(t, ast.Starred):
            add(t.value)

    for n in ast.walk(fn):
        if isinstance(n, ast.Assign):
            for t in n.targets:
                add(t)
        elif isinstance(n, ast.AugAssign):
            add(n.target)
        elif include_extra:
            if isinstance(n, (ast.For, ast.AsyncFor)):
                add(n.target)
            elif isinstance(n, ast.AnnAssign):
                add(n.target)
            elif isinstance(n, (ast.With, ast.AsyncWith)):
                for item in n.items:
                    if item.optional_vars is not None:
                        add(item.optional_vars)
            elif isinstance(n, ast.ExceptHandler) and n.name:
                if n.name not in names:
                    names.append(n.name)
    return names


class Translator:
    def __init__(self, tree: ast.Module, *, collect: bool = False) -> None:
        self.collect = collect
        self._rejections: list[dict[str, object]] = []
        self.module_rejections: list[dict[str, object]] = []
        self.funcs: dict[str, ast.FunctionDef] = {}
        self.all_funcs: list[tuple[ast.FunctionDef, list[dict[str, object]]]] = []
        for i, s in enumerate(tree.body):
            if not collect:
                self.check(s)
            if isinstance(s, ast.FunctionDef):
                fn_rejs: list[dict[str, object]] = []
                if collect:
                    self._rejections = fn_rejs
                if s.name in self.funcs:
                    self._reject(s.lineno, "duplicate function", f"function {s.name} defined twice")
                elif s.name in BUILTINS or s.name in EXCEPTIONS:
                    # The module function would shadow the builtin for every
                    # call or `raise` of that name: refused, so a builtin name
                    # always means the builtin.
                    self._reject(s.lineno, "shadowing builtin",
                                 f"function {s.name} shadows a builtin name")
                else:
                    self.funcs[s.name] = s
                if collect:
                    self.all_funcs.append((s, fn_rejs))
            elif i == 0 and isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant) \
                    and isinstance(s.value.value, str):
                pass  # module docstring
            else:
                if collect:
                    self._rejections = self.module_rejections
                    self.check(s)
                if NODES.get(type(s).__name__) not in (REJECTED, None):
                    self._reject(s.lineno, f"module-level {type(s).__name__}",
                                 f"module-level statement {type(s).__name__}")
        self._rejections = self.module_rejections
        self.calls: list[str] = []

    def _reject(self, line: int | None, construct: str, reason: str) -> None:
        if not self.collect:
            if line is None:
                raise Reject(reason)
            raise Reject(f"line {line}: {reason}")
        entry = {"line": line, "construct": construct, "reason": reason}
        if entry not in self._rejections:
            self._rejections.append(entry)

    def check(self, n: ast.AST) -> None:
        """Every node in `n` has a kind that is not rejected."""
        def walk(m: ast.AST, enclosing_line: int | None, enclosing_reason: str | None) -> None:
            line = getattr(m, "lineno", None)
            if line is None:
                line = enclosing_line
            k = type(m).__name__
            v = NODES.get(k)
            next_reason = enclosing_reason
            if v is None:
                self._reject(line, k, f"unclassified node {k}")
            elif v == REJECTED:
                reason = REJECT_REASON[k]
                if not (self.collect and k in SUB_NODES and reason == enclosing_reason):
                    self._reject(line, k, f"{reason} ({k})")
                next_reason = reason
            for child in ast.iter_child_nodes(m):
                walk(child, line, next_reason)

        walk(n, getattr(n, "lineno", None), None)

    # -- functions ---------------------------------------------------------
    def func(self, fn: ast.FunctionDef) -> str:
        a = fn.args
        if fn.decorator_list:
            self._reject(fn.lineno, "decorators", "decorators")
        if a.posonlyargs or a.vararg or a.kwonlyargs or a.kwarg or a.defaults or a.kw_defaults:
            self._reject(fn.lineno, "non-positional parameters",
                         "parameters other than plain positional ones")
        has_ann = bool(
            fn.returns
            or any(p.annotation for p in (*a.posonlyargs, *a.args, *a.kwonlyargs))
            or (a.vararg and a.vararg.annotation)
            or (a.kwarg and a.kwarg.annotation)
        )
        if has_ann:
            self._reject(fn.lineno, "annotations", "annotations")
        if getattr(fn, "type_params", None):
            self._reject(fn.lineno, "type parameters", "type parameters")
        self.slots = {x: i for i, x in enumerate(bound_names(fn, include_extra=self.collect))}
        for x in self.slots:
            if x in self.funcs or x in BUILTINS or x in EXCEPTIONS:
                self._reject(fn.lineno, "shadowing global or builtin",
                             f"local {x} shadows a global or builtin name")
        params = [self.slots[p.arg] for p in a.args]
        body = self.block(fn.body)
        return (f"  {{ name := {lean_str(fn.name)}, params := {params},\n"
                f"    body := {body} }}")

    def block(self, ss: list[ast.stmt]) -> str:
        return "(.block [" + ", ".join(self.stmt(s) for s in ss) + "])"

    def _walk_rejected_stmt(self, s: ast.stmt) -> None:
        if isinstance(s, (ast.For, ast.AsyncFor)):
            self.expr(s.iter)
            self.block(s.body)
            self.block(s.orelse)
        elif isinstance(s, (ast.With, ast.AsyncWith)):
            for item in s.items:
                self.expr(item.context_expr)
            self.block(s.body)
        elif isinstance(s, (ast.Try, ast.TryStar)):
            self.block(s.body)
            for h in s.handlers:
                self.block(h.body)
            self.block(s.orelse)
            self.block(s.finalbody)
        elif isinstance(s, ast.Match):
            self.expr(s.subject)
            for c in s.cases:
                if c.guard is not None:
                    self.expr(c.guard)
                self.block(c.body)
        elif isinstance(s, ast.AnnAssign):
            if s.value is not None:
                self.expr(s.value)
        elif isinstance(s, ast.Assert):
            self.expr(s.test)
            if s.msg is not None:
                self.expr(s.msg)

    def stmt(self, s: ast.stmt) -> str:  # noqa: C901
        line = s.lineno
        if isinstance(s, ast.Pass):
            return ".pass"
        if isinstance(s, ast.Break):
            return ".brk"
        if isinstance(s, ast.Continue):
            return ".cont"
        if isinstance(s, ast.Expr):
            return f"(.expr {self.expr(s.value)})"
        if isinstance(s, ast.Return):
            return "(.ret none)" if s.value is None else f"(.ret (some {self.expr(s.value)}))"
        if isinstance(s, ast.Assign):
            if len(s.targets) != 1:
                self._reject(line, "chained assignment", "chained assignment")
                for t in s.targets:
                    self.target(t)
                self.expr(s.value)
                return ""
            return f"(.assign {self.target(s.targets[0])} {self.expr(s.value)})"
        if isinstance(s, ast.AugAssign):
            if not isinstance(s.target, ast.Name) or not isinstance(s.op, ast.Add):
                if isinstance(s.target, ast.Name) and NODES.get(type(s.op).__name__) in (REJECTED, None):
                    # Operator already rejected by `check()`.
                    if not self.collect:
                        self._reject(line, "augmented assignment",
                                     "augmented assignment other than `name += e`")
                else:
                    self._reject(line, "augmented assignment",
                                 "augmented assignment other than `name += e`")
                self.expr(s.value)
                return ""
            return f"(.augAdd {self.slots[s.target.id]} {self.expr(s.value)})"
        if isinstance(s, ast.If):
            return f"(.ite {self.expr(s.test)} {self.block(s.body)} {self.block(s.orelse)})"
        if isinstance(s, ast.While):
            if s.orelse:
                self._reject(line, "while-else", "while ... else")
                self.expr(s.test)
                self.block(s.body)
                self.block(s.orelse)
                return ""
            return f"(.while {self.expr(s.test)} {self.block(s.body)})"
        if isinstance(s, ast.Raise):
            if s.cause is not None:
                self._reject(line, "raise-from", "raise ... from")
                self.expr(s.cause)
            e = s.exc
            if isinstance(e, ast.Call) and not e.keywords and isinstance(e.func, ast.Name):
                cls, args = e.func.id, e.args
            elif isinstance(e, ast.Name):
                cls, args = e.id, []
            else:
                self._reject(line, "raise non-builtin",
                             "raise of something other than a builtin exception")
                if e is not None:
                    self.expr(e)
                return ""
            if cls not in EXCEPTIONS or cls in self.slots:
                self._reject(line, "raise non-builtin",
                             f"raise of {cls}, not a builtin exception of the slice")
            return f"(.raise {lean_str(cls)} [{', '.join(self.expr(x) for x in args)}])"
        k = type(s).__name__
        if NODES.get(k) not in (REJECTED, None):
            self._reject(line, f"statement {k}", f"statement {k}")
        if self.collect:
            self._walk_rejected_stmt(s)
            return ""
        raise AssertionError(f"unhandled statement {k}")

    def target(self, t: ast.expr) -> str:
        if isinstance(t, ast.Name):
            return f"(.var {self.slots[t.id]})"
        if isinstance(t, (ast.Tuple, ast.List)):
            return "(.tuple [" + ", ".join(self.target(e) for e in t.elts) + "])"
        k = type(t).__name__
        if NODES.get(k) not in (REJECTED, None):
            self._reject(t.lineno, f"assignment target {k}", f"assignment target {k}")
        if self.collect:
            if isinstance(t, ast.Starred):
                self.target(t.value)
            elif isinstance(t, ast.Subscript):
                self.expr(t.value)
                if not isinstance(t.slice, ast.Slice):
                    self.expr(t.slice)
            return ""
        raise AssertionError(f"unhandled target {k}")

    def expr(self, e: ast.expr) -> str:  # noqa: C901
        line = getattr(e, "lineno", None)
        if isinstance(e, ast.Constant):
            v = e.value
            if v is None:
                return "(.const .none)"
            if isinstance(v, bool):
                return f"(.const (.bool {'true' if v else 'false'}))"
            if isinstance(v, int):
                return f"(.const (.int {lean_int(v)}))"
            if isinstance(v, str):
                try:
                    v.encode("utf-8")
                except UnicodeEncodeError:
                    # Lean's `String` holds Unicode scalar values only.
                    self._reject(line, "lone surrogate", "str constant with a lone surrogate")
                    return ""
                return f"(.const (.str {lean_str(v)}))"
            self._reject(line, f"constant {type(v).__name__}",
                         f"constant of type {type(v).__name__}")
            return ""
        if isinstance(e, ast.Name):
            if e.id in self.slots:
                return f"(.var {self.slots[e.id]})"
            self._reject(line, "non-local name",
                         f"name {e.id} is not a local (globals and builtins only as callees)")
            return ""
        if isinstance(e, ast.BinOp):
            op = BINOPS.get(type(e.op).__name__)
            if op is None:
                if NODES.get(type(e.op).__name__) not in (REJECTED, None):
                    self._reject(line, type(e.op).__name__, f"operator {type(e.op).__name__}")
                if self.collect:
                    self.expr(e.left)
                    self.expr(e.right)
                    return ""
            return f"(.bin .{op} {self.expr(e.left)} {self.expr(e.right)})"
        if isinstance(e, ast.UnaryOp):
            op = UNOPS.get(type(e.op).__name__)
            if op is None:
                if NODES.get(type(e.op).__name__) not in (REJECTED, None):
                    self._reject(line, type(e.op).__name__, f"unary operator {type(e.op).__name__}")
                if self.collect:
                    self.expr(e.operand)
                    return ""
            return f"(.un .{op} {self.expr(e.operand)})"
        if isinstance(e, ast.BoolOp):
            k = "and" if isinstance(e.op, ast.And) else "or"
            out = self.expr(e.values[-1])
            for v in reversed(e.values[:-1]):
                out = f"(.{k} {self.expr(v)} {out})"
            return out
        if isinstance(e, ast.Compare):
            if len(e.ops) != 1:
                self._reject(line, "chained comparison", "chained comparison")
            op = CMPOPS.get(type(e.ops[0]).__name__)
            if op is None:
                if NODES.get(type(e.ops[0]).__name__) not in (REJECTED, None):
                    self._reject(line, type(e.ops[0]).__name__,
                                 f"comparison operator {type(e.ops[0]).__name__}")
            if self.collect and (len(e.ops) != 1 or op is None):
                self.expr(e.left)
                for c in e.comparators:
                    self.expr(c)
                return ""
            return f"(.cmp .{op} {self.expr(e.left)} {self.expr(e.comparators[0])})"
        if isinstance(e, ast.IfExp):
            return f"(.ifExp {self.expr(e.test)} {self.expr(e.body)} {self.expr(e.orelse)})"
        if isinstance(e, ast.List):
            return "(.mkList [" + ", ".join(self.expr(x) for x in e.elts) + "])"
        if isinstance(e, ast.Tuple):
            return "(.mkTuple [" + ", ".join(self.expr(x) for x in e.elts) + "])"
        if isinstance(e, ast.Subscript):
            s = e.slice
            if isinstance(s, ast.Slice):
                if s.step is not None:
                    self._reject(line, "slice step", "slice with a step")
                    if self.collect:
                        self.expr(s.step)
                lo = "none" if s.lower is None else f"(some {self.expr(s.lower)})"
                hi = "none" if s.upper is None else f"(some {self.expr(s.upper)})"
                return f"(.slice {self.expr(e.value)} {lo} {hi})"
            return f"(.index {self.expr(e.value)} {self.expr(s)})"
        if isinstance(e, ast.Call):
            if e.keywords:
                if not self.collect:
                    self._reject(line, "keyword arguments", "keyword arguments")
                else:
                    for kw in e.keywords:
                        self.expr(kw.value)
            if not isinstance(e.func, ast.Name):
                if NODES.get(type(e.func).__name__) not in (REJECTED, None):
                    self._reject(line, "call of non-name", "call of a non-name")
                if self.collect:
                    self.expr(e.func)
                    for a in e.args:
                        self.expr(a)
                    return ""
            f = e.func.id
            args = ", ".join(self.expr(a) for a in e.args)
            if f in self.slots:
                self._reject(line, "call of a local", "call of a local")
                return ""
            if f in self.funcs:
                if f not in self.calls:
                    self.calls.append(f)
                return f"(.call {lean_str(f)} [{args}])"
            if f in BUILTINS:
                return f"(.builtin {lean_str(f)} [{args}])"
            self._reject(line, "Call",
                         f"call of {f}, neither a module function nor a builtin of the slice")
            return ""
        k = type(e).__name__
        if NODES.get(k) not in (REJECTED, None):
            self._reject(line, f"expression {k}", f"expression {k}")
        if self.collect:
            if isinstance(e, ast.Attribute):
                self.expr(e.value)
            elif isinstance(e, ast.Dict):
                for key in e.keys:
                    if key is not None:
                        self.expr(key)
                for val in e.values:
                    self.expr(val)
            elif isinstance(e, ast.Set):
                for elt in e.elts:
                    self.expr(elt)
            elif isinstance(e, ast.Starred):
                self.expr(e.value)
            elif isinstance(e, ast.Await):
                self.expr(e.value)
            elif isinstance(e, (ast.Yield, ast.YieldFrom)):
                if e.value is not None:
                    self.expr(e.value)
            elif isinstance(e, ast.JoinedStr):
                for val in e.values:
                    if isinstance(val, ast.FormattedValue):
                        self.expr(val.value)
            return ""
        raise AssertionError(f"unhandled expression {k}")

    def run(self, roots: list[str] | None) -> list[str]:
        self.calls = list(roots) if roots else list(self.funcs)
        out, i = [], 0
        while i < len(self.calls):
            name = self.calls[i]
            if name not in self.funcs:
                self._reject(None, "missing function", f"no function {name}")
                i += 1
                continue
            out.append(self.func(self.funcs[name]))
            i += 1
        return out


def report_all(src: str, roots: list[str] | None, name: str) -> dict[str, object]:
    """Walk the module and its functions (or `--func` reach set) and collect
    every rejection without stopping at the first."""
    builds = pinned_builds()
    running = sys.version.split()[0]
    interp_info = {
        "running": running,
        "pinned": builds,
        "is_pinned": running in builds,
    }
    compile_err: SyntaxError | None = None
    try:
        compile(src, name, "exec", dont_inherit=True)
    except SyntaxError as e:
        compile_err = e
    try:
        tree = ast.parse(src, filename=name)
    except SyntaxError as e:
        mod_rejs = [{
            "line": e.lineno,
            "construct": "SyntaxError",
            "reason": " ".join(str(e).split()),
        }]
        return {
            "file": name,
            "interpreter": interp_info,
            "translates": False,
            "module_rejections": mod_rejs,
            "functions": [],
            "totals": {
                "functions_translating": 0,
                "functions_total": 0,
                "module_rejections": len(mod_rejs),
                "function_rejections": 0,
                "distinct_constructs": ["SyntaxError"],
            },
        }

    t = Translator(tree, collect=True)
    func_reports: list[dict[str, object]] = []
    if roots:
        t.calls = list(roots)
        i = 0
        seen: set[int] = set()
        while i < len(t.calls):
            fname = t.calls[i]
            i += 1
            matching = [(fn, rejs) for fn, rejs in t.all_funcs if fn.name == fname]
            if not matching:
                t._rejections = t.module_rejections
                t._reject(None, "missing function", f"no function {fname}")
                continue
            for fn, rejs in matching:
                if id(fn) in seen:
                    continue
                seen.add(id(fn))
                t._rejections = rejs
                t.check(fn)
                t.func(fn)
                func_reports.append({
                    "name": fn.name,
                    "line": fn.lineno,
                    "translates": len(rejs) == 0,
                    "rejections": sorted(rejs, key=lambda r: (r["line"] is None, r["line"] or 0, r["reason"])),
                })
        # Normal `translate(..., roots=...)` still runs `Translator.__init__`
        # (including `check(s)`, duplicate-def, and builtin-shadowing checks)
        # across the entire module body. Surface any such rejections from
        # functions outside the `--func` reach set as module rejections so
        # `--report-all` agrees with normal mode.
        t._rejections = t.module_rejections
        for fn, rejs in t.all_funcs:
            if id(fn) in seen:
                continue
            for r in rejs:
                if r not in t.module_rejections:
                    t.module_rejections.append(r)
            t.check(fn)
    else:
        for fn, rejs in t.all_funcs:
            t._rejections = rejs
            t.check(fn)
            t.func(fn)
            func_reports.append({
                "name": fn.name,
                "line": fn.lineno,
                "translates": len(rejs) == 0,
                "rejections": sorted(rejs, key=lambda r: (r["line"] is None, r["line"] or 0, r["reason"])),
            })

    if compile_err is not None:
        err_entry = {
            "line": compile_err.lineno,
            "construct": "SyntaxError",
            "reason": " ".join(str(compile_err).split()),
        }
        placed = False
        if compile_err.lineno is not None:
            for fn, _ in t.all_funcs:
                end = getattr(fn, "end_lineno", fn.lineno) or fn.lineno
                if fn.lineno <= compile_err.lineno <= end:
                    for fr in func_reports:
                        if fr["name"] == fn.name and fr["line"] == fn.lineno:
                            if err_entry not in fr["rejections"]:
                                fr["rejections"].append(err_entry)
                                fr["rejections"].sort(
                                    key=lambda r: (r["line"] is None, r["line"] or 0, r["reason"])
                                )
                            fr["translates"] = False
                            placed = True
                            break
                    if placed:
                        break
        if not placed and err_entry not in t.module_rejections:
            t.module_rejections.append(err_entry)

    mod_rejs = sorted(
        t.module_rejections,
        key=lambda r: (r["line"] is None, r["line"] or 0, r["reason"]),
    )
    fn_translating = sum(1 for fr in func_reports if fr["translates"])
    fn_total = len(func_reports)
    fn_rej_count = sum(len(fr["rejections"]) for fr in func_reports)
    distinct = sorted(
        {r["construct"] for r in mod_rejs}
        | {r["construct"] for fr in func_reports for r in fr["rejections"]}
    )
    translates = len(mod_rejs) == 0 and fn_translating == fn_total
    return {
        "file": name,
        "interpreter": interp_info,
        "translates": translates,
        "module_rejections": mod_rejs,
        "functions": func_reports,
        "totals": {
            "functions_translating": fn_translating,
            "functions_total": fn_total,
            "module_rejections": len(mod_rejs),
            "function_rejections": fn_rej_count,
            "distinct_constructs": distinct,
        },
    }


def format_report(rep: dict[str, object]) -> str:
    lines: list[str] = []
    interp = rep["interpreter"]
    pinned = ", ".join(interp["pinned"])
    lines.append(f"file: {rep['file']}")
    lines.append(
        f"interpreter: running {interp['running']} (pinned: {pinned}; "
        f"oracle.toml version gate skipped in --report-all)"
    )
    if rep["module_rejections"]:
        lines.append("module:")
        for r in rep["module_rejections"]:
            loc = f"line {r['line']}" if r["line"] is not None else "line ?"
            lines.append(f"  {loc}: {r['reason']}")
    for fr in rep["functions"]:
        if fr["translates"]:
            lines.append(f"function {fr['name']} (line {fr['line']}): translates")
        else:
            rejs = fr["rejections"]
            lines.append(f"function {fr['name']} (line {fr['line']}): {len(rejs)} rejection(s)")
            for r in rejs:
                loc = f"line {r['line']}" if r["line"] is not None else "line ?"
                lines.append(f"  {loc}: {r['reason']}")
    tot = rep["totals"]
    missing = ", ".join(tot["distinct_constructs"]) if tot["distinct_constructs"] else "none"
    lines.append(
        f"summary: functions translating {tot['functions_translating']}/{tot['functions_total']}; "
        f"module rejections: {tot['module_rejections']}; "
        f"distinct constructs missing: {missing}"
    )
    return "\n".join(lines)


def translate(src: str, module: str, roots: list[str] | None, name: str) -> str:
    # CPython's own compile-time checks first (`break` outside a loop, duplicate
    # parameters, `return` outside a function, ...): a program CPython refuses to
    # compile is refused here, with CPython's message.
    compile(src, name, "exec", dont_inherit=True)
    tree = ast.parse(src, filename=name)
    t = Translator(tree)
    return lean_module.render(module, name, "py2lhl.py", t.run(roots),
                              imports="Python.Semantics.Interp", opens="Py")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--module")
    ap.add_argument("--func", action="append")
    ap.add_argument("--report-all", action="store_true",
                    help="list every rejection across the module and functions without translating")
    ap.add_argument("--json", action="store_true",
                    help="with --report-all, emit the report as JSON")
    a = ap.parse_args()
    if a.json and not a.report_all:
        ap.error("--json requires --report-all")
    if not a.report_all and not a.module:
        ap.error("--module is required unless --report-all is set")
    if a.report_all:
        rep = report_all(open(a.src).read(), a.func, os.path.basename(a.src))
        if a.json:
            print(json.dumps(rep, indent=2))
        else:
            print(format_report(rep))
        sys.exit(0 if rep["translates"] else 3)
    check_interpreter()
    # Exit 3 only for a deliberate rejection, as one line `REJECT <reason>`; any
    # other exception is a frontend bug and ends with its traceback (exit 1), an
    # `error` in the drivers, never a rejection.
    try:
        print(translate(open(a.src).read(), a.module, a.func, os.path.basename(a.src)))
    except (Reject, SyntaxError) as e:
        print("REJECT " + " ".join(str(e).split()), file=sys.stderr)
        sys.exit(3)


if __name__ == "__main__":
    main()
