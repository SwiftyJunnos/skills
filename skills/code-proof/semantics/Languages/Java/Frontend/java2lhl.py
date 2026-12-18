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

"""Translate a Java file's static methods into the Lean Java slice
(`Languages/Java/Semantics/Syntax.lean`).

    java2lhl.py --src FILE.java --module NS > out.lean

Compile first: the pinned javac (`oracle.toml`; `$LEANSEM_JDK`, default
the JDK of `java` on PATH, checked against the pin) parses, attributes, flow-checks and
compiles the file (`JavaDump.java`, with the pinned flags); a javac error is a
rejection. The attributed tree is then classified: every `Tree.Kind` has a verdict
in `kinds.py` and `FEATURES.md`; a rejected kind, or a kind outside the shapes
below, is a rejection naming the construct and its line (fail-closed).

What the slice admits (anything else is rejected):

- ASCII identifiers only (`JavaDump.java` rejects any other right after
  parsing, on the names javac resolved);
- one top-level class (no package; imports of `java.util.List` and
  `java.util.ArrayList` only) whose members are static methods (no overloads, no
  fields, no initialisers, no constructors, no nested types other than records)
  and records whose components have slice types and whose bodies are empty;
- the types `int`, `long`, `boolean`, `Long`, `List<Long>`, `ArrayList<Long>` and
  the file's records: every expression's attributed type must be one of them
  (or `null`'s, or `void` for a call in statement position);
- every implicit conversion javac applies (JLS 5: widening, boxing, unboxing,
  numeric promotion, the narrowing of a compound assignment) is emitted
  explicitly from the attributed types; casts only between `int`, `long` and
  `Long`;
- `==`/`!=` between two `Long`s (box identity, which depends on the box cache) is
  rejected; numeric literals are decimal, checked on their raw text;
- calls: the file's static methods, `Math.min(int,int)`, `Math.min(long,long)`,
  the list methods `size get set add(E) addAll(Collection) subList isEmpty`,
  `new ArrayList<>()`, `new ArrayList<>(Collection)`, record constructors and
  accessors; `throw new C()` / `throw new C("...")` for the unchecked
  `java.lang` exception classes in `EXCEPTIONS`;
- recursion (a cycle in the call graph) is rejected, and so is a call chain
  deeper than `MAX_CALL_DEPTH` methods or whose frames (measured from the class
  files, `frame_bytes`) exceed `STACK_BUDGET` bytes: no run reaches the JVM's
  stack limit (`check_calls`; the measurements are in the README, "Limits");
- a source nested deeper than `MAX_DEPTH` tree nodes (rejected by `JavaDump.java`
  right after parsing), with more than `MAX_NODES` tree nodes, a method of more
  than `MAX_METHOD_NODES`, or more than `MAX_METHODS` methods is rejected: the
  translator, the generated Lean and its elaboration stay within measured bounds.
Standard library only, plus the pinned JDK.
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
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "Core", "Frontend"))
sys.path.insert(0, HERE)
import kinds  # noqa: E402
import lean_module  # noqa: E402

PIN = tomllib.load(open(os.path.join(HERE, "..", "oracle.toml"), "rb"))
DUMP = os.path.join(HERE, "JavaDump.java")
INT_MIN, INT_MAX = -2 ** 31, 2 ** 31 - 1
LONG_MIN, LONG_MAX = -2 ** 63, 2 ** 63 - 1
MAX_CALL_DEPTH = 64
# Bounds on the source, measured (README, "Limits"): tree depth (javac's parser,
# Python's recursion, Lean's elaboration), nodes per method (Lean's heartbeats
# per definition), nodes and methods per file (Lean's time on the whole file).
MAX_DEPTH = 1000
MAX_METHOD_NODES = 12000
MAX_NODES = 50000
MAX_METHODS = 128
# The JVM stack (README, "Limits"): a frame is counted as 8 bytes per slot of its
# class file's max_stack + max_locals plus 256 bytes (`frame_bytes`); by that count
# the pinned JVM (default thread stack, ThreadStackSize 1024 KB, -ea -esa)
# overflowed at 883 KB or more in every measurement. A call chain's frames must fit
# in STACK_BUDGET, a quarter of the thread stack, leaving the rest to the oracle's
# reflective call, library code (ArrayList, class loading, exception
# construction) and the estimate's error.
SLOT_BYTES = 8
FRAME_OVERHEAD = 256
STACK_BUDGET = 256 * 1024
EXCEPTIONS = {"IllegalArgumentException", "IllegalStateException", "IndexOutOfBoundsException",
              "NullPointerException", "UnsupportedOperationException", "ArithmeticException",
              "RuntimeException"}
IMPORTS = {"java.util.List", "java.util.ArrayList"}
METHOD_FLAGS = {"static", "private", "public", "protected", "final"}
LONG, LIST, ALIST = "java.lang.Long", "java.util.List<java.lang.Long>", "java.util.ArrayList<java.lang.Long>"
NULLT = "<nulltype>"
NUMERIC = {"int", "long", "Long"}


class Reject(Exception):
    pass


def jdk_home() -> str:
    # <home>/bin/java
    found = shutil.which("java")
    default = os.path.dirname(os.path.dirname(os.path.realpath(found))) if found else ""
    h = os.environ.get("LEANSEM_JDK") or default
    if not h:
        raise SystemExit("java2lhl: no java on PATH: set LEANSEM_JDK to the JDK's home directory")
    return h


def check_jdk(home: str) -> None:
    """The JDK at `home` is the pinned one: its `release` file and the sha256 of
    `bin/java` and `lib/modules`."""
    rel = dict(re.findall(r'^(\w+)="(.*)"$', open(os.path.join(home, "release")).read(), re.M))
    for k, v in PIN["release"].items():
        if rel.get(k) != v:
            raise SystemExit(f"java2lhl: JDK at {home} has {k}={rel.get(k)!r}, not the pinned {v!r}")
    for f, k in (("bin/java", "java_sha256"), ("lib/modules", "modules_sha256")):
        h = hashlib.sha256(open(os.path.join(home, f), "rb").read()).hexdigest()
        if h != PIN[k]:
            raise SystemExit(f"java2lhl: {home}/{f} has sha256 {h}, not the pinned {PIN[k]}")


def jdk_env() -> dict[str, str]:
    """The environment of every JDK process: `oracle.toml`'s `env`, nothing
    inherited (so JAVA_TOOL_OPTIONS and friends never apply)."""
    return dict(PIN.get("env", {}))


def dump(path: str) -> dict:
    home = jdk_home()
    check_jdk(home)
    r = subprocess.run([os.path.join(home, "bin", "java"), DUMP, os.path.abspath(path), str(MAX_DEPTH)],
                       capture_output=True, text=True, env=jdk_env())
    if r.returncode == 3:
        line = next((x for x in r.stderr.splitlines() if x.startswith("REJECT ")), "REJECT javac")
        raise Reject(line.removeprefix("REJECT "))
    if r.returncode != 0:
        raise RuntimeError(f"JavaDump failed: {r.stderr}")
    return json.loads(r.stdout)


def walk(n: object):
    """Every tree node (a dict with "k"), not descending into element records;
    iterative (no recursion on the tree's depth)."""
    todo = [n]
    while todo:
        n = todo.pop()
        if isinstance(n, dict):
            if "k" in n:
                yield n
            todo.extend(v for k, v in reversed(n.items()) if k not in ("el", "frames"))
        elif isinstance(n, list):
            todo.extend(reversed(n))


def check_kinds(tree: dict) -> None:
    nodes = sum(1 for _ in walk(tree))
    if nodes > MAX_NODES:
        raise Reject(f"line 1: {nodes} tree nodes, more than {MAX_NODES} (program size)")
    for n in walk(tree):
        k = n["k"]
        v = kinds.NODES.get(k)
        if v is None:
            raise Reject(f"line {n['line']}: unclassified tree kind {k}")
        if v == kinds.REJECTED:
            raise Reject(f"line {n['line']}: {kinds.REJECT_REASON[k]} ({k})")


def lean_int(z: int) -> str:
    return f"({z})" if z < 0 else str(z)


# -- types -------------------------------------------------------------------
# A slice type is one of "int", "long", "boolean", "Long", "List", "ArrayList",
# ("rec", NAME), "null" (the type of `null`), "void".
def lean_ty(t: object) -> str:
    if isinstance(t, tuple):
        return f"(.record {lean_module.lean_str(t[1])})"
    return {"int": ".int", "long": ".long", "boolean": ".bool", "Long": ".boxLong",
            "List": ".list", "ArrayList": ".list"}[t]


def prim(t: object) -> str | None:
    """The primitive a numeric type promotes from (JLS 5.6): `Long` unboxes."""
    return {"int": "int", "long": "long", "Long": "long"}.get(t)  # type: ignore[arg-type]


def lit_code(t: str, z: int) -> str:
    return f"(.lit (.{t} {lean_int(z)}))"


DEC_INT = re.compile(r"-?\s*(0|[1-9][0-9]*)")
DEC_LONG = re.compile(r"-?\s*(0|[1-9][0-9]*)[lL]")
LIST_METHODS = {"size()": "size", "get(int)": "get", "set(int,E)": "set", "add(E)": "add",
                "addAll(java.util.Collection<? extends E>)": "addAll",
                "subList(int,int)": "subList", "isEmpty()": "isEmpty"}
# The argument types each list method's parameters convert to.
LIST_PARAMS = {"size": [], "get": ["int"], "set": ["int", "Long"], "add": ["Long"],
               "addAll": ["List"], "subList": ["int", "int"], "isEmpty": []}
BINOPS = {"PLUS": "add", "MINUS": "sub", "LESS_THAN": "lt", "LESS_THAN_EQUAL": "le",
          "GREATER_THAN": "gt", "GREATER_THAN_EQUAL": "ge", "EQUAL_TO": "eq", "NOT_EQUAL_TO": "ne"}
COMPOUND = {"PLUS_ASSIGNMENT": "add", "MINUS_ASSIGNMENT": "sub",
            "POSTFIX_INCREMENT": "add", "PREFIX_INCREMENT": "add",
            "POSTFIX_DECREMENT": "sub", "PREFIX_DECREMENT": "sub"}
# Simple names a program may not declare: the oracle's (`lhl` package, `Lhl*`) and
# those of the java.lang and java.util types the slice names (a nested record
# with such a name would shadow the type inside the program).
RESERVED = {"Long", "Integer", "Math", "List", "ArrayList", "Object", "Record", "String",
            "System", "Collection", "Arrays"} | EXCEPTIONS


def line(n: dict) -> object:
    return n.get("line", "?")


class Translator:
    def __init__(self, tree: dict) -> None:
        if tree.get("package") is not None or tree.get("module") is not None:
            raise Reject("line 1: packages and modules")
        for imp in tree["imports"]:
            q = imp["qualifiedIdentifier"].get("src")
            if imp["isStatic"] or imp.get("isModule") or q not in IMPORTS:
                raise Reject(f"line {line(imp)}: import {q} (only java.util.List and java.util.ArrayList)")
        decls = tree["typeDecls"]
        if len(decls) != 1 or decls[0]["k"] != "CLASS":
            raise Reject("line 1: the file must declare exactly one top-level class")
        cls = decls[0]
        self.cls = cls["el"]["sig"]
        self.check_name(cls["simpleName"], cls)
        self.check_flags(cls["modifiers"], {"public", "final"}, "class")
        if cls["extendsClause"] or cls["implementsClause"] or cls["typeParameters"] or cls["permitsClause"]:
            raise Reject(f"line {line(cls)}: extends, implements, type parameters or permits on the class")
        # Records' attributed type names (`Outer.R`), known before their components.
        self.rnames = {m["el"]["sig"] for m in cls["members"] if m["k"] == "RECORD"}
        self.records: dict[str, list[tuple[str, object]]] = {}
        self.methods: dict[str, dict] = {}
        for m in cls["members"]:
            if m["k"] == "METHOD" and m.get("gen") and m["el"]["kind"] == "CONSTRUCTOR":
                continue                      # the default constructor, never called
            if m["k"] == "RECORD":
                self.record(m)
            elif m["k"] == "METHOD" and m["el"]["kind"] == "METHOD":
                name = m["name"]
                self.check_name(name, m)
                if name in self.methods:
                    raise Reject(f"line {line(m)}: overloaded method {name}")
                self.methods[name] = m
            elif m["k"] == "METHOD":
                raise Reject(f"line {line(m)}: constructors")
            elif m["k"] == "VARIABLE":
                raise Reject(f"line {line(m)}: fields")
            elif m["k"] == "BLOCK":
                raise Reject(f"line {line(m)}: initializer blocks")
            else:
                raise Reject(f"line {line(m)}: nested {m['k'].lower()} (only records)")
        if len(self.methods) > MAX_METHODS:
            raise Reject(f"line 1: {len(self.methods)} methods, more than {MAX_METHODS} (program size)")
        for name, m in self.methods.items():
            nodes = sum(1 for _ in walk(m))
            if nodes > MAX_METHOD_NODES:
                raise Reject(f"line {line(m)}: method {name} has {nodes} tree nodes, more than "
                             f"{MAX_METHOD_NODES} (method size)")
        self.sigs = {name: self.signature(m) for name, m in self.methods.items()}
        self.frames: dict[str, list[int]] = tree["frames"]
        self.graph: dict[str, set[str]] = {f: set() for f in self.methods}

    # -- declarations -------------------------------------------------------
    def check_name(self, name: str, n: dict) -> None:
        if name in RESERVED or name.lower().startswith("lhl"):
            raise Reject(f"line {line(n)}: the name {name} is reserved (oracle or library)")

    def check_flags(self, mods: dict, allowed: set[str], what: str) -> None:
        extra = set(mods["flags"]) - allowed
        if extra:
            raise Reject(f"line {line(mods)}: modifier {sorted(extra)[0]} on a {what}")

    def record(self, r: dict) -> None:
        name = r["simpleName"]
        self.check_name(name, r)
        self.check_flags(r["modifiers"], {"static", "private", "public", "final"}, "record")
        if r["implementsClause"] or r["typeParameters"]:
            raise Reject(f"line {line(r)}: implements or type parameters on a record")
        comps = []
        for m in r["members"]:
            if m["k"] == "VARIABLE" and m["el"]["kind"] == "FIELD" and "static" not in m["modifiers"]["flags"] \
                    and m.get("initializer") is None:
                comps.append((m["name"], self.ty(m.get("tm"), m)))
            elif m["k"] == "METHOD" and m.get("gen") and m["el"]["kind"] == "CONSTRUCTOR":
                continue                      # the canonical constructor: stores the components
            else:
                raise Reject(f"line {line(m)}: record bodies (members other than the components)")
        self.records[r["el"]["sig"]] = comps

    def signature(self, m: dict) -> tuple[list[object], object]:
        self.check_flags(m["modifiers"], METHOD_FLAGS, "method")
        if "static" not in m["modifiers"]["flags"]:
            raise Reject(f"line {line(m)}: instance methods (only static methods)")
        if m["typeParameters"] or m["throws"] or m.get("receiverParameter"):
            raise Reject(f"line {line(m)}: type parameters, throws clauses or receiver parameters")
        params = [self.ty(p.get("tm"), p) for p in m["parameters"]]
        ret = m["returnType"]["tm"]
        return params, ("void" if ret == "void" else self.ty(ret, m))

    def ty(self, t: str | None, n: dict) -> object:
        """The slice type of an attributed type, or a rejection."""
        simple = {"int": "int", "long": "long", "boolean": "boolean", LONG: "Long",
                  LIST: "List", ALIST: "ArrayList", NULLT: "null"}
        if t in simple:
            return simple[t]
        if t in self.rnames:
            return ("rec", t.rsplit(".", 1)[1])
        raise Reject(f"line {line(n)}: type {t} (outside the slice)")

    # -- conversions ---------------------------------------------------------
    def conv(self, code: str, src: object, dst: object, n: dict, cast: bool = False) -> str:
        """`code` of type `src` converted to `dst` as javac does in an assignment,
        invocation or numeric context (JLS 5.2, 5.3, 5.6), or in a cast or a
        compound assignment (`cast`: also narrowing `long` to `int`, JLS 5.5)."""
        if src == dst or (src == "ArrayList" and dst == "List"):
            return code
        if src == "null" and (dst in ("Long", "List", "ArrayList") or isinstance(dst, tuple)):
            return code
        steps = {("int", "long"): "i2l", ("long", "Long"): "box", ("Long", "long"): "unbox"}
        if (src, dst) in steps:
            return f"(.{steps[src, dst]} {code})"
        if (src, dst) == ("long", "int") and cast:
            return f"(.l2i {code})"
        raise Reject(f"line {line(n)}: conversion from {self.show(src)} to {self.show(dst)}")

    @staticmethod
    def show(t: object) -> str:
        return t[1] if isinstance(t, tuple) else str(t)

    def to(self, n: dict, dst: object) -> str:
        code, t = self.expr(n)
        return self.conv(code, t, dst, n)

    def promoted(self, a: object, b: object, n: dict) -> str:
        """Binary numeric promotion (JLS 5.6) of two numeric operand types."""
        pa, pb = prim(a), prim(b)
        if pa is None or pb is None:
            raise Reject(f"line {line(n)}: numeric operator on {self.show(a)} and {self.show(b)}")
        return "long" if "long" in (pa, pb) else "int"

    # -- expressions ---------------------------------------------------------
    def local(self, n: dict) -> int:
        el = n.get("el") or {}
        if el.get("kind") not in ("LOCAL_VARIABLE", "PARAMETER"):
            raise Reject(f"line {line(n)}: name {n.get('name')} is not a local variable or parameter")
        return self.slots[el["id"]]

    def literal(self, n: dict) -> tuple[str, object]:
        """A numeric literal, checked on its raw text (decimal only, in range), never
        on a value the parser may have folded."""
        raw = n.get("src", "")
        k = n["k"]
        pat, lo, hi, t = (DEC_INT, INT_MIN, INT_MAX, "int") if k == "INT_LITERAL" else \
            (DEC_LONG, LONG_MIN, LONG_MAX, "long")
        if not pat.fullmatch(raw):
            raise Reject(f"line {line(n)}: numeric literal {raw} (only decimal int and long literals)")
        z = int(re.sub(r"[\slL]", "", raw))
        if not lo <= z <= hi or z != n.get("value"):
            raise Reject(f"line {line(n)}: numeric literal {raw} outside {t}")
        return lit_code(t, z), t

    def expr(self, n: dict) -> tuple[str, object]:  # noqa: C901
        """The Lean code of an expression and its slice type."""
        k = n["k"]
        if k == "PARENTHESIZED":
            return self.expr(n["expression"])
        if k in ("INT_LITERAL", "LONG_LITERAL"):
            return self.literal(n)
        if k == "BOOLEAN_LITERAL":
            return f"(.lit (.bool {'true' if n['value'] else 'false'}))", "boolean"
        if k == "NULL_LITERAL":
            return "(.lit .null)", "null"
        if k == "IDENTIFIER":
            return f"(.var {self.local(n)})", self.ty(n.get("tm"), n)
        t = self.ty(n.get("tm"), n) if n.get("tm") != "void" else "void"
        if k in ("PLUS", "MINUS", "LESS_THAN", "LESS_THAN_EQUAL", "GREATER_THAN", "GREATER_THAN_EQUAL"):
            (a, ta), (b, tb) = self.expr(n["leftOperand"]), self.expr(n["rightOperand"])
            p = self.promoted(ta, tb, n)
            return f"(.bin .{BINOPS[k]} {self.conv(a, ta, p, n)} {self.conv(b, tb, p, n)})", t
        if k in ("EQUAL_TO", "NOT_EQUAL_TO"):
            return self.equality(n, k), "boolean"
        if k in ("CONDITIONAL_AND", "CONDITIONAL_OR"):
            a, b = self.to(n["leftOperand"], "boolean"), self.to(n["rightOperand"], "boolean")
            return f"(.{'and' if k == 'CONDITIONAL_AND' else 'or'} {a} {b})", "boolean"
        if k == "LOGICAL_COMPLEMENT":
            return f"(.not {self.to(n['expression'], 'boolean')})", "boolean"
        if k == "UNARY_MINUS":
            a, ta = self.expr(n["expression"])
            p = prim(ta)
            if p is None:
                raise Reject(f"line {line(n)}: unary - on {self.show(ta)}")
            return f"(.neg {self.conv(a, ta, p, n)})", p
        if k == "CONDITIONAL_EXPRESSION":
            # javac's attributed type of the conditional (JLS 15.25) decides the
            # conversion of each branch (a numeric conditional unboxes).
            c = self.to(n["condition"], "boolean")
            return f"(.cond {c} {self.to(n['trueExpression'], t)} {self.to(n['falseExpression'], t)})", t
        if k == "TYPE_CAST":
            a, ta = self.expr(n["expression"])
            return self.conv(a, ta, t, n, cast=True), t
        if k == "METHOD_INVOCATION":
            return self.invocation(n, t)
        if k == "NEW_CLASS":
            return self.new_class(n, t)
        if k in ("ASSIGNMENT", "PLUS_ASSIGNMENT", "MINUS_ASSIGNMENT") or k in COMPOUND:
            raise Reject(f"line {line(n)}: assignment used as a value (only as a statement)")
        if k == "STRING_LITERAL":
            raise Reject(f"line {line(n)}: strings (a string literal only as an exception message)")
        raise Reject(f"line {line(n)}: expression {k}")

    def equality(self, n: dict, k: str) -> str:
        """`==`/`!=` (JLS 15.21): numeric if one operand is primitive numeric
        (binary numeric promotion, unboxing the other), boolean, or reference
        identity. Two `Long`s compare box identity (the box cache): rejected."""
        (a, ta), (b, tb) = self.expr(n["leftOperand"]), self.expr(n["rightOperand"])
        op = BINOPS[k]
        if ta == "Long" and tb == "Long":
            raise Reject(f"line {line(n)}: == or != between two Long boxes (identity, box cache)")
        if ta in NUMERIC and tb in NUMERIC:
            p = self.promoted(ta, tb, n)
            return f"(.bin .{op} {self.conv(a, ta, p, n)} {self.conv(b, tb, p, n)})"
        if (ta, tb) == ("boolean", "boolean"):
            return f"(.bin .{op} {a} {b})"
        refs = ("Long", "List", "ArrayList", "null")
        if (ta in refs or isinstance(ta, tuple)) and (tb in refs or isinstance(tb, tuple)):
            return f"(.bin .{op} {a} {b})"
        raise Reject(f"line {line(n)}: == or != on {self.show(ta)} and {self.show(tb)}")

    def args(self, n: dict, params: list[object]) -> list[str]:
        """Arguments converted to the parameter types (JLS 5.3), left to right."""
        if len(n["arguments"]) != len(params):
            raise Reject(f"line {line(n)}: arity")
        return [self.to(a, p) for a, p in zip(n["arguments"], params)]

    def invocation(self, n: dict, t: object) -> tuple[str, object]:
        el, sel = n["el"], n["methodSelect"]
        if n["typeArguments"]:
            raise Reject(f"line {line(n)}: explicit type arguments")
        owner, sig = el["owner"], el["sig"]
        if el["kind"] != "METHOD":
            raise Reject(f"line {line(n)}: call of {sig}")
        if owner == self.cls:
            f = el["name"]
            if sel["k"] != "IDENTIFIER":
                raise Reject(f"line {line(n)}: qualified call of {f}")
            params, _ = self.sigs[f]
            self.graph[self.cur].add(f)
            return f"(.call {lean_module.lean_str(f)} [{', '.join(self.args(n, params))}])", t
        if owner == "java.lang.Math" and sig in ("min(int,int)", "min(long,long)"):
            if sel["k"] != "MEMBER_SELECT" or sel["expression"].get("src") != "Math":
                raise Reject(f"line {line(n)}: Math.min other than as Math.min(...)")
            p = sig[4:-1].split(",")[0]
            a, b = self.args(n, [p, p])
            return f"(.min {a} {b})", p
        if owner in ("java.util.List", "java.util.ArrayList") and sig in LIST_METHODS:
            m = LIST_METHODS[sig]
            recv, rt = self.expr(sel["expression"])
            if rt not in ("List", "ArrayList"):
                raise Reject(f"line {line(n)}: list method on {self.show(rt)}")
            return f"(.lcall .{m} {recv} [{', '.join(self.args(n, LIST_PARAMS[m]))}])", t
        if owner in self.records and el["origin"] == "EXPLICIT" and sig.endswith("()"):
            names = [c for c, _ in self.records[owner]]
            if sel["k"] != "MEMBER_SELECT" or el["name"] not in names or n["arguments"]:
                raise Reject(f"line {line(n)}: record method {sig}")
            recv, rt = self.expr(sel["expression"])
            return f"(.field {recv} {names.index(el['name'])})", t
        raise Reject(f"line {line(n)}: method {owner}.{sig} (outside the slice)")

    def new_class(self, n: dict, t: object) -> tuple[str, object]:
        el = n["el"]
        if n["classBody"] is not None or n["enclosingExpression"] is not None:
            raise Reject(f"line {line(n)}: anonymous or inner class creation")
        owner, sig = el["owner"], el["sig"]
        if owner == "java.util.ArrayList" and t == "ArrayList":
            if sig == "ArrayList()":
                return "(.newList none)", t
            if sig == "ArrayList(java.util.Collection<? extends E>)":
                (c,) = self.args(n, ["List"])
                return f"(.newList (some {c}))", t
            raise Reject(f"line {line(n)}: constructor {sig} (only ArrayList() and ArrayList(Collection))")
        if owner in self.records:
            comps = self.records[owner]
            args = self.args(n, [ct for _, ct in comps])
            return f"(.newRecord {lean_module.lean_str(owner.rsplit('.', 1)[1])} [{', '.join(args)}])", t
        raise Reject(f"line {line(n)}: new {owner} (outside the slice)")

    # -- statements ----------------------------------------------------------
    def declare(self, v: dict) -> tuple[int, object]:
        self.check_flags(v["modifiers"], {"final"}, "local variable")
        slot = len(self.slots)
        self.slots[v["el"]["id"]] = slot
        return slot, self.ty(v.get("tm"), v)

    def assign(self, n: dict) -> str:
        """An assignment, compound assignment, or increment/decrement statement."""
        k = n["k"]
        target = n["variable"] if "variable" in n else n["expression"]
        if target["k"] != "IDENTIFIER":
            raise Reject(f"line {line(n)}: assignment to {target['k']} (only to locals)")
        x = self.local(target)
        tx = self.ty(target.get("tm"), target)
        if k == "ASSIGNMENT":
            return f"(.assign {x} {self.to(n['expression'], tx)})"
        # x op= e is x = (T) (x op e), x read (and unboxed) first (JLS 15.26.2);
        # x++ and x-- are x = (T) (x + 1) and x = (T) (x - 1) (JLS 15.14.2).
        if k in ("PLUS_ASSIGNMENT", "MINUS_ASSIGNMENT"):
            e, te = self.expr(n["expression"])
        else:
            e, te = lit_code("int", 1), "int"
        p = self.promoted(tx, te, n)
        rhs = f"(.bin .{COMPOUND[k]} {self.conv(f'(.var {x})', tx, p, n)} {self.conv(e, te, p, n)})"
        return f"(.assign {x} {self.conv(rhs, p, tx, n, cast=True)})"

    def expr_stmt(self, e: dict) -> str:
        k = e["k"]
        if k in ("ASSIGNMENT", "PLUS_ASSIGNMENT", "MINUS_ASSIGNMENT") or k in COMPOUND:
            return self.assign(e)
        if k in ("METHOD_INVOCATION", "NEW_CLASS"):
            return f"(.expr {self.expr(e)[0]})"
        raise Reject(f"line {line(e)}: expression statement {k}")

    def block(self, stmts: list[dict]) -> str:
        return "(.block [" + ", ".join(self.stmt(s) for s in stmts) + "])"

    def stmt(self, s: dict) -> str:  # noqa: C901
        k = s["k"]
        if k == "EMPTY_STATEMENT":
            return ".skip"
        if k == "BLOCK":
            if s["isStatic"]:
                raise Reject(f"line {line(s)}: static blocks")
            return self.block(s["statements"])
        if k == "VARIABLE":
            x, t = self.declare(s)
            if s.get("initializer") is None:
                return ".skip"                # javac's definite assignment covers every read
            return f"(.assign {x} {self.to(s['initializer'], t)})"
        if k == "EXPRESSION_STATEMENT":
            return self.expr_stmt(s["expression"])
        if k == "RETURN":
            if s["expression"] is None:
                return "(.ret none)"
            return f"(.ret (some {self.to(s['expression'], self.ret)}))"
        if k == "IF":
            alt = ".skip" if s["elseStatement"] is None else self.stmt(s["elseStatement"])
            return f"(.ite {self.to(s['condition'], 'boolean')} {self.stmt(s['thenStatement'])} {alt})"
        if k == "WHILE_LOOP":
            return f"(.while {self.to(s['condition'], 'boolean')} {self.stmt(s['statement'])} .skip)"
        if k == "FOR_LOOP":
            init = [self.stmt(i) for i in s["initializer"]]
            cond = "(.lit (.bool true))" if s["condition"] is None else self.to(s["condition"], "boolean")
            step = "(.block [" + ", ".join(self.expr_stmt(u["expression"]) for u in s["update"]) + "])"
            body = self.stmt(s["statement"])
            return f"(.block [{', '.join(init + [f'(.while {cond} {body} {step})'])}])"
        if k in ("BREAK", "CONTINUE"):
            if s["label"] is not None:
                raise Reject(f"line {line(s)}: labels")
            return ".brk" if k == "BREAK" else ".cont"
        if k == "THROW":
            return self.throw(s)
        raise Reject(f"line {line(s)}: statement {k}")

    def throw(self, s: dict) -> str:
        e = s["expression"]
        el = e.get("el") or {}
        cls = el.get("owner", "")
        if e["k"] != "NEW_CLASS" or not cls.startswith("java.lang.") or cls[10:] not in EXCEPTIONS \
                or e["classBody"] is not None:
            raise Reject(f"line {line(s)}: throw of something other than new <unchecked java.lang exception>")
        args = e["arguments"]
        if len(args) > 1 or (args and args[0]["k"] != "STRING_LITERAL"):
            raise Reject(f"line {line(s)}: exception constructor arguments other than one string literal")
        return f"(.throw {lean_module.lean_str(cls[10:])})"

    # -- methods -------------------------------------------------------------
    def func(self, name: str, m: dict) -> str:
        self.cur = name
        self.slots: dict[int, int] = {}
        params, self.ret = self.sigs[name]
        ps = []
        for p, t in zip(m["parameters"], params):
            x, _ = self.declare(p)
            ps.append(f"({x}, {lean_ty(t)})")
        if m["body"] is None:
            raise Reject(f"line {line(m)}: methods without a body")
        body = self.block(m["body"]["statements"])
        return (f"  {{ name := {lean_module.lean_str(name)}, params := [{', '.join(ps)}],\n"
                f"    body := {body} }}")

    def frame_bytes(self, f: str) -> int:
        """An upper estimate of `f`'s interpreter frame on the pinned JVM: its class
        file's max_stack + max_locals slots, 8 bytes each, plus `FRAME_OVERHEAD`."""
        max_stack, max_locals = self.frames[f]
        return SLOT_BYTES * (max_stack + max_locals) + FRAME_OVERHEAD

    def check_calls(self) -> None:
        """No recursion, no call chain deeper than `MAX_CALL_DEPTH` methods, and no
        call chain whose frames (`frame_bytes`) exceed `STACK_BUDGET`: the JVM's
        stack limit is never reached, so no run ends in StackOverflowError (which
        the semantics does not model). Iterative (the call graph may be large)."""
        depth: dict[str, int] = {}
        cost: dict[str, int] = {}
        state: dict[str, int] = {}
        for root in self.methods:
            if root in state:
                continue
            state[root] = 1
            stack = [(root, iter(sorted(self.graph[root])))]
            while stack:
                f, it = stack[-1]
                g = next(it, None)
                if g is None:
                    stack.pop()
                    state[f] = 2
                    depth[f] = 1 + max((depth[h] for h in self.graph[f]), default=0)
                    cost[f] = self.frame_bytes(f) + max((cost[h] for h in self.graph[f]), default=0)
                elif state.get(g) == 1:
                    path = [h for h, _ in stack] + [g]
                    raise Reject(f"recursion {' -> '.join(path)} (the JVM's stack limit is not modelled)")
                elif g not in state:
                    state[g] = 1
                    stack.append((g, iter(sorted(self.graph[g]))))
        deep = max(depth.values(), default=0)
        if deep > MAX_CALL_DEPTH:
            raise Reject(f"call chain of {deep} methods, deeper than {MAX_CALL_DEPTH} (stack depth)")
        f = max(cost, key=lambda h: cost[h], default=None)
        if f is not None and cost[f] > STACK_BUDGET:
            raise Reject(f"call chain from {f} needs about {cost[f]} bytes of JVM stack, more than "
                         f"{STACK_BUDGET} (stack frame size)")

    def run(self) -> list[str]:
        out = [self.func(name, m) for name, m in self.methods.items()]
        self.check_calls()
        return out


def translate(path: str, module: str) -> str:
    tree = dump(path)
    check_kinds(tree)
    t = Translator(tree)
    out = lean_module.render(module, os.path.basename(path), "java2lhl.py", t.run(),
                             imports="Java.Semantics.Interp", opens="Java")
    # Terms as deep as MAX_DEPTH elaborate only above Lean's default maxRecDepth
    # (512); the option holds for every definition of the namespace.
    return out.replace("open Java\n", "open Java\nset_option maxRecDepth 100000\n", 1)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--module", required=True)
    a = ap.parse_args()
    # The translator recurses on the tree, whose depth JavaDump bounds by MAX_DEPTH
    # (about 3 Python frames per level).
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 10 * MAX_DEPTH + 1000))
    # Exit 3 only for a deliberate rejection, as one line `REJECT <reason>`; any
    # other exception is a frontend bug (exit 1, an `error` in the drivers).
    try:
        print(translate(a.src, a.module))
    except Reject as e:
        print("REJECT " + " ".join(str(e).split()), file=sys.stderr)
        sys.exit(3)


if __name__ == "__main__":
    main()
