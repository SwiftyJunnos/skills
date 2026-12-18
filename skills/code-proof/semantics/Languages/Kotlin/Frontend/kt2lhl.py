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

"""Translate a Kotlin file's top-level functions into the Lean Kotlin slice
(`Languages/Kotlin/Semantics/Syntax.lean`).

    kt2lhl.py --src FILE.kt --module NS > out.lean

Compile first: the pinned compiler (`oracle.toml`, `toolchain.py`) compiles the
file with the pinned flags, with `FirDump.kt` loaded as a compiler plugin that
writes the resolved K2 FIR tree as JSON; a compiler error is a rejection. The
tree is then classified: every FIR class has a verdict in `kinds.py` and
`FEATURES.md`; a rejected class, or a node outside the shapes below, is a
rejection naming the construct and its line (fail-closed). Every call is
identified by the callable id FIR resolved, never by its name (a user function
named `minOf` is the user's).

What the slice admits (anything else is rejected):

- top-level functions only (no package, imports, classes, properties, local
  functions, overloads, extension receivers, type parameters, default or vararg
  parameters, modifiers other than `public`/`private`), named by plain
  identifiers, not `main` and not starting with `lhl`;
- the types `Int`, `Long`, `Boolean`, `Int?`, `Long?`, `List<Long>`,
  `Pair<A, B>` of slice types, `Unit`, and `MutableList<Long>` under the
  ownership rule: a `MutableList` is a local `val` initialised by
  `mutableListOf(...)` or `toMutableList()`, mutated only by statements
  `add(e)`, `addAll(c)`, `set(i, e)`, `x[i] = e`, `x += e`, `x += c`, and
  otherwise read only as the receiver of `size`, `isEmpty()`, `get`/`[]`,
  `toList()`, `+`, or as the argument of `addAll`/`+=`/`+` (copied at once): no
  other name ever sees it, so no aliasing, no view of it and no
  `ConcurrentModificationException` is observable, and every other list is never
  mutated after it is made (lists are values in the Lean model);
- `+ - < <= > >= == != ! && || ?: !!`, unary `-`, `x++`, `++x`, `x--`, `--x`,
  `x += e`, `x -= e` on `Int`/`Long` locals; `toLong()`/`toInt()`; `minOf`/`maxOf`
  of two `Int`s or two `Long`s; `Int.MAX_VALUE`, `Int.MIN_VALUE`,
  `Long.MAX_VALUE`, `Long.MIN_VALUE`; decimal literals checked on their raw text;
- `if`/`else`, `when` without a subject, `while`, `do`-`while`, `break`,
  `continue`, `return`, `throw C()`/`throw C("...")` for the `java.lang`
  exception classes in `EXCEPTIONS`, `require(c)`, `check(c)`;
- lists: `listOf(...)`, `emptyList()`, `size`, `isEmpty()`, `[i]`/`get(i)`,
  `subList(a, b)`, `toList()`, `xs + ys`, `xs + e`; `Pair(a, b)`, `a to b`,
  `.first`, `.second`, destructuring `val (a, b) = p`;
- calls of the file's functions with arguments in parameter order (named
  arguments only in that order);
- at most `MAX_FUNCS` functions;
- no recursion (a cycle in the call graph) and no call chain deeper than
  `MAX_CALL_DEPTH`, no function with more than `MAX_PARAMS` parameters or
  `MAX_LOCALS` locals, no call chain whose JVM frames (their `max_stack` and
  `max_locals`, read from the compiled class files) exceed `STACK_BUDGET`, and no
  expression nested deeper than `MAX_NESTING`: no run reaches the JVM's stack
  limit.
Standard library only, plus the pinned toolchain.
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
import zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "Core", "Frontend"))
sys.path.insert(0, HERE)
import classfile  # noqa: E402
import kinds  # noqa: E402
import lean_module  # noqa: E402
import toolchain  # noqa: E402

DUMPER = os.path.join(HERE, "FirDump.kt")
# Seconds the pinned compiler may take on one program (a timeout is a rejection).
KOTLINC_TIMEOUT = 600
FIR = "org.jetbrains.kotlin.fir."
INT_MIN, INT_MAX = -2 ** 31, 2 ** 31 - 1
LONG_MIN, LONG_MAX = -2 ** 63, 2 ** 63 - 1
MAX_CALL_DEPTH = 64
# Bounds on a frame, so that MAX_CALL_DEPTH frames stay far below the JVM's
# default 1 MB thread stack (and the Lean evaluator's native stack): locals per
# function (JVM max_locals) and expression nesting (max_stack).
MAX_LOCALS = 256
# Parameters per function: the JVM allows 255 argument slots (a Long takes two),
# a method beyond that does not load (ClassFormatError).
MAX_PARAMS = 32
# The emitted module proves one `rfl` lookup theorem a function, each comparing its
# name with every earlier one: elaboration grows quadratically (measured on the
# pinned Lean: 150, 200, 250, 400 trivial functions in 17, 31, 46, 113 s on a loaded
# machine); 200 keeps it an order of magnitude under the driver's 300 s.
MAX_FUNCS = 200
# The stack the deepest call chain may use, by the frames the pinned compiler
# emits (each method's max_stack and max_locals, read from its class file). The
# pinned JVM's default thread stack is 1 MB (ThreadStackSize=1024 KB on the pinned
# Temurin 25 x64). Measured there by Conformance/frame_measure.py: frames with
# (max_stack, max_locals) = (4, 4), (104, 122), (462, 512) overflow after 7862,
# 506, 128 nested calls, i.e. 133, 2072, 8192 bytes a frame; frame_bytes models
# 328, 2290, 9022 (above every measurement). STACK_BUDGET is half the thread
# stack, leaving the other half for the oracle's own frames (main, reflection)
# and as margin.
FRAME_OVERHEAD = 256
SLOT_BYTES = 9
STACK_BUDGET = 512 * 1024


def frame_bytes(max_stack: int, max_locals: int) -> int:
    return FRAME_OVERHEAD + SLOT_BYTES * (max_stack + max_locals)
MAX_NESTING = 200
# The depth of the FIR tree the translator walks (a few FIR levels per source
# level), checked iteratively before any recursive walk.
MAX_FIR_DEPTH = 2000
EXCEPTIONS = {"IllegalArgumentException", "IllegalStateException", "IndexOutOfBoundsException",
              "NullPointerException", "UnsupportedOperationException", "ArithmeticException",
              "RuntimeException"}
IDENT = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
DEC = re.compile(r"-?(0|[1-9][0-9]*)(L?)")
CONSTANTS = {"kotlin/Int.Companion.MAX_VALUE": ("Int", INT_MAX), "kotlin/Int.Companion.MIN_VALUE": ("Int", INT_MIN),
             "kotlin/Long.Companion.MAX_VALUE": ("Long", LONG_MAX),
             "kotlin/Long.Companion.MIN_VALUE": ("Long", LONG_MIN)}
CMP = {"LT": "lt", "LT_EQ": "le", "GT": "gt", "GT_EQ": "ge"}
INT, LONG, BOOL, NINT, NLONG, LIST, MLIST, UNIT, NOTHING, NULL = (
    "Int", "Long", "Boolean", "Int?", "Long?", "List", "MutableList", "Unit", "Nothing", "Nothing?")


class Reject(Exception):
    pass


# -- the dump -----------------------------------------------------------------
def plugin_jar() -> str:
    """`FirDump.kt` compiled by the pinned compiler into a plugin jar, cached under
    the repository's `.cache/` by the hash of its source and of the pin."""
    key = hashlib.sha256(open(DUMPER, "rb").read() + open(toolchain.PIN_PATH, "rb").read()).hexdigest()[:16]
    d = os.path.join(toolchain.REPO, ".cache", "kotlin-firdump", key)
    jar = os.path.join(d, "firdump.jar")
    if os.path.exists(jar):
        return jar
    os.makedirs(d, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="firdump-", dir=d) as t:
        k = toolchain.kotlinc_home()
        cmd = [toolchain.java(), *toolchain.PIN["compiler_jvm_flags"], "-cp", toolchain.compiler_jar(),
               "org.jetbrains.kotlin.cli.jvm.K2JVMCompiler", "-kotlin-home", k, "-classpath",
               toolchain.compiler_jar(), "-d", os.path.join(t, "cls"), DUMPER]
        r = subprocess.run(cmd, capture_output=True, text=True, env=toolchain.env())
        if r.returncode != 0:
            raise RuntimeError(f"compiling FirDump.kt failed: {r.stderr[-2000:]}")
        tmpjar = os.path.join(t, "firdump.jar")
        with zipfile.ZipFile(tmpjar, "w") as z:
            for root, _, files in os.walk(os.path.join(t, "cls")):
                for f in sorted(files):
                    p = os.path.join(root, f)
                    z.write(p, os.path.relpath(p, os.path.join(t, "cls")))
            z.writestr("META-INF/services/org.jetbrains.kotlin.compiler.plugin.CompilerPluginRegistrar",
                       "lhl.firdump.Registrar\n")
        os.replace(tmpjar, jar)
    return jar


def dump(path: str) -> tuple[dict, dict[str, tuple[int, int]]]:
    # Literals are checked on their raw text, cut out of the source by the
    # compiler's offsets (UTF-16 units, line breaks normalised): only ASCII
    # without carriage returns makes those offsets index the file exactly.
    text = open(path, "rb").read()
    bad = next((i for i, c in enumerate(text) if not (32 <= c < 127 or c in (9, 10))), None)
    if bad is not None:
        raise Reject(f"line {text[:bad].count(10) + 1}: source text other than printable ASCII, tabs and newlines")
    toolchain.check()
    jar = plugin_jar()
    with tempfile.TemporaryDirectory(prefix="kt2lhl-") as t:
        out = os.path.join(t, "fir.json")
        src = os.path.join(t, "src", os.path.basename(path))
        os.makedirs(os.path.dirname(src))
        shutil.copyfile(path, src)
        # A failure of the pinned compiler on this program (an error, a crash, a
        # timeout) is a rejection: the oracle compiles with the same compiler and
        # flags, so no run of the program exists to agree with.
        try:
            r = toolchain.kotlinc(src, os.path.join(t, "classes"), plugins=[jar],
                                  extra_env={"LHL_FIRDUMP_OUT": out}, timeout=KOTLINC_TIMEOUT)
        except subprocess.TimeoutExpired:
            raise Reject(f"kotlinc failed: no result within {KOTLINC_TIMEOUT} s")
        except OSError as e:
            raise Reject(f"kotlinc failed: {e}")
        if r.returncode != 0:
            if "java.lang.StackOverflowError" in r.stderr:
                raise Reject("kotlinc: the compiler's stack overflows (the program is nested too deeply)")
            if "exception:" in r.stderr:
                # e.g. MethodTooLargeException (a method over 64 KB of bytecode),
                # ClassTooLargeException (a constant pool over 65535 entries).
                causes = re.findall(r"^(?:Caused by: |exception: )(\S+?): (.*)$", r.stderr, re.M)
                cls, msg = causes[-1] if causes else ("exception", "(no message)")
                raise Reject(f"kotlinc failed: {cls.rsplit('.', 1)[-1]}: {msg}")
            errs = toolchain.errors(r.stderr)
            last = r.stderr.strip().splitlines()[-1:] or [f"exit {r.returncode}, no output"]
            raise Reject("kotlinc: " + (errs[0] if errs else last[0]))
        if not os.path.exists(out):
            raise RuntimeError("kotlinc succeeded but FirDump wrote no tree")
        frames: dict[str, tuple[int, int]] = {}
        for root, _, files in os.walk(os.path.join(t, "classes")):
            for f in sorted(files):
                if f.endswith(".class"):
                    for m, fr in classfile.frames(open(os.path.join(root, f), "rb").read()).items():
                        old = frames.get(m, (0, 0))
                        frames[m] = (max(old[0], fr[0]), max(old[1], fr[1]))
        return json.load(open(out)), frames


def short(n: dict) -> str:
    return n["k"].removeprefix(FIR)


def walk(n: dict):
    """Every node, iteratively (no recursion on the tree's depth)."""
    stack = [n]
    while stack:
        x = stack.pop()
        yield x
        stack.extend(reversed(x.get("ch", []) + x.get("extra", [])))


def check_depth(tree: dict) -> None:
    stack = [(tree, 1)]
    while stack:
        x, d = stack.pop()
        if d > MAX_FIR_DEPTH:
            raise Reject(f"line {x.get('line', '?')}: FIR tree deeper than {MAX_FIR_DEPTH} (nesting)")
        stack.extend((c, d + 1) for c in x.get("ch", []) + x.get("extra", []))


def check_kinds(tree: dict) -> None:
    for n in walk(tree):
        k = short(n)
        v = kinds.NODES.get(k)
        if v is None:
            raise Reject(f"line {n.get('line', '?')}: unclassified FIR class {k}")
        if v == kinds.REJECTED:
            raise Reject(f"line {n.get('line', '?')}: {kinds.REJECT_REASON[k]} ({k.rsplit('.', 1)[-1]})")
        if v == kinds.ABSTRACT:
            raise RuntimeError(f"abstract FIR class {k} as a node's runtime class")


# -- types ----------------------------------------------------------------------
def parse_type(s: str) -> object:
    """A resolved type's rendering as a slice type: one of the constants above,
    or ("Pair", A, B). Anything else is a rejection."""
    pos = 0

    def one() -> object:
        nonlocal pos
        m = re.compile(r"[\w/.]+").match(s, pos)
        if not m:
            raise ValueError(s)
        name = m.group(0)
        pos = m.end()
        args = []
        if pos < len(s) and s[pos] == "<":
            pos += 1
            while True:
                args.append(one())
                if s.startswith(", ", pos):
                    pos += 2
                elif s[pos] == ">":
                    pos += 1
                    break
                else:
                    raise ValueError(s)
        nullable = pos < len(s) and s[pos] == "?"
        if nullable:
            pos += 1
        base = {"kotlin/Int": INT, "kotlin/Long": LONG, "kotlin/Boolean": BOOL, "kotlin/Unit": UNIT,
                "kotlin/Nothing": NOTHING}.get(name)
        if base is not None and not args:
            if not nullable:
                return base
            return {INT: NINT, LONG: NLONG, NOTHING: NULL}.get(base) or ("bad", s)
        if name in ("kotlin/collections/List", "kotlin/collections/MutableList") and args == [LONG] \
                and not nullable:
            return LIST if name.endswith("/List") else MLIST
        if name == "kotlin/Pair" and len(args) == 2 and not nullable and all(is_value_type(a) for a in args):
            return ("Pair", args[0], args[1])
        return ("bad", s)

    try:
        t = one()
    except (ValueError, IndexError):
        t = ("bad", s)
    if pos != len(s) or (isinstance(t, tuple) and t[0] == "bad"):
        return ("bad", s)
    return t


def is_value_type(t: object) -> bool:
    """A type whose values may be stored, passed and returned (not `MutableList`,
    not `Unit` or `Nothing`)."""
    return t in (INT, LONG, BOOL, NINT, NLONG, LIST) or (isinstance(t, tuple) and t[0] == "Pair")


def show(t: object) -> str:
    if isinstance(t, tuple):
        return f"Pair<{show(t[1])}, {show(t[2])}>" if t[0] == "Pair" else t[1]
    return {LIST: "List<Long>", MLIST: "MutableList<Long>"}.get(t, t)


def lean_ty(t: object) -> str:
    if isinstance(t, tuple):
        return ".pair"
    return {INT: ".int", LONG: ".long", BOOL: ".bool", NINT: ".nint", NLONG: ".nlong", LIST: ".list"}[t]


def lean_int(z: int) -> str:
    return f"({z})" if z < 0 else str(z)


def line(n: dict) -> object:
    return n.get("line", "?")


class Translator:  # noqa: PLR0904
    def __init__(self, tree: dict, frames: dict[str, tuple[int, int]] | None = None) -> None:
        self.frames = frames or {}
        self.nodes: dict[int, dict] = {}
        for n in walk(tree):
            if not n.get("dup"):
                self.nodes[n["id"]] = n
        if tree.get("pkg"):
            raise Reject(f"line {line(tree)}: packages")
        self.funcs: dict[str, dict] = {}
        self.sym_of: dict[int, str] = {}
        for d in (self.node(i) for i in tree["decls"]):
            k = short(d)
            if k == "declarations.impl.FirNamedFunctionImpl":
                self.declare_func(d)
            elif k == "declarations.impl.FirPropertyImpl":
                raise Reject(f"line {line(d)}: top-level properties")
            else:
                raise Reject(f"line {line(d)}: top-level declaration {k.rsplit('.', 1)[-1]}")
        self.graph: dict[str, set[str]] = {f: set() for f in self.funcs}

    def node(self, i: int | None) -> dict:
        if i is None:
            raise RuntimeError("missing node")
        return self.nodes[i]

    def full(self, n: dict) -> dict:
        return self.nodes[n["id"]] if n.get("dup") else n

    def ty(self, n: dict, key: str = "t") -> object:
        t = parse_type(n.get(key, "?"))
        if isinstance(t, tuple) and t[0] == "bad":
            raise Reject(f"line {line(n)}: type {t[1]} (outside the slice)")
        return t

    # -- declarations --------------------------------------------------------
    def declare_func(self, f: dict) -> None:
        name = f["name"]
        if not IDENT.fullmatch(name) or name.lower().startswith("lhl") or name == "main":
            raise Reject(f"line {line(f)}: the function name {name} is reserved or not a plain identifier")
        if name in self.funcs:
            raise Reject(f"line {line(f)}: overloaded function {name}")
        if f["flags"]:
            raise Reject(f"line {line(f)}: modifier {f['flags'][0]} on a function")
        if f["vis"] not in ("public", "private") or f["mod"] != "FINAL":
            raise Reject(f"line {line(f)}: visibility or modality {f['vis']} {f['mod']} on a function")
        if f["recvParam"] or f["typeParams"] or f["ctxParams"] or f["isLocal"]:
            raise Reject(f"line {line(f)}: extension receivers, type or context parameters")
        if len(f["params"]) > MAX_PARAMS:
            raise Reject(f"line {line(f)}: more than {MAX_PARAMS} parameters (JVM method signature size)")
        for p in (self.node(i) for i in f["params"]):
            if p["default"] or p["vararg"] or p["pkind"] != "Regular" or p["crossinline"] or p["noinline"]:
                raise Reject(f"line {line(p)}: default, vararg or context parameters")
            t = self.ty(p, "rt")
            if not is_value_type(t):
                raise Reject(f"line {line(p)}: parameter type {show(t)}")
        rt = self.ty(f, "rt")
        if not (is_value_type(rt) or rt == UNIT):
            raise Reject(f"line {line(f)}: return type {show(rt)}")
        self.funcs[name] = f
        self.sym_of[f["fsym"]] = name

    # -- helpers ---------------------------------------------------------------
    def ref(self, n: dict) -> dict:
        r = n.get("ref")
        if not isinstance(r, dict):
            raise Reject(f"line {line(n)}: unresolved reference {n.get('rname')}")
        return r

    def cid(self, n: dict) -> str:
        return self.ref(n).get("cid") or ""

    def args(self, n: dict) -> list[dict]:
        """A call's arguments, in source order, which must be parameter order
        (named arguments only in that order; no defaults)."""
        args = [self.full(a) for a in (self.node(i) for i in n.get("args", []))]
        pn = n.get("pnames")
        if pn is not None and n.get("map") is not None and n["map"] != pn:
            raise Reject(f"line {line(n)}: named arguments out of parameter order, or default arguments")
        return args

    def no_recv(self, n: dict) -> None:
        """A call of a top-level function or constructor: no receiver, or only a
        package qualifier (`kotlin.comparisons.minOf(...)`), which does nothing."""
        r = n.get("recv")
        if r is not None and short(self.node(r)) != "expressions.impl.FirResolvedQualifierImpl":
            raise Reject(f"line {line(n)}: call of {self.cid(n)} with a receiver")
        for k in ("dr", "er"):
            if n.get(k) is not None and n.get(k) != r:
                raise Reject(f"line {line(n)}: call of {self.cid(n)} with an implicit receiver")

    def recv(self, n: dict) -> dict:
        r = n.get("recv")
        if r is None:
            raise Reject(f"line {line(n)}: call with an implicit receiver")
        return self.node(r)

    def local(self, n: dict) -> int | None:
        """The slot of a local the access `n` reads, or None."""
        r = n.get("ref")
        if short(n) != "expressions.impl.FirPropertyAccessExpressionImpl" or not isinstance(r, dict) \
                or n.get("recv") is not None:
            return None
        if r["symk"] in ("FirValueParameterSymbol", "FirLocalPropertySymbol"):
            if r["id"] not in self.slots:
                raise Reject(f"line {line(n)}: local {n.get('rname')} of another function")
            return self.slots[r["id"]]
        return None

    def owned(self, n: dict) -> int | None:
        """The slot of the owned `MutableList` local `n` reads, or None."""
        x = self.local(n)
        return x if x is not None and x in self.mlists else None

    def conv(self, code: str, src: object, dst: object, n: dict) -> str:
        if src == dst or src == NOTHING:
            return code
        if (src, dst) in ((INT, NINT), (LONG, NLONG)) or (src == NULL and dst in (NINT, NLONG)):
            return code
        if isinstance(src, tuple) and isinstance(dst, tuple):
            # Pair<A, B> to Pair<A?, B?>: values are unchanged.
            self.conv("", src[1], dst[1], n)
            self.conv("", src[2], dst[2], n)
            return code
        raise Reject(f"line {line(n)}: conversion from {show(src)} to {show(dst)}")

    def value(self, n: dict, dst: object | None = None) -> str:
        """An expression whose value is used (so a `MutableList` may not appear
        here: that would alias it)."""
        code, t = self.expr(n)
        if t == MLIST:
            raise Reject(f"line {line(n)}: a MutableList used as a value (aliasing; only through its methods)")
        return code if dst is None else self.conv(code, t, dst, n)

    def int_or_long(self, a: dict, b: dict, n: dict) -> tuple[str, str, str]:
        """Two `Int`/`Long` operands, the `Int` one widened if the other is `Long`
        (`Long.plus(Int)`, `Int.compareTo(Long)`, ...)."""
        (ca, ta), (cb, tb) = self.expr(a), self.expr(b)
        if ta not in (INT, LONG) or tb not in (INT, LONG):
            raise Reject(f"line {line(n)}: arithmetic on {show(ta)} and {show(tb)}")
        p = LONG if LONG in (ta, tb) else INT
        wa = f"(.i2l {ca})" if (ta, p) == (INT, LONG) else ca
        wb = f"(.i2l {cb})" if (tb, p) == (INT, LONG) else cb
        return wa, wb, p

    # -- literals ------------------------------------------------------------------
    def literal(self, n: dict) -> tuple[str, object]:
        kind, raw = n["kind"], n.get("src") or ""
        if kind == "Null":
            return "(.lit .null)", NULL
        if kind == "Boolean":
            if raw not in ("true", "false") or raw != n["value"]:
                raise Reject(f"line {line(n)}: boolean literal {raw}")
            return f"(.lit (.bool {raw}))", BOOL
        if kind in ("Int", "Long"):
            t = self.ty(n)
            m = DEC.fullmatch(raw)
            if not m or t != kind or (m.group(2) and kind != "Long"):
                raise Reject(f"line {line(n)}: numeric literal {raw} (only decimal Int and Long literals)")
            z = int(raw.removesuffix("L"))
            lo, hi = (INT_MIN, INT_MAX) if kind == "Int" else (LONG_MIN, LONG_MAX)
            if not lo <= z <= hi or str(z) != n["value"]:
                raise Reject(f"line {line(n)}: numeric literal {raw} outside {kind}")
            return f"(.lit (.{kind.lower()} {lean_int(z)}))", kind
        if kind == "String":
            raise Reject(f"line {line(n)}: strings (a string literal only as an exception message)")
        raise Reject(f"line {line(n)}: literal of kind {kind}")

    # -- expressions ---------------------------------------------------------------
    def expr(self, n: dict, stmt: bool = False) -> tuple[str, object]:
        """The Lean code of an expression and its slice type. `stmt`: in statement
        position (directly in a block in statement context), where the mutating
        calls of an owned `MutableList` may stand."""
        self.nesting += 1
        if self.nesting > MAX_NESTING:
            raise Reject(f"line {line(n)}: expression nesting deeper than {MAX_NESTING} (stack frame size)")
        try:
            return self.expr1(n, stmt)
        finally:
            self.nesting -= 1

    def expr1(self, n: dict, stmt: bool) -> tuple[str, object]:  # noqa: C901, PLR0911, PLR0912
        n = self.full(n)
        k = short(n).rsplit(".", 1)[-1]
        # A node FIR shares between two places is translated twice: harmless only
        # for reads of locals and literals (no effect, no allocation).
        if n["id"] in self.seen and not (k == "FirLiteralExpressionImpl" or self.local(n) is not None):
            raise Reject(f"line {line(n)}: a desugaring that evaluates {k} twice")
        self.seen.add(n["id"])
        if k == "FirLiteralExpressionImpl":
            return self.literal(n)
        if k == "FirPropertyAccessExpressionImpl":
            return self.access(n)
        if k == "FirSmartCastExpressionImpl":
            if not n["stable"]:
                raise Reject(f"line {line(n)}: unstable smart cast")
            code, t = self.expr(self.node(n["orig"]))
            st = self.ty(n)
            if not ((t, st) in ((NINT, INT), (NLONG, LONG)) or t == st):
                raise Reject(f"line {line(n)}: smart cast from {show(t)} to {show(st)}")
            return code, st
        if k in ("FirFunctionCallImpl", "FirComponentCallImpl"):
            return self.call(n, stmt)
        if k == "FirComparisonExpressionImpl":
            c = self.full(self.node(n["call"]))
            if self.cid(c) not in ("kotlin/Int.compareTo", "kotlin/Long.compareTo") or c["origin"] != "Operator":
                raise Reject(f"line {line(n)}: comparison by {self.cid(c)}")
            (arg,) = self.args(c)
            a, b, _ = self.int_or_long(self.recv(c), arg, n)
            return f"(.bin .{CMP[n['op']]} {a} {b})", BOOL
        if k == "FirEqualityOperatorCallImpl":
            return self.equality(n)
        if k == "FirBooleanOperatorExpressionImpl":
            a, b = self.value(self.node(n["l"]), BOOL), self.value(self.node(n["r"]), BOOL)
            return f"(.{'and' if n['op'] == 'AND' else 'or'} {a} {b})", BOOL
        if k == "FirCheckNotNullCallImpl":
            (a,) = self.args(n)
            code, t = self.expr(a)
            res = self.ty(n)
            if (t, res) not in ((NINT, INT), (NLONG, LONG)) and t != res:
                raise Reject(f"line {line(n)}: !! on {show(t)}")
            return f"(.notNull {code})", res
        if k == "FirElvisExpressionImpl":
            res = self.ty(n)
            if res == MLIST:
                raise Reject(f"line {line(n)}: ?: of a MutableList")
            a, ta = self.expr(self.node(n["l"]))
            if ta not in (NINT, NLONG, INT, LONG, NULL):
                raise Reject(f"line {line(n)}: ?: on {show(ta)}")
            b = self.value(self.node(n["r"]), res)
            return f"(.elvis {a} {b})", res
        if k == "FirWhenExpressionImpl":
            return self.when(n, stmt)
        if k in ("FirBlockImpl", "FirSingleExpressionBlock", "FirEmptyExpressionBlock"):
            return self.block(n, stmt)
        if k == "FirReturnExpressionImpl":
            if n["target"] != self.cur_id:
                raise Reject(f"line {line(n)}: return to another function")
            res = self.full(self.node(n["res"]))
            if self.ret == UNIT:
                code, t = self.expr(res)
                if t != UNIT:
                    raise Reject(f"line {line(n)}: return of {show(t)} from a Unit function")
                return f"(.ret {code})", NOTHING
            return f"(.ret {self.value(res, self.ret)})", NOTHING
        if k == "FirThrowExpressionImpl":
            return self.throw(n), NOTHING
        if k in ("FirBreakExpressionImpl", "FirContinueExpressionImpl"):
            if n.get("label") is not None or n["target"] not in self.loops:
                raise Reject(f"line {line(n)}: labels")
            if self.in_cond:
                raise Reject(f"line {line(n)}: break or continue inside a loop condition")
            return (".brk" if k.startswith("FirBreak") else ".cont"), NOTHING
        if k in ("FirWhileLoopImpl", "FirDoWhileLoopImpl"):
            return self.loop(n, stmt), UNIT
        if k == "FirVariableAssignmentImpl":
            return self.assign(n), UNIT
        if k == "FirPropertyImpl":
            return self.local_decl(n), UNIT
        if k == "FirUnitExpression":
            return "(.lit .unit)", UNIT
        if k == "FirDesugaredAssignmentValueReferenceExpressionImpl":
            return self.expr(self.node(n["of"]))
        if k == "FirNamedFunctionImpl":
            raise Reject(f"line {line(n)}: local functions")
        raise Reject(f"line {line(n)}: expression {k}")

    def access(self, n: dict) -> tuple[str, object]:
        x = self.local(n)
        t = self.ty(n)
        if x is not None:
            return f"(.var {x})", t
        cid = self.cid(n)
        if cid in CONSTANTS:
            kind, z = CONSTANTS[cid]
            if short(self.recv(n)) != "expressions.impl.FirResolvedQualifierImpl":
                raise Reject(f"line {line(n)}: constant {cid} through an expression")
            return f"(.lit (.{kind.lower()} {lean_int(z)}))", kind
        if cid in ("kotlin/collections/List.size", "kotlin/collections/Collection.size",
                   "kotlin/collections/MutableList.size"):
            return f"(.lcall .size {self.receiver(n)} [])", INT
        if cid in ("kotlin/Pair.first", "kotlin/Pair.second"):
            r = self.value(self.recv(n))
            return f"(.{'fst' if cid.endswith('first') else 'snd'} {r})", t
        raise Reject(f"line {line(n)}: property {cid or n.get('rname')} (outside the slice)")

    def receiver(self, n: dict) -> str:
        """A list receiver: a `List<Long>` value or an owned `MutableList` local,
        read at once."""
        r = self.full(self.recv(n))
        code, t = self.expr(r)
        if t == MLIST:
            if self.owned(r) is None:
                raise Reject(f"line {line(n)}: a MutableList other than an owned local")
            return code
        if t != LIST:
            raise Reject(f"line {line(n)}: list method on {show(t)}")
        return code

    def equality(self, n: dict) -> tuple[str, object]:
        if n["op"] not in ("EQ", "NOT_EQ"):
            raise Reject(f"line {line(n)}: identity equality (===, !==)")
        a, b = self.args(n)
        (ca, ta), (cb, tb) = self.expr(a), self.expr(b)
        op = "eq" if n["op"] == "EQ" else "ne"
        base = {NINT: INT, NLONG: LONG}
        ba, bb = base.get(ta, ta), base.get(tb, tb)
        if MLIST in (ta, tb):
            raise Reject(f"line {line(n)}: == on a MutableList")
        if NULL in (ta, tb):
            other = tb if ta == NULL else ta
            # `x == null` on a non-nullable `x` is legal Kotlin (a warning) and false.
            if other not in (NINT, NLONG, NULL, INT, LONG, BOOL, LIST):
                raise Reject(f"line {line(n)}: == null on {show(other)}")
        elif ba != bb or ba not in (INT, LONG, BOOL, LIST):
            raise Reject(f"line {line(n)}: == on {show(ta)} and {show(tb)}")
        return f"(.bin .{op} {ca} {cb})", BOOL

    def throw(self, n: dict) -> str:
        e = self.full(self.node(n["exc"]))
        cid = self.cid(e) if short(e) == "expressions.impl.FirFunctionCallImpl" else ""
        m = re.fullmatch(r"java/lang/(\w+)\.(\w+)", cid)
        if not m or m.group(1) != m.group(2) or m.group(1) not in EXCEPTIONS:
            raise Reject(f"line {line(n)}: throw of something other than <java.lang exception>(...)")
        args = self.args(e)
        if len(args) > 1 or (args and (short(args[0]) != "expressions.impl.FirLiteralExpressionImpl"
                                       or args[0]["kind"] != "String")):
            raise Reject(f"line {line(n)}: exception constructor arguments other than one string literal")
        return f"(.throw {lean_module.lean_str(m.group(1))})"

    def call(self, n: dict, stmt: bool) -> tuple[str, object]:  # noqa: C901, PLR0911, PLR0912
        r = self.ref(n)
        cid = r.get("cid") or ""
        t = self.ty(n)
        params = r.get("params") or []
        if n.get("targs") and not cid.startswith("kotlin/"):
            raise Reject(f"line {line(n)}: explicit type arguments")
        # The file's functions (root package): by resolved symbol.
        if r["symk"] == "FirNamedFunctionSymbol" and r["id"] in self.sym_of:
            f = self.sym_of[r["id"]]
            if n.get("recv") is not None or n.get("dr") is not None or n.get("er") is not None:
                raise Reject(f"line {line(n)}: qualified call of {f}")
            fparams = [self.ty(self.node(i), "rt") for i in self.funcs[f]["params"]]
            args = self.args(n)
            if len(args) != len(fparams):
                raise Reject(f"line {line(n)}: arity of {f}")
            self.graph[self.cur].add(f)
            codes = [self.value(a, p) for a, p in zip(args, fparams)]
            return f"(.call {lean_module.lean_str(f)} [{', '.join(codes)}])", t
        if cid in ("kotlin/Int.plus", "kotlin/Int.minus", "kotlin/Long.plus", "kotlin/Long.minus") \
                and params in (["kotlin/Int"], ["kotlin/Long"]):
            (arg,) = self.args(n)
            a, b, p = self.int_or_long(self.recv(n), arg, n)
            return f"(.bin .{'add' if cid.endswith('plus') else 'sub'} {a} {b})", p
        if cid in ("kotlin/Int.inc", "kotlin/Int.dec", "kotlin/Long.inc", "kotlin/Long.dec") and not params:
            a, ta = self.expr(self.recv(n))
            one = f"(.lit (.{ta.lower()} 1))" if ta in (INT, LONG) else None
            if one is None or not self.args(n) == []:
                raise Reject(f"line {line(n)}: {cid} on {show(ta)}")
            return f"(.bin .{'add' if cid.endswith('inc') else 'sub'} {a} {one})", ta
        if cid in ("kotlin/Int.unaryMinus", "kotlin/Long.unaryMinus") and not params:
            a, ta = self.expr(self.recv(n))
            return f"(.neg {a})", ta
        if cid == "kotlin/Boolean.not" and not params:
            return f"(.not {self.value(self.recv(n), BOOL)})", BOOL
        if cid in ("kotlin/Int.toLong", "kotlin/Long.toInt") and not params:
            src = INT if cid.startswith("kotlin/Int") else LONG
            a = self.value(self.recv(n), src)
            return (f"(.i2l {a})", LONG) if src == INT else (f"(.l2i {a})", INT)
        if cid in ("kotlin/comparisons/minOf", "kotlin/comparisons/maxOf") \
                and params in (["kotlin/Int", "kotlin/Int"], ["kotlin/Long", "kotlin/Long"]):
            self.no_recv(n)
            p = params[0].removeprefix("kotlin/")
            a, b = (self.value(x, p) for x in self.args(n))
            return f"(.{'min' if cid.endswith('minOf') else 'max'} {a} {b})", p
        if cid in ("kotlin/require", "kotlin/check") and params == ["kotlin/Boolean"]:
            self.no_recv(n)
            (c,) = self.args(n)
            cls = "IllegalArgumentException" if cid == "kotlin/require" else "IllegalStateException"
            return f"(.ite {self.value(c, BOOL)} (.lit .unit) (.throw {lean_module.lean_str(cls)}))", UNIT
        if cid in ("kotlin/Pair.Pair", "kotlin/to"):
            if not isinstance(t, tuple):
                raise Reject(f"line {line(n)}: Pair of {show(t)}")
            if cid == "kotlin/to":
                (b,) = self.args(n)
                a = self.recv(n)
            else:
                self.no_recv(n)
                a, b = self.args(n)
            return f"(.pair {self.value(a, t[1])} {self.value(b, t[2])})", t
        if cid in ("kotlin/Pair.component1", "kotlin/Pair.component2"):
            p = self.value(self.recv(n))
            return f"(.{'fst' if cid.endswith('1') else 'snd'} {p})", t
        return self.list_call(n, cid, params, t, stmt)

    def list_call(self, n: dict, cid: str, params: list, t: object, stmt: bool) -> tuple[str, object]:  # noqa: C901, PLR0911, PLR0912
        rt = (self.ref(n).get("recvT") or "")
        if cid in ("kotlin/collections/List.get", "kotlin/collections/MutableList.get") and params == ["kotlin/Int"]:
            (i,) = self.args(n)
            return f"(.lcall .get {self.receiver(n)} [{self.value(i, INT)}])", LONG
        if cid in ("kotlin/collections/List.isEmpty", "kotlin/collections/Collection.isEmpty",
                   "kotlin/collections/MutableList.isEmpty") and not params:
            return f"(.lcall .isEmpty {self.receiver(n)} [])", BOOL
        if cid == "kotlin/collections/List.subList" and params == ["kotlin/Int", "kotlin/Int"]:
            if self.ty(self.recv(n)) != LIST:
                raise Reject(f"line {line(n)}: subList of a MutableList (a view of a mutable list)")
            a, b = (self.value(x, INT) for x in self.args(n))
            return f"(.lcall .subList {self.receiver(n)} [{a}, {b}])", LIST
        if cid == "kotlin/collections/toList" and rt == "kotlin/collections/Iterable<T>" and not params:
            return f"(.lcall .toList {self.receiver(n)} [])", LIST
        if cid == "kotlin/collections/plus" and rt == "kotlin/collections/Collection<T>" \
                and params in (["kotlin/collections/Iterable<T>"], ["T"]):
            (a,) = self.args(n)
            if params == ["T"]:
                return f"(.lcall .plusElem {self.receiver(n)} [{self.value(a, LONG)}])", LIST
            return f"(.lcall .plus {self.receiver(n)} [{self.list_arg(a)}])", LIST
        if cid in ("kotlin/collections/listOf", "kotlin/collections/emptyList", "kotlin/collections/mutableListOf"):
            self.no_recv(n)
        if cid == "kotlin/collections/listOf" and t == LIST:
            if not params:
                return "(.mkList .empty [])", LIST
            if params == ["T"]:
                (a,) = self.args(n)
                return f"(.mkList .std [{self.value(a, LONG)}])", LIST
            if params == ["kotlin/Array<out T>"]:
                es = self.vararg(n)
                if len(es) < 2:
                    raise Reject(f"line {line(n)}: listOf with a vararg of {len(es)} elements")
                return f"(.mkList .arrays [{', '.join(es)}])", LIST
        if cid == "kotlin/collections/emptyList" and not params and t == LIST:
            return "(.mkList .empty [])", LIST
        if cid in ("kotlin/collections/mutableListOf", "kotlin/collections/toMutableList"):
            raise Reject(f"line {line(n)}: {cid.rsplit('/', 1)[1]} other than as the initializer of a local val")
        mut = {("kotlin/collections/MutableList.add", ("kotlin/Long",)): "add",
               ("kotlin/collections/MutableList.addAll", ("kotlin/collections/Collection<kotlin/Long>",)): "addAll",
               ("kotlin/collections/MutableList.set", ("kotlin/Int", "kotlin/Long")): "set"}
        if (cid, tuple(params)) in mut or (cid == "kotlin/collections/plusAssign"
                                           and rt == "kotlin/collections/MutableCollection<in T>"
                                           and params in (["T"], ["kotlin/collections/Iterable<T>"])):
            if not stmt:
                raise Reject(f"line {line(n)}: a MutableList mutation inside an expression (only as a statement)")
            x = self.owned(self.full(self.recv(n)))
            if x is None:
                raise Reject(f"line {line(n)}: mutation of a list other than an owned MutableList local")
            args = self.args(n)
            if cid == "kotlin/collections/plusAssign":
                m = "add" if params == ["T"] else "addAll"
                (a,) = args
                code = self.value(a, LONG) if m == "add" else self.list_arg(a)
                return f"(.block [(.mcall .{m} {x} [{code}]), (.lit .unit)])", UNIT
            m = mut[cid, tuple(params)]
            if m == "add":
                codes = [self.value(args[0], LONG)]
            elif m == "addAll":
                codes = [self.list_arg(args[0])]
            else:
                codes = [self.value(args[0], INT), self.value(args[1], LONG)]
            return f"(.mcall .{m} {x} [{', '.join(codes)}])", t
        raise Reject(f"line {line(n)}: function {cid} (outside the slice)")

    def list_arg(self, a: dict) -> str:
        """A list argument copied at once (`addAll`, `+`): a `List<Long>` value or an
        owned `MutableList` local."""
        a = self.full(a)
        code, t = self.expr(a)
        if t == MLIST and self.owned(a) is not None:
            return code
        if t != LIST:
            raise Reject(f"line {line(a)}: list argument of type {show(t)}")
        return code

    def vararg(self, n: dict) -> list[str]:
        (v,) = self.args(n)
        if short(v) != "expressions.impl.FirVarargArgumentsExpressionImpl":
            raise Reject(f"line {line(n)}: vararg argument other than a list of elements")
        return [self.value(self.full(e), LONG) for e in (self.node(i) for i in v["elems"])]

    def fresh_list(self, n: dict) -> str:
        """The initializer of an owned `MutableList` local: a fresh `ArrayList`."""
        n = self.full(n)
        cid = self.cid(n) if short(n) == "expressions.impl.FirFunctionCallImpl" else ""
        params = self.ref(n).get("params") if cid else None
        if cid == "kotlin/collections/mutableListOf":
            self.no_recv(n)
            if not params:
                return "(.mkList .std [])"
            if params == ["kotlin/Array<out T>"]:
                return f"(.mkList .std [{', '.join(self.vararg(n))}])"
        if cid == "kotlin/collections/toMutableList" and not params \
                and self.ref(n).get("recvT") in ("kotlin/collections/Collection<T>", "kotlin/collections/Iterable<T>"):
            return f"(.lcall .toMutableList {self.receiver(n)} [])"
        raise Reject(f"line {line(n)}: a MutableList initialised other than by mutableListOf or toMutableList")

    # -- statements ------------------------------------------------------------
    def block(self, n: dict, stmt: bool) -> tuple[str, object]:
        stmts = [self.full(self.node(i)) for i in n["stmts"]]
        names = [s.get("name") for s in stmts if short(s) == "declarations.impl.FirPropertyImpl"]
        if "<iterator>" in names:
            raise Reject(f"line {line(n)}: for loops (iterators)")
        codes = []
        t: object = UNIT
        for s in stmts:
            c, t = self.expr(s, stmt=stmt)
            codes.append(c)
        bt = self.ty(n)
        if bt == UNIT and t != UNIT:
            codes.append("(.lit .unit)")
        return f"(.block [{', '.join(codes)}])", bt if bt in (UNIT, NOTHING) else t

    def when(self, n: dict, stmt: bool) -> tuple[str, object]:
        if n["subj"] is not None:
            raise Reject(f"line {line(n)}: when with a subject")
        t = self.ty(n)
        used = n["usedAsExpr"]
        inner = stmt and not used
        branches = [self.full(self.node(i)) for i in n["branches"]]
        code = "(.lit .unit)"
        for i, b in enumerate(reversed(branches)):
            if b["guard"]:
                raise Reject(f"line {line(b)}: when guards")
            c = self.full(self.node(b["cond"]))
            res = self.full(self.node(b["res"]))
            rc, rt = self.expr(res, stmt=inner)
            if used and t != UNIT:
                if rt == MLIST:
                    raise Reject(f"line {line(b)}: a MutableList used as a value (aliasing; only through its methods)")
                rc = self.conv(rc, rt, t, b)
            if short(c) == "expressions.impl.FirElseIfTrueCondition":
                if i != 0:
                    raise RuntimeError("else branch not last")
                code = rc
            else:
                code = f"(.ite {self.value(c, BOOL)} {rc} {code})"
        if t == UNIT:
            code = f"(.block [{code}, (.lit .unit)])"
        return code, t

    def loop(self, n: dict, stmt: bool) -> str:
        """A loop. Its body is in statement position only if the loop is: a loop
        inside an expression (a branch of a value `if`) may not mutate an owned
        list, which an operand to its left may already have read (the Lean model
        reads a local's value, the JVM the list object at the call)."""
        if n.get("label") is not None:
            raise Reject(f"line {line(n)}: labels")
        self.loops.add(n["id"])
        self.in_cond += 1
        c = self.value(self.node(n["cond"]), BOOL)
        self.in_cond -= 1
        body, _ = self.expr(self.node(n["block"]), stmt=stmt)
        k = short(n)
        return f"(.while {c} {body})" if k.endswith("FirWhileLoopImpl") else f"(.doWhile {body} {c})"

    def assign(self, n: dict) -> str:
        lv = self.full(self.node(n["lv"]))
        if short(lv) == "expressions.impl.FirDesugaredAssignmentValueReferenceExpressionImpl":
            lv = self.full(self.node(lv["of"]))
        x = self.local(lv)
        if x is None:
            raise Reject(f"line {line(n)}: assignment to something other than a local")
        if x in self.mlists:
            raise Reject(f"line {line(n)}: assignment to a MutableList local")
        return f"(.assign {x} {self.value(self.node(n['rv']), self.slot_ty[x])})"

    def local_decl(self, p: dict) -> str:
        if not p["isLocal"] or p["delegate"] or p["recvParam"] or p["const"] or p["lateinit"]:
            raise Reject(f"line {line(p)}: delegated, const or lateinit properties")
        name = p["name"]
        if name.startswith("<") and name not in ("<destruct>", "<unary>"):
            raise Reject(f"line {line(p)}: desugared local {name}")
        t = self.ty(p, "rt")
        x = len(self.slots)
        if x >= MAX_LOCALS:
            raise Reject(f"line {line(p)}: more than {MAX_LOCALS} locals in a function (stack frame size)")
        self.slots[p["sym"]] = x
        self.slot_ty[x] = t
        init = p.get("init")
        if t == MLIST:
            if p["isVar"] or init is None:
                raise Reject(f"line {line(p)}: a MutableList local must be a val with an initializer")
            code = self.fresh_list(self.node(init))
            self.mlists.add(x)
            return f"(.assign {x} {code})"
        if not is_value_type(t):
            raise Reject(f"line {line(p)}: local of type {show(t)}")
        if init is None:
            return "(.block [])"
        return f"(.assign {x} {self.value(self.node(init), t)})"

    # -- functions ---------------------------------------------------------------
    def func(self, name: str, f: dict) -> str:
        self.cur, self.cur_id = name, f["id"]
        self.slots: dict[int, int] = {}
        self.slot_ty: dict[int, object] = {}
        self.mlists: set[int] = set()
        self.loops: set[int] = set()
        self.in_cond = 0
        self.seen: set[int] = set()
        self.nesting = 0
        self.ret = self.ty(f, "rt")
        ps = []
        for p in (self.node(i) for i in f["params"]):
            x = len(self.slots)
            self.slots[p["sym"]] = x
            t = self.ty(p, "rt")
            self.slot_ty[x] = t
            ps.append(f"({x}, {lean_ty(t)})")
        if f.get("body") is None:
            raise Reject(f"line {line(f)}: functions without a body")
        body, _ = self.expr(self.node(f["body"]), stmt=True)
        return (f"  {{ name := {lean_module.lean_str(name)}, params := [{', '.join(ps)}],\n"
                f"    body := {body} }}")

    def check_calls(self) -> None:
        """No recursion, and no call chain deeper than `MAX_CALL_DEPTH` functions:
        the JVM's stack is never reached, so no run ends in StackOverflowError.
        Depth-first search with an explicit stack (any number of functions)."""
        depth: dict[str, int] = {}
        state: dict[str, int] = {}
        for root in self.funcs:
            if root in state:
                continue
            path = [root]
            state[root] = 1
            todo = [iter(sorted(self.graph[root]))]
            while todo:
                g = next(todo[-1], None)
                f = path[-1]
                if g is None:
                    todo.pop()
                    path.pop()
                    state[f] = 2
                    depth[f] = 1 + max((depth[h] for h in self.graph[f]), default=0)
                    continue
                if state.get(g) == 1:
                    cyc = path[path.index(g):] + [g]
                    raise Reject(f"recursion {' -> '.join(cyc)} (the JVM's stack limit is not modelled)")
                if state.get(g) is None:
                    state[g] = 1
                    path.append(g)
                    todo.append(iter(sorted(self.graph[g])))
        deep = max(depth.values(), default=0)
        if deep > MAX_CALL_DEPTH:
            raise Reject(f"call chain of {deep} functions, deeper than {MAX_CALL_DEPTH} (stack depth)")
        # The stack of the heaviest chain, by the frames' sizes (callees have a
        # smaller depth than their callers, so they are summed first).
        heavy: dict[str, int] = {}
        for f in sorted(depth, key=lambda f: depth[f]):
            if f not in self.frames:
                raise Reject(f"no JVM method for function {f} (frame size unknown)")
            heavy[f] = frame_bytes(*self.frames[f]) + max((heavy[h] for h in self.graph[f]), default=0)
        worst = max(heavy, key=lambda f: heavy[f], default=None)
        if worst is not None and heavy[worst] > STACK_BUDGET:
            raise Reject(f"call chain from {worst} needs about {heavy[worst]} bytes of JVM stack, more than "
                         f"{STACK_BUDGET} (stack frame size)")

    def run(self) -> list[str]:
        out = [self.func(name, f) for name, f in self.funcs.items()]
        self.check_calls()
        # Last, so that a program too long for other reasons gets that reason.
        if len(self.funcs) > MAX_FUNCS:
            raise Reject(f"more than {MAX_FUNCS} functions (Lean elaboration time)")
        return out


def translate(path: str, module: str) -> str:
    tree, frames = dump(path)
    check_depth(tree)
    check_kinds(tree)
    t = Translator(tree, frames)
    out = lean_module.render(module, os.path.basename(path), "kt2lhl.py", t.run(),
                             imports="Kotlin.Semantics.Interp", opens="Kotlin")
    # Large literals (long lists of statements or elements) need more than Lean's
    # default recursion depth to elaborate: set it before the definitions.
    head = f"namespace {module}\nopen Kotlin\n"
    assert out.count(head) == 1
    return out.replace(head, head + "\nset_option maxRecDepth 100000\n", 1)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--module", required=True)
    a = ap.parse_args()
    # Exit 3 only for a deliberate rejection, as one line `REJECT <reason>`; any
    # other exception is a frontend bug (exit 1, an `error` in the drivers).
    # The translator recurses on expression nesting (bounded by MAX_NESTING and
    # MAX_FIR_DEPTH, checked first); json.load on the dump's depth.
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 4 * MAX_FIR_DEPTH + 1000))
    try:
        print(translate(a.src, a.module))
    except Reject as e:
        print("REJECT " + " ".join(str(e).split()), file=sys.stderr)
        sys.exit(3)


if __name__ == "__main__":
    main()
