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

"""Translate a Swift file's top-level functions into the Lean Swift slice
(`Languages/Swift/Semantics/Syntax.lean`).

    swift2lhl.py --src FILE.swift --module NS > out.lean

Compile first: the pinned `swiftc` (`oracle.toml`, `toolchain.py`) builds the file
with the pinned flags (`-Onone -swift-version 6 -module-name main`); a build error
is a rejection. Only then is the type-checked AST dumped as JSON
(`-dump-ast -dump-ast-format json`); the translator reads the type-checked fields
(`processed_init`, never `original_init`), identifies every library operation by
the USR the type checker resolved (never by name), and reads types through the
pinned `swift-demangle`. Every AST node kind has a verdict in `kinds.py` and
`FEATURES.md`; a rejected kind, or a node outside the shapes below, is a rejection
naming the construct and its line (fail-closed).

What the slice admits (anything else is rejected):

- top-level functions only (no other declarations, no top-level code), named by
  plain identifiers that are not reserved (`main`, `Swift`, `lhl*`), not
  overloaded, with unlabeled (`_ x: T`, or unnamed `_: T`) parameters without
  defaults, `inout` or variadics, no generics, `throws`, attributes or modifiers other than access;
- the types `Int`, `Bool`, `Int?`, `[Int]`, `ArraySlice<Int>` (not as a
  parameter), unlabeled tuples of these, and `()`;
- `let`/`var` locals (also destructuring `let (a, b) = t`), assignment to a local,
  `x[i] = e`, `x[i] op= e`, `x.append(e)`, `x.append(contentsOf: e)`, `x += e` on
  an array local, `x op= e` on an `Int` local, `_ = e`;
- decimal integer literals checked on their raw source text, `true`, `false`,
  `nil`; `+ - * / %` (trapping), `&+ &- &*` (wrapping), unary `-`,
  `< <= > >= == !=`, `! && ||`, `?:`, `??`, `!`, `Int.max`, `Int.min`, `min`,
  `max` on `Int`; `count`, `isEmpty`, `startIndex`, `endIndex`, `a[i]`,
  `a[lo..<hi]`, `Array(s)`, `a + b`, array literals, tuples, `t.0`;
- `if`/`else if`/`else`, `guard ... else`, `while` and `if` with Boolean
  conditions and `let x = e` optional bindings, `repeat`-`while`, `for x in a..<b`,
  `for x in a...b`, `for x in array_or_slice`, `break`, `continue` (no labels),
  `return`, `precondition(c)`, `precondition(c, "message")`, `fatalError()`,
  `fatalError("message")`, calls of the file's functions;
- at most `MAX_FUNCS` functions;
- no recursion (a cycle in the call graph), no call chain deeper than
  `MAX_CALL_DEPTH`, no function with more than `MAX_PARAMS` parameters or
  `MAX_LOCALS` locals, and no chain whose frames (measured: each function's stack
  adjustment in the compiled binary) exceed `STACK_BUDGET`; the AST depth is
  checked iteratively first;
- no list (a block's statements, an array literal's elements) longer than
  `MAX_LIST`, no function of more than `MAX_FUNC_NODES` nodes, no program of
  more than `MAX_NODES` (Lean elaboration).
A failure of a toolchain binary (a build error, a compiler crash, a timeout) is
a rejection naming the tool.
Standard library only, plus the pinned toolchain.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "Core", "Frontend"))
sys.path.insert(0, HERE)
import kinds  # noqa: E402
import lean_module  # noqa: E402
import toolchain  # noqa: E402

INT_MIN, INT_MAX = -2 ** 63, 2 ** 63 - 1
MAX_CALL_DEPTH = 64
MAX_PARAMS = 32
# The emitted module proves one `rfl` lookup theorem a function, each comparing its
# name with every earlier one: elaboration grows quadratically (measured on the
# pinned Lean: 150, 250, 400 trivial functions in 18, 46, 115 s on a loaded
# machine); 200 keeps it an order of magnitude under the driver's 300 s.
MAX_FUNCS = 200
MAX_LOCALS = 256
MAX_AST_DEPTH = 3000
MAX_NESTING = 200
# The stack the deepest call chain may use, by the frames of the compiled binary
# (each function's `sub $N, %rsp` plus its pushes and return address, read with
# the toolchain's llvm-objdump), against the main thread's stack, fixed by the
# oracle to RLIMIT_STACK = 8 MiB (hooks.STACK_BYTES). STACK_BUDGET leaves half of
# it, and FRAME_SLACK bytes a frame, for the runtime's own frames and margin.
STACK_BUDGET = 4 * 1024 * 1024
FRAME_SLACK = 256
# What the emitted module may hold, so that every accepted program elaborates
# under Lean's default heartbeats and well within the driver's 300 s (a node is
# one constructor application `(.` of the translation). Measured on the pinned
# Lean: one list of 10000 statements elaborates, of 11000 runs out of heartbeats
# (16000: maxRecDepth); an array literal of 14000 elements elaborates, of 16000
# does not; one function of 66000 nodes in lists of up to 6000 elaborates, of
# 88000 nodes in a list of 8000 does not; 101000 nodes in lists of at most 200
# elaborate, 152000 do not. A program of 378000 nodes (handwritten/heavy_stack)
# takes 107 s alone, 183 s on a loaded machine; 608000 nodes 110 s and 197 s.
MAX_LIST = 4000  # elements of one list: a block's statements, an array literal
MAX_FUNC_NODES = 40000  # nodes of one function
MAX_NODES = 400000  # nodes of the program
# Seconds each run of a toolchain binary may take (a timeout is a rejection).
TOOL_TIMEOUT = 300
RESERVED = {"main", "Swift", "print"}
IDENT = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
# Decimal digits. A leading zero does not make a literal octal in Swift (octal is
# written `0o17`), so `077` is the decimal 77.
DEC = re.compile(r"[0-9]+")
# The first token after `for`, past spaces and comments: `try`, `await` or `case`
# there make an effectful or pattern-matching loop. A backticked name is an
# identifier, never one of these keywords.
FOR_HEAD = re.compile(r"for(?:\s|//[^\n]*\n|/\*.*?\*/)*(`?)([A-Za-z_][A-Za-z0-9_]*)?", re.S)

# Library declarations by USR (the type checker's resolution).
BIN_OPS = {
    "s:Si1poiyS2i_SitFZ": "add", "s:Si1soiyS2i_SitFZ": "sub", "s:Si1moiyS2i_SitFZ": "mul",
    "s:Si1doiyS2i_SitFZ": "div", "s:Si1roiyS2i_SitFZ": "rem",
    "s:s17FixedWidthIntegerPsE2apoiyxx_xtFZ": "wadd", "s:s17FixedWidthIntegerPsE2asoiyxx_xtFZ": "wsub",
    "s:s17FixedWidthIntegerP2amoiyxx_xtFZ": "wmul",
    "s:Si1loiySbSi_SitFZ": "lt", "s:Si2leoiySbSi_SitFZ": "le", "s:Si1goiySbSi_SitFZ": "gt",
    "s:Si2geoiySbSi_SitFZ": "ge",
}
COMPOUND = {"s:Si2peoiyySiz_SitFZ": "add", "s:Si2seoiyySiz_SitFZ": "sub", "s:Si2meoiyySiz_SitFZ": "mul",
            "s:Si2deoiyySiz_SitFZ": "div", "s:Si2reoiyySiz_SitFZ": "rem"}
EQ_OPS = {  # (usr, operand type) -> is ==
    "s:Si2eeoiySbSi_SitFZ": True, "s:Si2neoiySbSi_SitFZ": False,
    "s:Sb2eeoiyS2b_SbtFZ": True,
    "s:SqsSQRzlE2eeoiySbxSg_ABtFZ": True,
    "s:SasSQRzlE2eeoiySbSayxG_ABtFZ": True,
    # Equatable.== as a protocol requirement (on a type whose conformance the
    # type checker picked: Int?, Bool, [Int]): equality by value either way.
    "s:SQ2eeoiySbx_xtFZ": True,
}
GENERIC_NE = "s:SQsRi_zRi0_zrlE2neoiySbx_xtFZ"   # Equatable.!= (x, x): by its substitution
GENERIC_NE_OPT = "s:SqsSQRzlE2neoiySbxSg_ABtFZ"
GENERIC_NE_ARR = "s:SasSQRzlE2neoiySbSayxG_ABtFZ"
NEG = "s:s13SignedNumericP1sopyxxFZ"
NOT = "s:Sb1nopyS2bFZ"
AND, OR = "s:Sb2aaoiyS2b_SbyKXKtKFZ", "s:Sb2oooiyS2b_SbyKXKtKFZ"
COALESCE = "s:s2qqoiyxxSgn_xyKXKtKRi_zlF"
MIN, MAX = "s:s3minyxx_xtSLRzlF", "s:s3maxyxx_xtSLRzlF"
INT_MAX_USR, INT_MIN_USR = "s:SZss17FixedWidthIntegerRzrlE3maxxvpZ", "s:SZss17FixedWidthIntegerRzrlE3minxvpZ"
RANGE_OPEN, RANGE_CLOSED = "s:SLsE3zzloiySnyxGx_xtFZ", "s:SLsE3zzzoiySNyxGx_xtFZ"
ARR_COUNT, SLICE_COUNT = "s:Sa5countSivp", "s:s10ArraySliceV5countSivp"
IS_EMPTY = "s:SlsE7isEmptySbvp"
START = {"s:Sa10startIndexSivp", "s:s10ArraySliceV10startIndexSivp"}
END = {"s:Sa8endIndexSivp", "s:s10ArraySliceV8endIndexSivp"}
ARR_INDEX, SLICE_INDEX = "s:SayxSicip", "s:s10ArraySliceVyxSicip"
ARR_SUB, SLICE_SUB = "s:Says10ArraySliceVyxGSnySiGcip", "s:s10ArraySliceVyAByxGSnySiGcip"
ARR_INIT_SEQ = "s:SaySayxGqd__c7ElementQyd__RszSTRd__lufc"
ARR_PLUS = "s:Sa1poiySayxGAB_ABtFZ"
ARR_PLUS_EQ = "s:Sa2peoiyySayxGz_ABtFZ"
APPEND = "s:Sa6appendyyxnF"
APPEND_SEQ = "s:Sa6append10contentsOfyqd__n_t7ElementQyd__RszSTRd__lF"
ARR_LITERAL = "s:Sa12arrayLiteralSayxGxd_tcfc"
INT_LITERAL = "s:Si22_builtinIntegerLiteralSiBI_tcfc"
BOOL_LITERAL = "s:Sb22_builtinBooleanLiteralSbBi1__tcfc"
STRING_LITERAL = "s:SS21_builtinStringLiteral17utf8CodeUnitCount7isASCIISSBp_BwBi1_tcfc"
PRECONDITION = "s:s12precondition__4file4lineySbyXK_SSyXKs12StaticStringVSutF"
FATAL = "s:s10fatalError_4file4lines5NeverOSSyXK_s12StaticStringVSutF"
OPTIONAL_INIT = "s:SqsRi_zRi0_zrlEyxSgxcfc"

INT, BOOL, NINT, ARR, SLICE, UNIT, NEVER = "Int", "Bool", "Int?", "[Int]", "ArraySlice<Int>", "()", "Never"


class Reject(Exception):
    pass


def tool(name: str, fn, *args, **kw):
    """`fn(*args, **kw)`, a run of the toolchain binary `name`: its failure to run
    (a timeout, a non-zero exit where one is checked, a malformed answer) is a
    rejection naming the tool, never a frontend crash."""
    try:
        return fn(*args, **kw)
    except subprocess.TimeoutExpired as e:
        raise Reject(f"{name} failed: no result within {e.timeout:g} s") from e
    except subprocess.CalledProcessError as e:
        raise Reject(f"{name} failed: exit {e.returncode}: {(e.stderr or '').strip()[-300:]}") from e
    except (OSError, toolchain.ToolchainError) as e:
        raise Reject(f"{name} failed: {e}") from e


def kind(n: dict) -> str:
    return n.get("_kind", "")


def line_of(text: str, n: dict) -> object:
    r = n.get("range")
    return text.count("\n", 0, r["start"]) + 1 if r else "?"


# The objects of the dump that are not AST nodes (read where they occur).
HELPERS = {"source_file", "compiler_version", "argument", "argument_list", "decl_ref", "decl_name", "base_name",
           "function_ref_info", "pattern_entry", "pattern", "parameter_list", "substitution_map", "substitution",
           "conformance", "normal_conformance", "specialized_conformance", "builtin_conformance",
           "conformance_context", "has_initial_value_attr", "has_storage_attr", "access_control_attr",
           "captured_value", "range"}
# Fields the translator never reads: the parse before type checking, and the
# compiler's own lowering of a `for` loop (an iterator protocol loop over opaque
# values) whose source, `parsed_sequence` and `body`, is translated instead.
UNREAD = ("original_init", "desugared_loop")


def check_tree(text: str, root: dict) -> None:
    """Every node kind classified and not rejected, the depth bounded; iterative."""
    stack = [(root, 0)]
    while stack:
        n, d = stack.pop()
        if isinstance(n, list):
            stack.extend((x, d) for x in n)
            continue
        if not isinstance(n, dict):
            continue
        k = kind(n)
        if d > MAX_AST_DEPTH:
            raise Reject(f"line {line_of(text, n)}: AST deeper than {MAX_AST_DEPTH} (nesting)")
        if k in kinds.NODES:
            v = kinds.NODES[k]
            if v[0] == kinds.REJECTED:
                raise Reject(f"line {line_of(text, n)}: {v[1]} ({k})")
        elif k and k not in HELPERS:
            raise Reject(f"line {line_of(text, n)}: unclassified dump object {k}")
        for key, v in n.items():
            if key not in UNREAD:
                stack.append((v, d + 1))


def frames(binary: str) -> dict[str, int]:
    """`{function symbol: frame bytes}` of the compiled program: return address,
    pushes and `sub $N, %rsp` of each function's prologue (llvm-objdump of the
    pinned toolchain)."""
    objdump = os.path.join(toolchain.home(), "usr", "bin", "llvm-objdump")
    r = tool("llvm-objdump", subprocess.run, [objdump, "-d", "--no-show-raw-insn", binary],
             capture_output=True, text=True, env=toolchain.env(), check=True, timeout=TOOL_TIMEOUT)
    out: dict[str, int] = {}
    cur = None
    insns = 0
    for ln in r.stdout.splitlines():
        m = re.match(r"^[0-9a-f]+ <(.*)>:$", ln)
        if m:
            cur, insns = m.group(1), 0
            out[cur] = 8
            continue
        if cur is None or insns > 12:
            continue
        insns += 1
        if re.search(r"\tpushq\t", ln):
            out[cur] += 8
        mm = re.search(r"\tsubq\t\$0x([0-9a-f]+), %rsp", ln)
        if mm:
            out[cur] += int(mm.group(1), 16)
    return out


def compile_and_dump(path: str) -> tuple[dict, str, dict[str, int]]:
    text_bytes = open(path, "rb").read()
    bad = next((i for i, c in enumerate(text_bytes) if not (32 <= c < 127 or c in (9, 10))), None)
    if bad is not None:
        raise Reject(f"line {text_bytes[:bad].count(10) + 1}: source text other than printable ASCII, tabs "
                     "and newlines")
    text = text_bytes.decode()
    toolchain.check()
    with tempfile.TemporaryDirectory(prefix="swift2lhl-") as t:
        src = os.path.join(t, "prog.swift")
        shutil.copyfile(path, src)
        # The oracle builds with the same compiler and flags: a program the
        # compiler does not build (an error, a crash, a timeout) has no run to
        # agree with.
        b = tool("swiftc", toolchain.build, [src], os.path.join(t, "prog"), timeout=TOOL_TIMEOUT)
        if b.returncode != 0:
            if "Stack dump" in b.stderr or "PLEASE submit a bug report" in b.stderr:
                if "stack overflow" in b.stderr.lower() or "Segmentation" in b.stderr:
                    raise Reject("swiftc: the compiler crashed on the program (nesting too deep)")
                last = [ln for ln in b.stderr.splitlines() if ln.strip() and not ln.startswith((" ", "\t"))]
                raise Reject(f"swiftc failed: the compiler crashed ({(last or ['no message'])[-1][:200]})")
            m = re.search(r":(\d+):\d+: error: (.*)", b.stderr)
            raise Reject("swiftc: " + (f"line {m.group(1)}: {m.group(2)}" if m else b.stderr.strip()[-300:]))
        fr = frames(os.path.join(t, "prog"))
        out = os.path.join(t, "ast.json")
        d = tool("swiftc -dump-ast", toolchain.dump_ast, src, out, timeout=TOOL_TIMEOUT)
        if d.returncode != 0:
            raise Reject(f"swiftc -dump-ast failed after a successful build: {d.stderr.strip()[-300:]}")
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 4 * MAX_AST_DEPTH + 1000))
        try:
            tree = json.load(open(out))
        except RecursionError as e:
            raise Reject("AST deeper than the JSON reader's limit (nesting)") from e
        except (OSError, ValueError) as e:
            raise Reject(f"swiftc -dump-ast failed: no JSON tree ({e})") from e
        return tree, text, fr


def size(code: str) -> tuple[int, int]:
    """(nodes, longest list) of an emitted Lean term: its constructor applications
    `(.`, and the most elements of one `[...]`; string literals skipped."""
    nodes = longest = 0
    stack: list[list] = []  # [bracket, elements so far, any element yet]
    i = 0
    while i < len(code):
        c = code[i]
        if c == '"':
            i += 1
            while code[i] != '"':
                i += 2 if code[i] == "\\" else 1
        elif c in "([":
            if stack and stack[-1][0] == "[":
                stack[-1][2] = True
            if c == "(" and code.startswith("(.", i):
                nodes += 1
            stack.append([c, 0, False])
        elif c in ")]":
            b, n, any_ = stack.pop()
            if b == "[":
                longest = max(longest, n + any_)
        elif c == "," and stack and stack[-1][0] == "[":
            stack[-1][1] += 1
        elif not c.isspace() and stack and stack[-1][0] == "[":
            stack[-1][2] = True
        i += 1
    return nodes, longest


def lean_int(z: int) -> str:
    return f"({z})" if z < 0 else str(z)


class Translator:  # noqa: PLR0904
    def __init__(self, tree: dict, text: str, frame_bytes: dict[str, int]) -> None:
        self.text = text
        self.frame_bytes = frame_bytes
        self.types: dict[str, object] = {}
        self.funcs: dict[str, dict] = {}
        self.usr_of: dict[str, str] = {}
        self.pending_fn_types: list[tuple[dict, str]] = []
        if tree.get("_kind") != "source_file":
            raise RuntimeError("not a source file")
        for d in tree.get("items", []):
            if kind(d) != "func_decl":
                raise Reject(f"line {self.line(d)}: top-level {kind(d)} (only functions)")
            self.declare(d)
        self.graph: dict[str, set[str]] = {f: set() for f in self.funcs}

    def line(self, n: dict) -> object:
        return line_of(self.text, n)

    def src(self, n: dict) -> str:
        r = n.get("range")
        return self.text[r["start"]:r["end"] + 1] if r else ""

    # -- types -----------------------------------------------------------------
    def check_fn_types(self) -> None:
        """A function's type is `(params) -> result`, nothing else (no throws,
        async, sending, isolation): by the pinned demangler."""
        names = [t for _, t in self.pending_fn_types]
        for (f, _), s in zip(self.pending_fn_types, tool("swift-demangle", toolchain.demangle, names)):
            if re.search(r"\b(throws|async|rethrows|sending|isolated|nonisolated)\b|@", s):
                raise Reject(f"line {self.line(f)}: generics, throws, attributes or modifiers on a function ({s})")

    def demangle_all(self, tree: dict) -> None:
        names = set()
        stack = [tree]
        while stack:
            x = stack.pop()
            if isinstance(x, dict):
                for k, v in x.items():
                    if k in ("type", "interface_type", "result") and isinstance(v, str) and v.startswith("$s"):
                        names.add(v)
                    elif k not in UNREAD:
                        stack.append(v)
            elif isinstance(x, list):
                stack.extend(x)
        names = sorted(names)
        for i in range(0, len(names), 200):
            chunk = names[i:i + 200]
            for m, s in zip(chunk, tool("swift-demangle", toolchain.demangle, chunk)):
                self.types[m] = self.parse_type(s)

    @staticmethod
    def parse_type(s: str) -> object:
        """A demangled type as a slice type, or ("bad", s)."""
        s = s.strip()
        simple = {"Swift.Int": INT, "Swift.Bool": BOOL, "Swift.Int?": NINT, "[Swift.Int]": ARR,
                  "Swift.ArraySlice<Swift.Int>": SLICE, "()": UNIT, "Swift.Never": NEVER}
        if s in simple:
            return simple[s]
        if s.startswith("(") and s.endswith(")"):
            parts, depth, cur = [], 0, ""
            for c in s[1:-1]:
                if c in "([<":
                    depth += 1
                elif c in ")]>":
                    depth -= 1
                if c == "," and depth == 0:
                    parts.append(cur)
                    cur = ""
                else:
                    cur += c
            parts.append(cur)
            if len(parts) >= 2 and all(":" not in p for p in parts):
                ts = [Translator.parse_type(p) for p in parts]
                if all(t in (INT, BOOL, NINT, ARR, SLICE) or (isinstance(t, tuple) and t[0] == "tup")
                       for t in ts):
                    return ("tup", tuple(ts))
        return ("bad", s)

    def ty(self, n: dict, key: str = "type") -> object:
        t = self.types.get(n.get(key, ""), ("bad", n.get(key, "")))
        if isinstance(t, tuple) and t[0] == "bad":
            raise Reject(f"line {self.line(n)}: type {t[1] or '?'} (outside the slice)")
        return t

    @staticmethod
    def show(t: object) -> str:
        if isinstance(t, tuple):
            return "(" + ", ".join(Translator.show(x) for x in t[1]) + ")"
        return str(t)

    # -- declarations ----------------------------------------------------------
    def fname(self, f: dict) -> str:
        return f["name"]["base_name"]["name"]

    @staticmethod
    def pname(p: dict) -> str | None:
        """A parameter's name; None for an unnamed one (`_: Int`, a slot nobody reads)."""
        return p["name"]["base_name"]["name"] if "name" in p else None

    def declare(self, f: dict) -> None:
        name = self.fname(f)
        if not IDENT.fullmatch(name) or name in RESERVED or name.lower().startswith("lhl"):
            raise Reject(f"line {self.line(f)}: the function name {name} is reserved or not a plain identifier")
        if name in self.funcs:
            raise Reject(f"line {self.line(f)}: overloaded function {name}")
        if f.get("generic_signature") or f.get("thrown_type") or "attrs" in f or f.get("access") not in \
                ("internal", "private", "fileprivate", "public") or f.get("nonisolated") or f.get("static") \
                or f.get("mutating") or f.get("async"):
            raise Reject(f"line {self.line(f)}: generics, throws, attributes or modifiers on a function")
        # Untyped `throws` leaves `thrown_type` empty: the function type says it.
        self.pending_fn_types.append((f, f.get("interface_type", "")))
        params = f["params"].get("params", [])
        if len(params) > MAX_PARAMS:
            raise Reject(f"line {self.line(f)}: more than {MAX_PARAMS} parameters")
        for p in params:
            extra = set(p) - {"_kind", "decl_context", "interface_type", "name"}
            if extra:
                raise Reject(f"line {self.line(f)}: parameter {self.pname(p) or '_'} with "
                             f"{sorted(extra)[0]} (only unlabeled parameters without defaults, inout or variadics)")
        if "body" not in f:
            raise Reject(f"line {self.line(f)}: functions without a body")
        self.funcs[name] = f
        self.usr_of[f["usr"]] = name

    # -- helpers ---------------------------------------------------------------
    def decl_ref(self, n: dict) -> dict:
        d = n.get("decl")
        if not isinstance(d, dict) or kind(d) != "decl_ref":
            raise Reject(f"line {self.line(n)}: unresolved reference")
        return d

    def fn_usr(self, fn: dict) -> tuple[str, dict]:
        """The USR of a call's callee: through implicit function conversions and a
        `dot_syntax_call_expr` (an operator of a type: `Int.+`)."""
        while kind(fn) == "function_conversion_expr":
            fn = fn["sub_expr"]
        if kind(fn) == "dot_syntax_call_expr":
            base = fn["args"]["args"][0]["expr"]
            if kind(base) != "type_expr":
                raise Reject(f"line {self.line(fn)}: method call on a value (only operators of a type)")
            fn = fn["fn"]
            while kind(fn) == "function_conversion_expr":
                fn = fn["sub_expr"]
        if kind(fn) != "declref_expr":
            raise Reject(f"line {self.line(fn)}: call of a {kind(fn)} (only named functions)")
        d = self.decl_ref(fn)
        return d["decl_usr"], fn

    def args(self, n: dict) -> list[dict]:
        al = n.get("args") or {}
        out = []
        for a in al.get("args", []):
            if a.get("inout"):
                raise Reject(f"line {self.line(n)}: inout arguments")
            out.append(a["expr"])
        return out

    def local(self, n: dict) -> int | None:
        if kind(n) == "load_expr":
            n = n["sub_expr"]
        if kind(n) != "declref_expr":
            return None
        d = self.decl_ref(n)
        if d["decl_usr"]:
            return None
        r = n.get("range")
        key = d["base_name"]
        slot = self.resolve(key, r["start"] if r else None)
        if slot is None:
            raise Reject(f"line {self.line(n)}: reference to {key} outside the function's locals")
        return slot

    def resolve(self, name: str, pos: int | None) -> int | None:
        """The slot of local `name` visible at source offset `pos`: the innermost
        declaration in scope (scopes as nested source ranges)."""
        for sc in reversed(self.scopes):
            if name in sc["vars"]:
                return sc["vars"][name]
        return None

    # -- expressions -------------------------------------------------------------
    def expr(self, n: dict) -> tuple[str, object]:
        self.nesting += 1
        if self.nesting > MAX_NESTING:
            raise Reject(f"line {self.line(n)}: expression nesting deeper than {MAX_NESTING}")
        try:
            return self.expr1(n)
        finally:
            self.nesting -= 1

    def value(self, n: dict, want: object | None = None) -> str:
        code, t = self.expr(n)
        if want is not None and t != want:
            raise Reject(f"line {self.line(n)}: {self.show(t)} where {self.show(want)} is expected")
        return code

    def literal_int(self, n: dict) -> int:
        """An integer literal, from its raw source text (decimal only, in range),
        never from the dump's folded value."""
        b = n.get("builtin_initializer")
        if not b or b.get("decl_usr") != INT_LITERAL or self.ty(n) != INT:
            raise Reject(f"line {self.line(n)}: integer literal of a type other than Int")
        # The dump's range runs from the first to the start of the last token; the
        # literal is the token at the last position: its characters are
        # [0-9A-Za-z_] (hex, binary, octal, underscores, exponent letters); a `.`
        # would make it a floating-point literal, another node kind.
        r = n.get("range")
        if not r:
            raise Reject(f"line {self.line(n)}: integer literal without a source position")
        head = self.text[r["start"]:r["end"]]
        tok = re.match(r"[0-9A-Za-z_]*", self.text[r["end"]:]).group(0)
        raw = head + tok
        neg = bool(n.get("negative"))
        if neg != head.startswith("-") or head.lstrip("-").strip() != "":
            raise Reject(f"line {self.line(n)}: integer literal {raw} (only decimal literals)")
        digits = tok
        if not DEC.fullmatch(digits) or digits != n.get("value"):
            raise Reject(f"line {self.line(n)}: integer literal {raw} (only decimal literals)")
        z = -int(digits) if neg else int(digits)
        if not INT_MIN <= z <= INT_MAX:
            raise Reject(f"line {self.line(n)}: integer literal {raw} outside Int")
        return z

    def expr1(self, n: dict) -> tuple[str, object]:  # noqa: C901, PLR0911, PLR0912
        k = kind(n)
        if k == "paren_expr":
            return self.expr(n["sub_expr"])
        if k == "load_expr":
            return self.expr(n["sub_expr"])
        if k == "integer_literal_expr":
            return f"(.lit (.int {lean_int(self.literal_int(n))}))", INT
        if k == "boolean_literal_expr":
            b = n.get("builtin_initializer") or {}
            if b.get("decl_usr") != BOOL_LITERAL or n.get("value") not in ("true", "false"):
                raise Reject(f"line {self.line(n)}: boolean literal of a type other than Bool")
            return f"(.lit (.bool {n['value']}))", BOOL
        if k == "nil_literal_expr":
            if self.ty(n) != NINT:
                raise Reject(f"line {self.line(n)}: nil of a type other than Int?")
            return "(.lit .none)", NINT
        if k == "declref_expr":
            x = self.local(n)
            if x is None:
                raise Reject(f"line {self.line(n)}: reference to {self.decl_ref(n)['base_name']} (not a local)")
            return f"(.var {x})", self.ty(n)
        if k == "inject_into_optional":
            return f"(.some {self.value(n['sub_expr'], INT)})", NINT
        if k == "force_value_expr":
            return f"(.force {self.value(n['sub_expr'], NINT)})", INT
        if k == "ternary_expr":
            t = self.ty(n)
            c = self.value(n["cond_expr"], BOOL)
            return f"(.cond {c} {self.value(n['then_expr'], t)} {self.value(n['else_expr'], t)})", t
        if k == "tuple_expr":
            if n.get("names") and any(n["names"]) if isinstance(n.get("names"), list) else n.get("names"):
                raise Reject(f"line {self.line(n)}: labeled tuples")
            t = self.ty(n)
            if t == UNIT and not n.get("elements"):
                return "(.lit .unit)", UNIT
            if not isinstance(t, tuple):
                raise Reject(f"line {self.line(n)}: tuple of type {self.show(t)}")
            es = [self.value(e, et) for e, et in zip(n.get("elements", []), t[1])]
            return f"(.tup [{', '.join(es)}])", t
        if k == "tuple_element_expr":
            base, bt = self.expr(n["base"])
            i = int(n["field #"])
            if not isinstance(bt, tuple) or i >= len(bt[1]):
                raise Reject(f"line {self.line(n)}: tuple element of {self.show(bt)}")
            return f"(.proj {base} {i})", bt[1][i]
        if k == "array_expr":
            init = n.get("initializer") or {}
            if init.get("decl_usr") != ARR_LITERAL or self.ty(n) != ARR:
                raise Reject(f"line {self.line(n)}: array literal of a type other than [Int]")
            es = [self.value(e, INT) for e in n.get("elements", [])]
            return f"(.arr [{', '.join(es)}])", ARR
        if k == "member_ref_expr":
            return self.member(n)
        if k == "subscript_expr":
            return self.subscript(n)
        if k in ("binary_expr", "prefix_unary_expr", "call_expr"):
            return self.call(n)
        if k == "autoclosure_expr":
            return self.expr(n["single_expr_body"])
        raise Reject(f"line {self.line(n)}: expression {k}")

    def member(self, n: dict) -> tuple[str, object]:
        usr = self.decl_ref(n)["decl_usr"]
        base = n["base"]
        if usr in (INT_MAX_USR, INT_MIN_USR):
            if kind(base) != "type_expr" or self.ty(n) != INT:
                raise Reject(f"line {self.line(n)}: max/min of a type other than Int")
            return f"(.lit (.int {lean_int(INT_MAX if usr == INT_MAX_USR else INT_MIN)}))", INT
        if usr in (ARR_COUNT, SLICE_COUNT):
            return f"(.count {self.seq(base)})", INT
        if usr == IS_EMPTY:
            return f"(.isEmpty {self.seq(base)})", BOOL
        if usr in START:
            return f"(.startIndex {self.seq(base)})", INT
        if usr in END:
            return f"(.endIndex {self.seq(base)})", INT
        raise Reject(f"line {self.line(n)}: member {self.decl_ref(n)['base_name']} ({usr or 'local'})")

    def seq(self, n: dict) -> str:
        # A read of an element or property of a `var` array is dumped with the
        # base as `inout` (a mutable access) even when only read: a local's value.
        if kind(n) == "inout_expr":
            x = self.local(n["sub_expr"])
            if x is None or kind(n["sub_expr"]) != "declref_expr":
                raise Reject(f"line {self.line(n)}: inout access to something other than a local")
            n = n["sub_expr"]
        code, t = self.expr(n)
        if t not in (ARR, SLICE):
            raise Reject(f"line {self.line(n)}: collection operation on {self.show(t)}")
        return code

    def range_args(self, r: dict) -> tuple[str, str, bool]:
        """`lo..<hi` / `lo...hi` (a `binary_expr` of the range operator)."""
        if kind(r) == "paren_expr":
            r = r["sub_expr"]
        if kind(r) != "binary_expr":
            raise Reject(f"line {self.line(r)}: range other than lo..<hi or lo...hi")
        usr, _ = self.fn_usr(r["fn"])
        if usr not in (RANGE_OPEN, RANGE_CLOSED):
            raise Reject(f"line {self.line(r)}: range other than lo..<hi or lo...hi")
        lo, hi = self.args(r)
        return self.value(lo, INT), self.value(hi, INT), usr == RANGE_CLOSED

    def subscript(self, n: dict) -> tuple[str, object]:
        usr = self.decl_ref(n)["decl_usr"]
        if usr not in (ARR_INDEX, SLICE_INDEX, ARR_SUB, SLICE_SUB):
            raise Reject(f"line {self.line(n)}: subscript {usr or '?'} (outside the slice)")
        (arg,) = self.args(n)
        if usr in (ARR_INDEX, SLICE_INDEX):
            return f"(.index {self.seq(n['base'])} {self.value(arg, INT)})", INT
        if usr in (ARR_SUB, SLICE_SUB):
            b = self.seq(n["base"])
            lo, hi, closed = self.range_args(arg)
            if closed:
                raise Reject(f"line {self.line(n)}: closed-range subscripts (lo...hi)")
            return f"(.sub {b} {lo} {hi})", SLICE
        raise Reject(f"line {self.line(n)}: subscript {usr or '?'} (outside the slice)")

    def call(self, n: dict) -> tuple[str, object]:  # noqa: C901, PLR0911, PLR0912
        fn = n["fn"]
        if kind(fn) == "constructor_ref_call_expr":
            usr, _ = self.fn_usr(fn["fn"])
            # The initializer first: only then is its arity known (Int(), Array(repeating:count:)).
            if usr not in (ARR_INIT_SEQ, OPTIONAL_INIT):
                raise Reject(f"line {self.line(n)}: initializer {usr} (outside the slice)")
            args = self.args(n)
            if len(args) != 1 or (n.get("args") or {}).get("labels"):
                raise Reject(f"line {self.line(n)}: initializer {usr} with labels or another arity")
            (a,) = args
            if usr == ARR_INIT_SEQ and self.ty(n) == ARR:
                return f"(.toArray {self.seq(a)})", ARR
            if usr == OPTIONAL_INIT and self.ty(n) == NINT:
                return f"(.some {self.value(a, INT)})", NINT
            raise Reject(f"line {self.line(n)}: initializer {usr} (outside the slice)")
        usr, ref = self.fn_usr(fn)
        args = self.args(n)
        t = self.ty(n)
        if usr in self.usr_of:
            f = self.usr_of[usr]
            self.graph[self.cur].add(f)
            ptys = [self.ty(p, "interface_type") for p in self.funcs[f]["params"].get("params", [])]
            if len(ptys) != len(args) or (n.get("args") or {}).get("labels"):
                raise Reject(f"line {self.line(n)}: call of {f} with labels or another arity")
            codes = [self.value(a, pt) for a, pt in zip(args, ptys)]
            return f"(.call {lean_module.lean_str(f)} [{', '.join(codes)}])", t
        if usr in BIN_OPS:
            a, b = (self.value(x, INT) for x in args)
            return f"(.bin .{BIN_OPS[usr]} {a} {b})", t
        if usr in EQ_OPS or usr in (GENERIC_NE, GENERIC_NE_OPT, GENERIC_NE_ARR):
            (ca, ta), (cb, tb) = self.expr(args[0]), self.expr(args[1])
            if ta != tb or ta not in (INT, BOOL, NINT, ARR):
                raise Reject(f"line {self.line(n)}: == or != on {self.show(ta)} and {self.show(tb)}")
            is_eq = EQ_OPS.get(usr, False)
            return f"(.eq {'true' if is_eq else 'false'} {ca} {cb})", BOOL
        if usr == NEG:
            # `-x`, also `-(5)`; `-5` is a negative literal, not this operator.
            (a,) = args
            return f"(.neg {self.value(a, INT)})", INT
        if usr == NOT:
            return f"(.not {self.value(args[0], BOOL)})", BOOL
        if usr in (AND, OR):
            a, b = (self.value(x, BOOL) for x in args)
            return f"(.{'and' if usr == AND else 'or'} {a} {b})", BOOL
        if usr == COALESCE:
            if t != INT:
                raise Reject(f"line {self.line(n)}: ?? of type {self.show(t)}")
            return f"(.coalesce {self.value(args[0], NINT)} {self.value(args[1], INT)})", INT
        if usr in (MIN, MAX):
            if len(args) != 2 or t != INT:
                raise Reject(f"line {self.line(n)}: min/max other than of two Ints")
            a, b = (self.value(x, INT) for x in args)
            return f"(.{'min' if usr == MIN else 'max'} {a} {b})", INT
        if usr == ARR_PLUS:
            a, b = (self.value(x, ARR) for x in args)
            return f"(.concat {a} {b})", ARR
        if usr in (PRECONDITION, FATAL, APPEND, APPEND_SEQ, ARR_PLUS_EQ) or usr in COMPOUND:
            raise Reject(f"line {self.line(n)}: {ref['decl']['base_name'] if 'decl' in ref else usr} "
                         "used as a value (only as a statement)")
        raise Reject(f"line {self.line(n)}: function {self.decl_ref(ref)['base_name']} ({usr or 'local'}) "
                     "outside the slice")

    # -- statements ------------------------------------------------------------
    def message_ok(self, args: list[dict], n: dict) -> None:
        """The message argument of precondition/fatalError: a string literal (an
        autoclosure of one) or the default; file and line defaulted."""
        for a in args:
            if kind(a) == "default_argument_expr":
                continue
            body = a["single_expr_body"] if kind(a) == "autoclosure_expr" else a
            if kind(body) != "string_literal_expr" or (body.get("builtin_initializer") or {}).get(
                    "decl_usr") != STRING_LITERAL:
                raise Reject(f"line {self.line(n)}: message other than a string literal")

    def stmt_call(self, n: dict) -> str:  # noqa: C901, PLR0911
        """An expression statement whose value is `()`: a mutation, a trap, or a
        call of a `()` function (also any other expression, discarded)."""
        k = kind(n)
        if k in ("call_expr", "binary_expr"):
            fn = n["fn"]
            if kind(fn) == "dot_syntax_call_expr" and kind(fn["args"]["args"][0]["expr"]) != "type_expr":
                usr, _ = self.fn_usr(fn["fn"])
                base = fn["args"]["args"][0]["expr"]
                if usr in (APPEND, APPEND_SEQ):
                    x = self.target(base, ARR)
                    (a,) = self.args(n)
                    if usr == APPEND:
                        return f"(.append {x} {self.value(a, INT)})"
                    code, at = self.expr(a)
                    if at == SLICE:
                        code = f"(.toArray {code})"
                    elif at != ARR:
                        raise Reject(f"line {self.line(n)}: append(contentsOf:) of {self.show(at)}")
                    return f"(.appendAll {x} {code})"
                raise Reject(f"line {self.line(n)}: method {usr} (outside the slice)")
            usr, _ = self.fn_usr(fn)
            if usr in (PRECONDITION, FATAL):
                args = self.args(n)
                if usr == PRECONDITION:
                    c = args[0]
                    if kind(c) != "autoclosure_expr":
                        raise RuntimeError("precondition without an autoclosure")
                    self.message_ok(args[1:], n)
                    return f"(.ite [.bool {self.value(c['single_expr_body'], BOOL)}] .skip .trap)"
                self.message_ok(args, n)
                return ".trap"
            if usr in COMPOUND or usr == ARR_PLUS_EQ:
                a0 = n["args"]["args"][0]
                if not a0.get("inout") or kind(a0["expr"]) != "inout_expr":
                    raise RuntimeError("compound assignment without inout")
                dest = a0["expr"]["sub_expr"]
                rhs = n["args"]["args"][1]["expr"]
                if usr == ARR_PLUS_EQ:
                    x = self.target(dest, ARR)
                    return f"(.appendAll {x} {self.value(rhs, ARR)})"
                op = COMPOUND[usr]
                if kind(dest) == "subscript_expr":
                    return self.set_index(dest, rhs, op)
                x = self.target(dest, INT)
                return f"(.assign {x} (.bin .{op} (.var {x}) {self.value(rhs, INT)}))"
        if k == "assign_expr":
            dest, src = n["dest"], n["src"]
            if kind(dest) == "discard_assignment_expr":
                return f"(.expr {self.expr(src)[0]})"
            if kind(dest) == "subscript_expr":
                return self.set_index(dest, src, None)
            x = self.target(dest, None)
            return f"(.assign {x} {self.value(src, self.slot_ty[x])})"
        code, t = self.expr(n)
        if t not in (UNIT, NEVER):
            raise Reject(f"line {self.line(n)}: unused value of type {self.show(t)}")
        return f"(.expr {code})"

    def target(self, n: dict, want: object | None) -> int:
        """The local `var` an assignment or mutation writes."""
        if kind(n) == "inout_expr":
            n = n["sub_expr"]
        if kind(n) != "declref_expr":
            raise Reject(f"line {self.line(n)}: assignment to something other than a local")
        x = self.local(n)
        if x is None or x not in self.mutable:
            raise Reject(f"line {self.line(n)}: assignment to something other than a local var")
        if want is not None and self.slot_ty[x] != want:
            raise Reject(f"line {self.line(n)}: mutation of a {self.show(self.slot_ty[x])} local")
        return x

    def set_index(self, dest: dict, rhs: dict, op: str | None) -> str:
        if self.decl_ref(dest)["decl_usr"] != ARR_INDEX:
            raise Reject(f"line {self.line(dest)}: subscript assignment other than on [Int]")
        x = self.target(dest["base"], ARR)
        (i,) = self.args(dest)
        o = "none" if op is None else f"(some .{op})"
        return f"(.setIndex {x} {self.value(i, INT)} {self.value(rhs, INT)} {o})"

    def block(self, n: dict, new_scope: bool = True) -> str:
        """A block. A `pattern_binding_decl` is followed by one `var_decl` per name
        it binds (none for `_`); the binding is translated where it stands, its
        mutability read from those `var_decl`s, which are then skipped."""
        if kind(n) != "brace_stmt":
            raise Reject(f"line {self.line(n)}: statement {kind(n)} where a block is expected")
        if new_scope:
            self.scopes.append({"vars": {}})
        try:
            out = []
            els = n.get("elements", [])
            i = 0
            while i < len(els):
                s = els[i]
                if kind(s) == "pattern_binding_decl":
                    names = self.names_of(s.get("pattern_entries", []))
                    decls = els[i + 1:i + 1 + len(names)]
                    if len(decls) != len(names) or any(kind(d) != "var_decl" for d in decls) or \
                            [d["name"]["base_name"]["name"] for d in decls] != names:
                        raise RuntimeError(f"line {self.line(s)}: binding not followed by its var_decls")
                    out.append(self.binding_decl(s, decls))
                    i += 1 + len(names)
                    continue
                if kind(s) == "var_decl":
                    raise RuntimeError(f"line {self.line(s)}: var_decl without its binding")
                out.append(self.stmt(s))
                i += 1
            return f"(.block [{', '.join(out)}])"
        finally:
            if new_scope:
                self.scopes.pop()

    def binding_decl(self, n: dict, decls: list[dict]) -> str:
        if n.get("implicit") or n.get("attrs"):
            raise Reject(f"line {self.line(n)}: implicit or attributed bindings")
        lets = {d.get("let", False) for d in decls}
        for d in decls:
            if d.get("readImpl") != "stored" or any(
                    kind(a) not in ("has_initial_value_attr", "has_storage_attr") for a in d.get("attrs", [])):
                raise Reject(f"line {self.line(d)}: computed, lazy or attributed locals")
        if len(lets) > 1:
            raise RuntimeError("a binding with both let and var names")
        mutable = lets != {True}
        return "(.block [" + ", ".join(self.binding(pe, mutable, n) for pe in n.get("pattern_entries", [])) + "])"

    def declare_local(self, name: str | None, t: object, mutable: bool, n: dict) -> int:
        """A new slot of type `t`, bound to `name` in the innermost scope (None: an
        unnamed parameter, bound to nothing)."""
        if not (t in (INT, BOOL, NINT, ARR, SLICE, UNIT) or isinstance(t, tuple)):
            raise Reject(f"line {self.line(n)}: local of type {self.show(t)}")
        if name is not None and name.startswith("$"):
            raise RuntimeError(f"desugared local {name}")
        x = self.nslots
        self.nslots += 1
        if self.nslots > MAX_LOCALS:
            raise Reject(f"line {self.line(n)}: more than {MAX_LOCALS} locals in a function")
        if name is not None:
            self.scopes[-1]["vars"][name] = x
        self.slot_ty[x] = t
        if mutable:
            self.mutable.add(x)
        return x

    def binding(self, pe: dict, mutable: bool, n: dict) -> str:
        """One `let`/`var` pattern entry."""
        pat = pe["pattern"]
        init = pe.get("processed_init")
        if init is None:
            raise Reject(f"line {self.line(n)}: local without an initializer")
        while kind(pat) in ("pattern_typed", "pattern_paren"):
            pat = pat["sub_pattern"]
        if kind(pat) == "pattern_named":
            t = self.ty(pat)
            code = self.value(init, t)
            x = self.declare_local(pat["name"]["base_name"]["name"], t, mutable, n)
            return f"(.assign {x} {code})"
        if kind(pat) == "pattern_any":
            return f"(.expr {self.expr(init)[0]})"
        if kind(pat) == "pattern_tuple":
            t = self.ty(pat)
            code = self.value(init, t)
            tmp = self.nslots
            self.nslots += 1
            out = [f"(.assign {tmp} {code})"]
            for i, el in enumerate(pat.get("elements", [])):
                while kind(el) in ("pattern_typed", "pattern_paren"):
                    el = el["sub_pattern"]
                if kind(el) == "pattern_any":
                    continue
                if kind(el) != "pattern_named":
                    raise Reject(f"line {self.line(n)}: nested tuple patterns")
                x = self.declare_local(el["name"]["base_name"]["name"], t[1][i], mutable, n)
                out.append(f"(.assign {x} (.proj (.var {tmp}) {i}))")
            return f"(.block [{', '.join(out)}])"
        raise Reject(f"line {self.line(n)}: pattern {kind(pat)} in a declaration")

    def conds(self, cs: list) -> str:
        """The conditions of an `if`/`while`/`guard`; bindings enter the current
        scope (the caller opens it)."""
        out = []
        for c in cs:
            if kind(c) == "pattern":
                p = c["pattern"]
                if kind(p) != "pattern_optional_some":
                    raise Reject(f"line {self.line(c)}: condition pattern {kind(p)}")
                sub = p["sub_pattern"]
                mutable = False
                if kind(sub) == "pattern_binding":
                    mutable = sub.get("kind") == "var"
                    sub = sub["sub_pattern"]
                if kind(sub) != "pattern_named":
                    raise Reject(f"line {self.line(c)}: optional binding of a pattern other than a name")
                e = self.value(c["initializer"], NINT)
                x = self.declare_local(sub["name"]["base_name"]["name"], INT, mutable, c)
                out.append(f"(.bind {x} {e})")
            else:
                out.append(f"(.bool {self.value(c, BOOL)})")
        return "[" + ", ".join(out) + "]"

    def stmt(self, n: dict) -> str:  # noqa: C901, PLR0911, PLR0912
        k = kind(n)
        if k in ("pattern_binding_decl", "var_decl"):
            raise RuntimeError(f"line {self.line(n)}: {k} outside a block")
        if k == "brace_stmt":
            return self.block(n)
        if k == "return_stmt":
            if "result" not in n:
                return "(.ret none)"
            res = n["result"]
            if self.ret == UNIT:
                return f"(.block [{self.stmt_call(res)}, (.ret none)])"
            return f"(.ret (some {self.value(res, self.ret)}))"
        if k == "if_stmt":
            self.scopes.append({"vars": {}})
            try:
                cs = self.conds(n["conditions"])
                then = self.block(n["then_stmt"])
            finally:
                self.scopes.pop()
            els = n.get("else_stmt")
            alt = ".skip" if els is None else self.stmt(els)
            return f"(.ite {cs} {then} {alt})"
        if k == "guard_stmt":
            # `guard c1, ..., cn else { body }`: the bindings of the conditions are
            # visible to the later conditions and after the guard, NOT in the else
            # body (which sees the enclosing names). The conditions are translated
            # in a scope of their own, the else body outside it, and the bindings
            # are then added to the enclosing scope.
            self.scopes.append({"vars": {}})
            try:
                cs = self.conds(n["conditions"])
            finally:
                bound = self.scopes.pop()["vars"]
            body = self.block(n["body"])
            self.scopes[-1]["vars"].update(bound)
            return f"(.ite {cs} .skip {body})"
        if k == "while_stmt":
            self.loops += 1
            self.scopes.append({"vars": {}})
            try:
                cs = self.conds(n["conditions"])
                b = self.block(n["body"])
            finally:
                self.scopes.pop()
                self.loops -= 1
            return f"(.while {cs} {b})"
        if k == "repeat_while_stmt":
            self.loops += 1
            try:
                b = self.block(n["body"])
            finally:
                self.loops -= 1
            return f"(.repeatWhile {b} {self.value(n['cond'], BOOL)})"
        if k == "for_each_stmt":
            return self.for_each(n)
        if k in ("break_stmt", "continue_stmt"):
            word = "break" if k == "break_stmt" else "continue"
            # The range runs from the first to the start of the last token: a
            # label makes it two tokens.
            r = n.get("range")
            if not r or r["start"] != r["end"] or not self.text.startswith(word, r["start"]):
                raise Reject(f"line {self.line(n)}: labeled {word}")
            if not self.loops:
                raise Reject(f"line {self.line(n)}: {word} outside a loop")
            return ".brk" if k == "break_stmt" else ".cont"
        return self.stmt_call(n)

    @staticmethod
    def names_of(entries: list) -> list[str]:
        """The names a binding declares, in source order."""
        out = []
        for pe in entries:
            stack = [pe["pattern"]]
            while stack:
                p = stack.pop()
                if kind(p) == "pattern_named":
                    out.append(p["name"]["base_name"]["name"])
                elif kind(p) in ("pattern_typed", "pattern_paren"):
                    stack.append(p["sub_pattern"])
                elif kind(p) == "pattern_tuple":
                    stack.extend(reversed(p.get("elements", [])))
        return out

    def for_each(self, n: dict) -> str:
        if "where" in n or n.get("label"):
            raise Reject(f"line {self.line(n)}: for loops with where clauses or labels")
        pat = n["pattern"]
        while kind(pat) == "pattern_paren":
            pat = pat["sub_pattern"]
        if kind(pat) not in ("pattern_named", "pattern_any"):
            raise Reject(f"line {self.line(n)}: for loop pattern {kind(pat)}")
        seq = n["parsed_sequence"]
        head_tok = FOR_HEAD.match(self.src(n))
        if head_tok is None or (not head_tok.group(1) and head_tok.group(2) in ("case", "await", "try")):
            raise Reject(f"line {self.line(n)}: for case/await/try loops")
        self.loops += 1
        self.scopes.append({"vars": {}})
        try:
            if kind(seq) == "binary_expr" and self.fn_usr(seq["fn"])[0] in (RANGE_OPEN, RANGE_CLOSED):
                lo, hi, closed = self.range_args(seq)
                head = ("range", lo, hi, closed)
            else:
                head = ("seq", self.seq(seq))
            name = pat["name"]["base_name"]["name"] if kind(pat) == "pattern_named" else "_"
            x = self.declare_local(name, INT, False, n) if name != "_" else self.fresh_slot()
            b = self.block(n["body"])
        finally:
            self.scopes.pop()
            self.loops -= 1
        if head[0] == "range":
            return f"(.forRange {x} {head[1]} {head[2]} {'true' if head[3] else 'false'} {b})"
        return f"(.forEach {x} {head[1]} {b})"

    def fresh_slot(self) -> int:
        x = self.nslots
        self.nslots += 1
        return x

    # -- functions ---------------------------------------------------------------
    def func(self, name: str, f: dict) -> str:
        self.cur = name
        self.scopes: list[dict] = [{"vars": {}}]
        self.nslots = 0
        self.slot_ty: dict[int, object] = {}
        self.mutable: set[int] = set()
        self.loops = 0
        self.nesting = 0
        self.ret = self.ty(f, "result")
        if not (self.ret in (INT, BOOL, NINT, ARR, SLICE, UNIT) or isinstance(self.ret, tuple)):
            raise Reject(f"line {self.line(f)}: return type {self.show(self.ret)}")
        ps = []
        for p in f["params"].get("params", []):
            t = self.ty(p, "interface_type")
            if t == SLICE:
                # No case argument converts to one (Ty has no slice): an entry
                # function taking it would be STUCK where Swift runs.
                raise Reject(f"line {self.line(f)}: ArraySlice<Int> parameters (outside the slice)")
            x = self.declare_local(self.pname(p), t, False, f)
            lt = {INT: ".int", BOOL: ".bool", NINT: ".nint", ARR: ".arr"}.get(t, ".other")
            ps.append(f"({x}, {lt})")
        body = self.body_block(f["body"])
        return (f"  {{ name := {lean_module.lean_str(name)}, params := [{', '.join(ps)}],\n"
                f"    body := {body} }}")

    def body_block(self, b: dict) -> str:
        """The function body: a pattern_binding_decl is followed by one var_decl
        per name it declares; the first triggers the translation, the others are
        skipped."""
        if kind(b) != "brace_stmt":
            raise RuntimeError("function body is not a block")
        return self.block(b, new_scope=False)

    def check_calls(self) -> None:
        """No recursion; no chain deeper than MAX_CALL_DEPTH; no chain whose frames
        exceed STACK_BUDGET (iterative depth-first search)."""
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
                    raise Reject(f"recursion {' -> '.join(cyc)} (the stack limit is not modelled)")
                if state.get(g) is None:
                    state[g] = 1
                    path.append(g)
                    todo.append(iter(sorted(self.graph[g])))
        deep = max(depth.values(), default=0)
        if deep > MAX_CALL_DEPTH:
            raise Reject(f"call chain of {deep} functions, deeper than {MAX_CALL_DEPTH} (stack depth)")
        heavy: dict[str, int] = {}
        for f in sorted(depth, key=lambda f: depth[f]):
            usr = self.funcs[f]["usr"]
            sym = "$s" + usr.removeprefix("s:")
            if sym not in self.frame_bytes:
                raise Reject(f"no compiled function for {f} (frame size unknown)")
            heavy[f] = self.frame_bytes[sym] + FRAME_SLACK + max((heavy[h] for h in self.graph[f]), default=0)
        worst = max(heavy, key=lambda f: heavy[f], default=None)
        if worst is not None and heavy[worst] > STACK_BUDGET:
            raise Reject(f"call chain from {worst} needs about {heavy[worst]} bytes of stack, more than "
                         f"{STACK_BUDGET} (stack frame size)")

    def run(self) -> list[str]:
        out = []
        total = 0
        for name, f in self.funcs.items():
            code = self.func(name, f)
            nodes, longest = size(code)
            if longest > MAX_LIST:
                raise Reject(f"line {self.line(f)}: function {name} has a list of {longest} statements or "
                             f"elements, more than {MAX_LIST} (Lean elaboration)")
            if nodes > MAX_FUNC_NODES:
                raise Reject(f"line {self.line(f)}: function {name} translates to {nodes} nodes, more than "
                             f"{MAX_FUNC_NODES} (Lean elaboration)")
            total += nodes
            out.append(code)
        self.check_calls()
        # Last, so that a program too long for other reasons gets that reason.
        if len(self.funcs) > MAX_FUNCS:
            raise Reject(f"more than {MAX_FUNCS} functions (Lean elaboration time)")
        if total > MAX_NODES:
            raise Reject(f"the program translates to {total} nodes, more than {MAX_NODES} (Lean elaboration time)")
        return out


def translate(path: str, module: str) -> str:
    tree, text, fr = compile_and_dump(path)
    check_tree(text, tree)
    t = Translator(tree, text, fr)
    t.check_fn_types()
    t.demangle_all(tree)
    out = lean_module.render(module, os.path.basename(path), "swift2lhl.py", t.run(),
                             imports="Swift.Semantics.Interp", opens="Swift")
    head = f"namespace {module}\nopen Swift\n"
    assert out.count(head) == 1
    return out.replace(head, head + "\nset_option maxRecDepth 100000\n", 1)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--module", required=True)
    a = ap.parse_args()
    try:
        print(translate(a.src, a.module))
    except Reject as e:
        print("REJECT " + " ".join(str(e).split()), file=sys.stderr)
        sys.exit(3)


if __name__ == "__main__":
    main()
