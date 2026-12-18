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

"""Translate a C++20 file's functions into the core syntax (`Core/Syntax.lean`,
namespace `Cxx`), run by the core interpreter with the Cpp library
(`Languages/Cpp/Lib/Std.lean`, `Languages/Cpp/Semantics/Run.lean`).

    cpp2lhl.py --src FILE.cpp --module NS > out.lean   exit 0 a translation, 3 a rejection
    cpp2lhl.py --src FILE.cpp --sigs                   the macros, structs and signatures as JSON (for the oracle)

Compile first: the pinned clang++ (`oracle.toml`, `toolchain.py`) checks the
file with the pinned flags plus the rejection-only `frontend_flags`; any error
is a rejection. A raw-text gate runs before it. Then clang++'s JSON AST is read;
every node kind, cast kind and operator is looked up in `kinds.py` (the
classification of the pinned clang++'s whole AST, `FEATURES.md`); a rejected
kind, or a handled kind outside the shapes below, is `REJECT <reason>` on stderr
and exit 3 (fail-closed). A failure of the frontend itself is a Python error
(exit 1), never 3; a compiler that is not the pin is exit 1 too.

The slice (anything else is rejected):

- raw text: ASCII, at most `MAX_BYTES`; preprocessing only `#include` of
  `<cstdint>`, `<stdint.h>`, `<cstdlib>`, `<stdlib.h>`, `<climits>`,
  `<limits.h>`, `<cstddef>`, `<stddef.h>` and object-like `#define NAME ...`
  (no string literals; character literals only of one plain character or a
  simple escape, unprefixed; no digit separators, trigraphs, digraph `%:`, line
  splices, control characters other than tab and newline, or comment on a
  directive's line);
- top level and named namespaces (`namespace ns { ... }`, `namespace a::b { ... }`):
  trivial aggregate `struct` definitions (public data members only; no bases,
  no methods, no user-declared ctors/dtors, no bit-fields, no access specifiers)
  and functions (overloading resolved by clang++ via `referencedDecl`; `static`
  allowed, no `inline`/`constexpr`/`variadic`, every declared function defined;
  default arguments of value parameters, `CXXDefaultArgExpr` at each call);
  `enum` / `enum class` definitions (`enum_decl`); `typedef` / `using` aliases
  of types of the slice (`type_alias`); `const` / `constexpr` objects with
  constant initializers (`global_const`); function templates, each
  specialization clang instantiates translated as a function keyed with its
  template arguments (`function_template`);
- types: fixed-width and built-in integer types (`i8`..`i64`, `u8`..`u64`),
  `bool`, enums (their underlying integer type), aggregate structs,
  constant-length arrays (1..`MAX_ARRAY_LEN`,
  object size <= `MAX_TYPE_BYTES`, nesting <= `MAX_TYPE_DEPTH`), and lvalue
  references (`T&`, `const T&`) as locals and parameters;
- statements: blocks, local declarations (with initializer, not mentioning
  itself; `constexpr` locals; block-scope aliases and `static const` /
  `static constexpr` objects), `if`/`else` (not `if constexpr`), `while`,
  `do`-`while`, `for`, range-based `for` over a declared array (`s_for_range`),
  `switch` with labels on its body's top-level statements and
  `[[fallthrough]];` (`s_switch`), `break`, `continue`, `return`, `;`, calls,
  `=`, aggregate struct copy assignment, compound assignment, `++`/`--` (not
  on `bool`);
- expressions: integer, `bool` and character literals, enumerators, constant
  objects, variables, local references,
  aggregate struct fields (`.`), declared array indexing (`a[i]`), calls to
  defined functions (including overloaded/namespaced) and `std::abort()` /
  `abort()`, `+ - * / % << >> & | ^`, unary `- + ~ !`, comparisons, `&& ||`,
  `?:`, `static_cast` and C-style casts between admitted scalar types,
  aggregate and array initializer lists (`{...}`, `{}`), and trivial aggregate
  copy/move construction;
- bounds: no recursion; call chains <= `MAX_CALL_DEPTH` and frame weight <=
  `STACK_BUDGET`; <= `MAX_FUNCS` functions, `MAX_STRUCTS` structs, `MAX_LOCALS`
  locals, AST depth `MAX_DEPTH`, lists `MAX_LIST`, `MAX_NODES` nodes.
Standard library only, plus the pinned toolchain.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "Core", "Frontend"))
sys.path.insert(0, HERE)
import kinds  # noqa: E402
import lean_module  # noqa: E402
import toolchain  # noqa: E402

MAX_BYTES = 200_000
MAX_ARRAY_LEN = 4096
MAX_TYPE_BYTES = 65536
MAX_TYPE_DEPTH = 64
MAX_STRUCTS = 200
MAX_CALL_DEPTH = 64
STACK_BUDGET = 2 * 1024 * 1024
FRAME_FACTOR = 4
FRAME_BASE = 512
MAX_FUNCS = 200
MAX_LOCALS = 256
MAX_DEPTH = 200
MAX_LIST = 4000
MAX_NODES = 100_000

CHAR_ESCAPES = {"n": 10, "t": 9, "v": 11, "b": 8, "r": 13, "f": 12, "a": 7, "0": 0, "\\": 92, "'": 39, '"': 34, "?": 63}
INCLUDES = {"cstdint", "stdint.h", "cstdlib", "stdlib.h", "climits", "limits.h", "cstddef", "stddef.h"}
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
RESERVED = {"main"}
KEYWORDS = {
    "alignas", "alignof", "and", "and_eq", "asm", "auto", "bitand", "bitor", "bool", "break",
    "case", "catch", "char", "char8_t", "char16_t", "char32_t", "class", "compl", "concept",
    "const", "consteval", "constexpr", "constinit", "const_cast", "continue", "co_await",
    "co_return", "co_yield", "decltype", "default", "delete", "do", "double", "dynamic_cast",
    "else", "enum", "explicit", "export", "extern", "false", "float", "for", "friend", "goto",
    "if", "inline", "int", "long", "mutable", "namespace", "new", "noexcept", "not", "not_eq",
    "nullptr", "operator", "or", "or_eq", "private", "protected", "public", "register",
    "reinterpret_cast", "requires", "return", "short", "signed", "sizeof", "static",
    "static_assert", "static_cast", "struct", "switch", "template", "this", "thread_local",
    "throw", "true", "try", "typedef", "typeid", "typename", "union", "unsigned", "using",
    "virtual", "void", "volatile", "wchar_t", "while", "xor", "xor_eq", "defined",
}
MACRO_RESERVED = KEYWORDS | {
    "NULL", "EXIT_SUCCESS", "EXIT_FAILURE", "RAND_MAX", "MB_CUR_MAX", "CHAR_BIT",
    "INT_MAX", "INT_MIN", "assert", "errno", "std",
}

# LP64 on x86_64-linux-gnu (`oracle.toml`, `-fsigned-char`), plus the pinned
# exact-width <cstdint> and <cstddef> typedefs.
INT_TYPES: dict[str, str] = {
    "char": "i8",
    "signed char": "i8",
    "unsigned char": "u8",
    "short": "i16",
    "unsigned short": "u16",
    "int": "i32",
    "unsigned int": "u32",
    "long": "i64",
    "unsigned long": "u64",
    "long long": "i64",
    "unsigned long long": "u64",
    "int8_t": "i8", "std::int8_t": "i8",
    "uint8_t": "u8", "std::uint8_t": "u8",
    "int16_t": "i16", "std::int16_t": "i16",
    "uint16_t": "u16", "std::uint16_t": "u16",
    "int32_t": "i32", "std::int32_t": "i32",
    "uint32_t": "u32", "std::uint32_t": "u32",
    "int64_t": "i64", "std::int64_t": "i64",
    "uint64_t": "u64", "std::uint64_t": "u64",
    "size_t": "u64", "std::size_t": "u64",
    "ptrdiff_t": "i64", "std::ptrdiff_t": "i64",
}
KIND_BITS = {"i8": 8, "u8": 8, "i16": 16, "u16": 16, "i32": 32, "u32": 32, "i64": 64, "u64": 64}
KIND_BYTES = {k: b // 8 for k, b in KIND_BITS.items()}


def kind_range(k: str) -> tuple[int, int]:
    b = KIND_BITS[k]
    return (-2 ** (b - 1), 2 ** (b - 1) - 1) if k[0] == "i" else (0, 2 ** b - 1)


class Reject(Exception):
    pass


def reject(msg: str):
    raise Reject(msg)


# --- the raw text -----------------------------------------------------------------


def raw_gate(text: str) -> list[str]:
    """ASCII, size, preprocessor subset, no string/character literals."""
    if len(text.encode("utf-8", "surrogatepass")) > MAX_BYTES:
        reject(f"program size over {MAX_BYTES} bytes")
    if not text.isascii():
        reject("non-ASCII source text")
    m = re.search(r"[^\t\n\x20-\x7e]", text)
    if m:
        reject(f"control character {m.group()!r} in the source text")
    if "??" in text:
        reject("trigraph")
    if "%:" in text:
        reject("digraph directive")
    if "\\\n" in text or "\\\r" in text:
        reject("line splice")
    out, i, n = [], 0, len(text)
    commented: set[int] = set()
    line_no = 0
    while i < n:
        c = text[i]
        if c == '"':
            reject("string and character literals: a string literal")
        if c == "'":
            # A character literal ([lex.ccon]) of one plain character or a
            # simple escape (`CHAR_ESCAPES`); a digit separator, a prefix
            # (u8'x', u'x', U'x', L'x'), multi-character literals, octal, hex
            # and other escapes are rejected.
            j = i
            while j > 0 and (text[j - 1].isalnum() or text[j - 1] == "_"):
                j -= 1
            if j < i and text[j].isdigit():
                reject("digit separator")
            m = re.match(r"'([^'\\]|\\[ntvbrfa0\\'\"?])'", text[i:])
            if not m:
                reject("string and character literals: a character literal other than one plain "
                       "character or a simple escape")
            if i > 0 and (text[i - 1].isalnum() or text[i - 1] == "_"):
                reject("string and character literals: a prefixed character literal")
            out.append(m.group(0))
            i += len(m.group(0))
            continue
        if text.startswith("/*", i):
            j = text.find("*/", i + 2)
            if j < 0:
                reject("unterminated comment")
            k = text.count("\n", i, j)
            commented.update(range(line_no, line_no + k + 1))
            line_no += k
            out.append(" " + "\n" * k)
            i = j + 2
        elif text.startswith("//", i):
            commented.add(line_no)
            j = text.find("\n", i)
            i = n if j < 0 else j
        else:
            if c == "\n":
                line_no += 1
            out.append(c)
            i += 1
    stripped = "".join(out)
    if re.search(r"\bauto\b", stripped):
        reject("deduced type (auto)")
    macros: list[str] = []
    for no, line in enumerate(stripped.split("\n")):
        s = line.strip()
        if not s.startswith("#"):
            continue
        if no in commented:
            reject(f"comment in a preprocessor directive (line {no + 1})")
        m = re.fullmatch(r"#\s*include\s*<([A-Za-z0-9_./]+)>", s)
        if m:
            if m.group(1) not in INCLUDES:
                reject(f"#include <{m.group(1)}>")
            continue
        m = re.fullmatch(r"#\s*define\s+([A-Za-z_][A-Za-z0-9_]*)(.*)", s)
        if m:
            if m.group(2).startswith("("):
                reject("function-like macro")
            if not m.group(2) or m.group(2)[0] in " \t":
                if m.group(1) in MACRO_RESERVED or re.fullmatch(
                    r"(INT|UINT|LONG|ULONG|LLONG|ULLONG|SHRT|USHRT|SCHAR|UCHAR|CHAR|MB_LEN|INT8|INT16|INT32|INT64|UINT8|UINT16|UINT32|UINT64)_(MAX|MIN)",
                    m.group(1),
                ):
                    reject(f"macro redefining {m.group(1)}")
                check_name(m.group(1), "macro")
                macros.append(m.group(1))
                continue
        reject(f"preprocessor directive {s.split()[0] if s.split() else '#'}")
    return macros


def check_name(name: str, what: str, file_scope: bool = True) -> None:
    """Names: ASCII identifiers, not the oracle harness's (`main`, `lhl_*`), no
    leading underscore, and no macro of the harness's standard headers."""
    if not IDENT.fullmatch(name):
        reject(f"{what} name {name!r}")
    if name in RESERVED or name.startswith("lhl_"):
        reject(f"reserved name {name} (the oracle harness)")
    if name.startswith("_") or "__" in name:
        reject(f"reserved name {name} (C++ implementation)")
    if file_scope and name == "std":
        reject("reserved name std")
    if name in library_macros():
        reject(f"reserved name {name} (a macro of the standard headers)")


_MACROS: set[str] | None = None
HARNESS_HEADERS = ["cstdio", "cstdlib", "cstdint", "cstring", "climits", "cstddef"]


def library_macros() -> set[str]:
    """Every macro defined by the headers the oracle harness includes."""
    global _MACROS
    if _MACROS is None:
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "lib.cpp")
            open(p, "w").write("".join(f"#include <{h}>\n" for h in HARNESS_HEADERS))
            r = tool(toolchain.run, [*toolchain.lang_flags(), "-E", "-dM", p])
            if r.returncode != 0:
                raise RuntimeError(f"cannot read the standard headers' macros: {r.stderr[-500:]}")
        _MACROS = set(re.findall(r"^#define (\w+)", r.stdout, re.M))
    return _MACROS


def tool(fn, *args):
    try:
        return fn(*args)
    except subprocess.TimeoutExpired as e:
        reject(f"clang++ failed: no result within {e.timeout:g} s")


# --- types --------------------------------------------------------------------------
# A value type is:
#   ("int", kind)   where kind in i8..u64
#   ("int", kind, qname)   an enum type: its values are those of its underlying
#                   integer type `kind` (`ENUMS`), its name tells overloads apart
#   ("bool",)
#   ("struct", qname)
#   ("array", elem_t, n)
#   ("void",)


def raw_type_str(tdict: dict) -> str:
    """Prefer desugaredQualType (resolves typedefs like int32_t and qualifies
    structs inside namespaces), falling back to qualType."""
    return tdict.get("desugaredQualType") or tdict.get("qualType", "")


def strip_const(qt: str) -> tuple[str, bool]:
    qt = qt.strip()
    if qt.startswith("const "):
        return qt[6:].strip(), True
    if qt.endswith(" const"):
        return qt[:-6].strip(), True
    return qt, False


# The enum types (`enum_decl`): qname -> {"kind", "lo", "hi", "fixed", "scoped"};
# `lo..hi` the values of the type ([dcl.enum]/8); the anonymous ones under
# clang's spelling of their type (`ENUM_SPELLING`).
ENUMS: dict[str, dict] = {}
ENUM_SPELLING: dict[str, str] = {}
# The value and enum type of each enumerator, by declaration id.
ENUM_CONSTS: dict[str, tuple[int, str]] = {}


def resolve_enum(name: str, ns: tuple[str, ...] = ()) -> str | None:
    en = name[5:].strip() if name.startswith("enum ") else name
    if en in ENUM_SPELLING:
        return ENUM_SPELLING[en]
    if en in ENUMS:
        return en
    for k in range(len(ns), 0, -1):
        cand = "::".join((*ns[:k], en))
        if cand in ENUMS:
            return cand
    return None


# The type aliases (`type_alias`): qname -> the aliased type, desugared.
ALIASES: dict[str, str] = {}


def resolve_alias(name: str, ns: tuple[str, ...] = ()) -> str | None:
    for k in range(len(ns), -1, -1):
        cand = "::".join((*ns[:k], name))
        if cand in ALIASES:
            return cand
    return None


def unalias(qt: str, ns: tuple[str, ...], allow_const: bool) -> str:
    """`qt` with a namespace-scope type alias's name replaced by its type (clang
    keeps the alias in a function type's and an array element's string)."""
    for _ in range(MAX_TYPE_DEPTH):
        base, c = strip_const(qt)
        al = resolve_alias(base, ns)
        if al is None:
            break
        qt = ALIASES[al] if not c or ALIASES[al].startswith("const ") else "const " + ALIASES[al]
        if allow_const:
            qt, _ = strip_const(qt)
    return qt


def resolve_struct(name: str, structs: dict, ns: tuple[str, ...] = ()) -> str | None:
    sn = name[7:].strip() if name.startswith("struct ") else name
    if sn in structs:
        return sn
    for k in range(len(ns), 0, -1):
        cand = "::".join((*ns[:k], sn))
        if cand in structs:
            return cand
    return None


def parse_value_type(qt: str, structs: dict, where: str, allow_array: bool = False,
                     allow_void: bool = False, allow_const: bool = True,
                     ns: tuple[str, ...] = ()):
    qt = qt.strip()
    if allow_const:
        qt, _ = strip_const(qt)
    qt = unalias(qt, ns, allow_const)
    if qt.endswith("&&"):
        reject(f"rvalue reference type {qt} ({where})")
    if qt.endswith("&") or "(&)" in qt:
        reject(f"reference type {qt} outside the slice ({where})")
    if "*" in qt:
        reject(f"pointer type {qt} ({where})")
    if re.search(r"\b(volatile|restrict|__restrict|_Atomic)\b", qt):
        reject(f"qualified type {qt} ({where})")
    if qt.startswith("union "):
        reject(f"union ({where})")
    if re.search(r"\]\[", qt):
        reject(f"multidimensional array ({where})")
    if re.search(r"\[\]|\[[^\]0-9]", qt):
        reject(f"array without a constant length ({where})")

    arr_len = None
    m_arr = re.fullmatch(r"(.+?)\s*\[(\d+)\]", qt)
    if m_arr:
        if not allow_array:
            reject(f"array type {qt} outside the slice ({where}): arrays are locals or struct fields")
        qt = unalias(m_arr.group(1).strip(), ns, allow_const)
        if allow_const:
            qt, _ = strip_const(qt)
        arr_len = int(m_arr.group(2))
        if not 1 <= arr_len <= MAX_ARRAY_LEN:
            reject(f"array length {arr_len} outside 1..{MAX_ARRAY_LEN} ({where})")

    if qt in INT_TYPES:
        t = ("int", INT_TYPES[qt])
    elif qt == "bool":
        t = ("bool",)
    elif qt == "void":
        if arr_len is not None or not allow_void:
            reject(f"type void outside the slice ({where})")
        return ("void",)
    elif resolve_enum(qt, ns) is not None:
        en = resolve_enum(qt, ns)
        t = ("int", ENUMS[en]["kind"], en)
    else:
        sn = resolve_struct(qt, structs, ns)
        if sn is not None:
            t = ("struct", sn)
        else:
            reject(f"type {qt} outside the slice ({where})")

    if arr_len is not None:
        t = ("array", t, arr_len)
    if sizeof(t, structs) > MAX_TYPE_BYTES:
        reject(f"object size over {MAX_TYPE_BYTES} bytes ({where})")
    if type_depth(t, structs) > MAX_TYPE_DEPTH:
        reject(f"type nesting deeper than {MAX_TYPE_DEPTH} ({where})")
    return t


def parse_param_or_local_type(tdict: dict, structs: dict, where: str, allow_array: bool = False,
                              ns: tuple[str, ...] = ()):
    """Returns (mode, val_type) where mode is 'val', 'ref', or 'cref'."""
    qt = raw_type_str(tdict).strip()
    if qt.endswith("&&"):
        reject(f"rvalue reference type {qt} ({where})")
    if "(&)" in qt:
        reject(f"reference to array {qt} ({where})")
    if qt.endswith("&"):
        inner = qt[:-1].strip()
        base, is_c = strip_const(inner)
        vt = parse_value_type(base, structs, where, allow_array=False, allow_void=False,
                              allow_const=False, ns=ns)
        return ("cref" if is_c else "ref"), vt
    return "val", parse_value_type(qt, structs, where, allow_array=allow_array, allow_void=False,
                                   allow_const=True, ns=ns)


def type_depth(t, structs) -> int:
    if t[0] == "array":
        return 1 + type_depth(t[1], structs)
    if t[0] == "struct":
        return 1 + max((type_depth(ft, structs) for _, ft in structs[t[1]]), default=0)
    return 1


def sizeof(t, structs) -> int:
    return layout(t, structs)[0]


def layout(t, structs) -> tuple[int, int]:
    if t[0] == "int":
        b = KIND_BYTES[t[1]]
        return b, b
    if t[0] == "bool":
        return 1, 1
    if t[0] == "array":
        s, a = layout(t[1], structs)
        return s * t[2], a
    if t[0] == "struct":
        off, al = 0, 1
        for _, ft in structs[t[1]]:
            s, a = layout(ft, structs)
            off = (off + a - 1) // a * a + s
            al = max(al, a)
        return max(1, (off + al - 1) // al * al), al
    return 0, 1


def type_mangle(mode: str, t) -> str:
    prefix = {"val": "", "ref": "ref_", "cref": "cref_"}[mode]
    if t[0] == "int":
        return prefix + (t[2] if len(t) > 2 else t[1])
    if t[0] == "bool":
        return prefix + "bool"
    if t[0] == "struct":
        return prefix + t[1]
    if t[0] == "array":
        return f"{prefix}{type_mangle('val', t[1])}[{t[2]}]"
    return prefix + "void"


def lean_ty(t) -> str:
    if t[0] == "int":
        return f"(.int .{t[1]})"
    if t[0] == "bool":
        return ".bool"
    if t[0] == "struct":
        return f"(.record {lean_module.lean_str(t[1])})"
    if t[0] == "array":
        return f"(.seq {lean_ty(t[1])})"
    raise ValueError(t)


def lean_cppty(t) -> str:
    if t[0] == "int":
        return f"(.int .{t[1]})"
    if t[0] == "bool":
        return ".bool"
    if t[0] == "void":
        return ".void"
    if t[0] == "struct":
        return f"(.struct {lean_module.lean_str(t[1])})"
    return f"(.array {lean_cppty(t[1])} {t[2]})"


def zero_val(t, structs) -> str:
    if t[0] == "int":
        return f"(.int .{t[1]} 0)"
    if t[0] == "bool":
        return "(.bool false)"
    if t[0] == "struct":
        return f"(.record {lean_module.lean_str(t[1])} [{', '.join(zero_val(ft, structs) for _, ft in structs[t[1]])}])"
    return f"(.seq {lean_ty(t[1])} (List.replicate {t[2]} {zero_val(t[1], structs)}))"


# --- the AST ---------------------------------------------------------------------------


def annotate_files(root: dict) -> None:
    cur, line = None, None
    stack = [root]
    while stack:
        n = stack.pop()
        if isinstance(n, dict):
            if "file" in n:
                cur = n["file"]
            if "line" in n:
                line = n["line"]
            if "offset" in n or "file" in n:
                n["_file"] = cur
                n["_line"] = line
            stack.extend(reversed([v for k, v in n.items() if isinstance(v, (dict, list)) and k != "includedFrom"]))
        elif isinstance(n, list):
            stack.extend(reversed(n))


def loc_file(n: dict) -> str | None:
    loc = n.get("loc", {})
    if "expansionLoc" in loc:
        loc = loc["expansionLoc"]
    return loc.get("_file")


def line_of(n: dict) -> str:
    loc = n.get("range", {}).get("begin", n.get("loc", {}))
    if "expansionLoc" in loc:
        loc = loc["expansionLoc"]
    return f"line {loc['_line']}" if loc.get("_line") is not None else "?"


def check_tree(root: dict) -> int:
    """Every node kind, cast kind and operator classified and handled; the depth
    and size bounded. Iterative. Implicit special members of admitted trivial
    aggregate CXXRecordDecls are skipped."""
    inv = KINDS_INV
    stmt_kinds, decl_kinds = set(inv["stmt"]), set(inv["decl"])
    comment_kinds = set(inv["comment"])
    count = 0
    stack = [(root, 0)]
    while stack:
        n, d = stack.pop()
        k = n.get("kind", "")
        if k in comment_kinds:
            continue
        count += 1
        if count > MAX_NODES:
            reject(f"program over {MAX_NODES} AST nodes")
        if d > MAX_DEPTH:
            reject(f"AST depth over {MAX_DEPTH}")
        if k in stmt_kinds:
            v, r = kinds.classify("stmt", k)
        elif k in decl_kinds:
            v, r = kinds.classify("decl", k)
        elif k.endswith("Attr"):
            v, r = kinds.REJECTED, kinds.ATTR_REASON
        else:
            v, r = kinds.REJECTED, f"AST node {k!r} unknown to the pinned clang++'s inventory"
        if v != kinds.HANDLED:
            reject(f"{r} ({k}, {line_of(n)})")
        if "castKind" in n:
            v, r = kinds.classify("cast", n["castKind"])
            if v != kinds.HANDLED:
                reject(f"{r} ({n['castKind']} cast, {line_of(n)})")
        if k in ("BinaryOperator", "CompoundAssignOperator"):
            name = BINOPS.get(n.get("opcode"))
            v, r = kinds.classify("binop", name) if name else (kinds.REJECTED, "")
            if v != kinds.HANDLED:
                reject(f"{r or 'operator'} ({n.get('opcode')}, {line_of(n)})")
        if k == "UnaryOperator":
            name = unop_name(n)
            v, r = kinds.classify("unop", name) if name else (kinds.REJECTED, "")
            if v != kinds.HANDLED:
                reject(f"{r or 'operator'} ({n.get('opcode')}, {line_of(n)})")
        if k == "CXXRecordDecl":
            # Skip compiler-synthesized trivial special members & injected class name;
            # user-declared members are still visited and checked.
            kids = [c for c in n.get("inner", []) if c and not c.get("isImplicit")]
        elif k == "FunctionTemplateDecl":
            # The pattern (the dependent definition, the first FunctionDecl) is not
            # translated; the parameters and the specializations are checked.
            fs = [c for c in n.get("inner", []) if c and c.get("kind") == "FunctionDecl"]
            kids = [c for c in n.get("inner", []) if c and c is not (fs[0] if fs else None)]
        elif k in ("TypedefDecl", "TypeAliasDecl", "TemplateTypeParmDecl", "NonTypeTemplateParmDecl"):
            # Type nodes (the type is read from its string, `type_alias`), or a
            # template parameter's default argument, which only selects the
            # specialization clang instantiates.
            kids = []
        elif k == "FunctionDecl":
            # A specialization's template arguments are read by `template_args`.
            kids = [c for c in n.get("inner", []) if c and c.get("kind") != "TemplateArgument"]
        elif k == "CXXForRangeStmt":
            # The init statement, the range variable's initializer, the loop variable
            # (not its initializer `*__begin`, which `Stmts.s_for_range` replaces by
            # an index) and the body; the implicit begin/end/condition/increment are
            # replaced by the index loop.
            inner = (n.get("inner", []) + [{}] * 8)[:8]
            rng, var = inner[1].get("inner", [{}])[0], inner[6].get("inner", [{}])[0]
            kids = [c for c in (inner[0], *rng.get("inner", []), inner[7]) if c]
            if var:
                kids.append({k2: v for k2, v in var.items() if k2 != "inner"})
        elif k == "AttributedStmt":
            # Only `[[fallthrough]];` (`Stmts.s_attributed`).
            kids = [c for c in n.get("inner", []) if c and c.get("kind") != "FallThroughAttr"]
        else:
            kids = [c for c in n.get("inner", []) if c]
            kids += [c for c in n.get("array_filler", []) if c]
        if len(kids) > MAX_LIST:
            reject(f"list over {MAX_LIST} elements ({line_of(n)})")
        stack.extend((c, d + 1) for c in kids)
    return count


KINDS_INV: dict = {}
BINOPS: dict[str, str] = {}
UNOPS: dict[str, list[str]] = {}


def load_inventory() -> None:
    inv = kinds.inventory()
    KINDS_INV.update(inv)
    for name, spell in inv["binop"]:
        BINOPS[spell] = name
    for name, spell in inv["unop"]:
        UNOPS.setdefault(spell, []).append(name)


def unop_name(n: dict) -> str | None:
    names = UNOPS.get(n.get("opcode"), [])
    if n.get("opcode") in ("++", "--"):
        want = ("Post" if n.get("isPostfix") else "Pre") + ("Inc" if n["opcode"] == "++" else "Dec")
        return want if want in names else None
    return names[0] if len(names) == 1 else None


# --- the program ---------------------------------------------------------------------


class Func:
    def __init__(self, node: dict, qname: str, ret, params: list):
        self.node = node
        self.id = node["id"]
        self.qname = qname
        self.key = qname              # updated if overloaded
        self.ret = ret
        self.params = params          # [(decl_id, name, mode, val_type)]
        self.mut_ref_indices = [i for i, (_, _, m, _) in enumerate(params) if m == "ref"]
        self.has_mut_refs = bool(self.mut_ref_indices)
        self.calls: set[str] = set()  # callee keys
        self.targs = ""               # a template specialization's arguments (`<i32,5>`)
        self.cxx_targs = ""           # the same in C++ (`<int, 5>`), for the oracle harness
        self.ns: tuple[str, ...] = ()  # its namespace, where its types' names are looked up
        self.frame = 0
        self.nlocals = 0


class Program:
    def __init__(self, text: str, src: str):
        self.text = text
        self.src = src
        self.structs: dict[str, list] = {}          # qname -> [(field_name, val_type)]
        self.funcs_by_id: dict[str, Func] = {}      # def_id -> Func
        self.funcs_by_key: dict[str, Func] = {}     # key -> Func
        self.decl_to_def: dict[str, str] = {}       # any decl id -> def_id
        self.order: list[str] = []                  # func keys in source order
        self.implicit_assign_ids: set[str] = set()  # implicit operator= ids of admitted structs
        # const/constexpr objects of static storage duration (namespace scope and
        # block-scope `static const`), by declaration id:
        # (name, val_type, Lean def name, Lean Val, int value of a scalar or None)
        self.globals: dict[str, tuple] = {}


def collect_scope(prog: Program, nodes: list[dict], ns: tuple[str, ...],
                  declared: dict[str, dict], prev_map: dict[str, str], template: dict | None = None) -> None:
    for n in nodes:
        if n.get("isImplicit"):
            continue
        k = n.get("kind")
        targs = [c for c in n.get("inner", []) if c.get("kind") == "TemplateArgument"]
        if targs and template is None:
            reject(f"explicit template specialization {n.get('name')} ({line_of(n)})")
        if k == "NamespaceDecl":
            if n.get("isInline"):
                reject(f"inline namespace ({line_of(n)})")
            name = n.get("name")
            if not name:
                reject(f"anonymous namespace ({line_of(n)})")
            check_name(name, "namespace")
            collect_scope(prog, n.get("inner", []), ns + (name,), declared, prev_map)
        elif k == "CXXRecordDecl":
            record(prog, n, ns)
        elif k == "FunctionDecl":
            name = n.get("name", "")
            check_name(name, "function")
            if n.get("variadic"):
                reject(f"variadic function {name}")
            if n.get("inline"):
                reject(f"inline function {name}")
            if n.get("constexpr") or n.get("consteval"):
                reject(f"constexpr/consteval function {name}")
            if n.get("storageClass") not in (None, "static"):
                reject(f"storage class {n['storageClass']} ({name})")
            if n.get("previousDecl"):
                prev_map[n["id"]] = n["previousDecl"]
            body = [c for c in n.get("inner", []) if c.get("kind") == "CompoundStmt"]
            qname = "::".join((*ns, name))
            if body:
                fn = signature(prog, n, qname, ns)
                if template is not None:
                    fn.targs, fn.cxx_targs = template_args(prog, targs, n, template, ns)
                prog.funcs_by_id[fn.id] = fn
            elif template is None:
                declared[n["id"]] = n
        elif k == "FunctionTemplateDecl":
            function_template(prog, n, ns, declared, prev_map)
        elif k == "EnumDecl":
            enum_decl(prog, n, ns)
        elif k in ("TypedefDecl", "TypeAliasDecl"):
            type_alias(prog, n, ns)
        elif k == "VarDecl":
            global_const(prog, n, ns)
        else:
            v, r = kinds.classify("decl", k) if k in KINDS_INV["decl"] else (kinds.REJECTED, "")
            reject(f"{r or 'declaration'} at file/namespace scope ({k}, {line_of(n)})")


def collect(prog: Program, tu: dict) -> None:
    own = [n for n in tu.get("inner", []) if not n.get("isImplicit") and loc_file(n) == prog.src]
    declared: dict[str, dict] = {}
    prev_map: dict[str, str] = {}
    collect_scope(prog, own, (), declared, prev_map)

    # Link forward declarations to definitions via previousDecl chains.
    for def_id in prog.funcs_by_id:
        prog.decl_to_def[def_id] = def_id
        cur = prev_map.get(def_id)
        while cur:
            prog.decl_to_def[cur] = def_id
            cur = prev_map.get(cur)

    for did, dn in declared.items():
        if did not in prog.decl_to_def:
            reject(f"function {dn.get('name')} declared but not defined ({line_of(dn)})")

    if len(prog.funcs_by_id) > MAX_FUNCS:
        reject(f"more than {MAX_FUNCS} functions")

    # Assign unique deterministic keys (disambiguate overloads by parameter types;
    # a template specialization is named with its template arguments, `f<i32>`).
    by_qname: dict[str, list[Func]] = {}
    for fn in prog.funcs_by_id.values():
        by_qname.setdefault(fn.qname + fn.targs, []).append(fn)
    for fn in prog.funcs_by_id.values():
        if len(by_qname[fn.qname + fn.targs]) == 1:
            fn.key = fn.qname + fn.targs
        else:
            ptys = ",".join(type_mangle(m, t) for _, _, m, t in fn.params)
            fn.key = f"{fn.qname}{fn.targs}({ptys})"
        if fn.key in prog.funcs_by_key:
            reject(f"duplicate function definition {fn.key}")
        prog.funcs_by_key[fn.key] = fn
        prog.order.append(fn.key)


def function_template(prog: Program, n: dict, ns: tuple[str, ...], declared: dict[str, dict],
                      prev_map: dict[str, str]) -> None:
    """A function template ([temp.fct]): its template parameters are types or
    values of an integer type, `bool` or a named enum; its pattern (the dependent definition) is
    not translated; each specialization clang instantiated (a FunctionDecl inside
    the template with `TemplateArgument`s) is an ordinary function, named with its
    template arguments (`template_args`) and checked as any function is."""
    name = n.get("name", "")
    check_name(name, "function template")
    inner = [c for c in n.get("inner", []) if c]
    params = [c for c in inner if c.get("kind") in ("TemplateTypeParmDecl", "NonTypeTemplateParmDecl")]
    funcs = [c for c in inner if c.get("kind") == "FunctionDecl"]
    if len(params) + len(funcs) != len(inner):
        other = next(c for c in inner if c not in params and c not in funcs)
        reject(f"{other.get('kind')} in function template {name} ({line_of(n)})")
    for p in params:
        if p.get("isParameterPack"):
            reject(f"variadic template {name} ({line_of(n)})")
        if p.get("name"):
            check_name(p["name"], "template parameter", file_scope=False)
        if p.get("kind") == "NonTypeTemplateParmDecl":
            pt = parse_value_type(raw_type_str(p.get("type", {})), prog.structs,
                                  f"template parameter {p.get('name')}", ns=ns)
            if pt[0] not in ("int", "bool"):
                reject(f"non-type template parameter of type {raw_type_str(p['type'])} ({name}, {line_of(n)})")
            if pt[0] == "int" and len(pt) == 3 and pt[2].startswith("$"):
                # An anonymous enum (`$enumN`) has no C++ name to spell its argument with.
                reject(f"non-type template parameter of an anonymous enum type ({name}, {line_of(n)})")
    if not funcs or any(c.get("kind") == "TemplateArgument" for c in funcs[0].get("inner", [])):
        raise RuntimeError(f"internal: function template {name} without its pattern ({line_of(n)})")
    collect_scope(prog, funcs[1:], ns, declared, prev_map, template=n)


def template_args(prog: Program, targs: list[dict], n: dict, template: dict,
                  ns: tuple[str, ...]) -> tuple[str, str]:
    """The template arguments of a specialization: types of the slice, or integer,
    `bool` or (named) enum values. clang's dump gives a value argument as its bits
    sign-extended (`true` is -1, a `uint8_t` 255 is -1), so a value is read at its
    template parameter's type: `true`/`false`, or the integer wrapped into the
    parameter's kind (an enum's underlying kind, spelled `static_cast<E>(v)` in
    C++). Returns (`<i32,5>` for the key, `<int, 5>` in C++)."""
    params = [c for c in template.get("inner", []) if c and c.get("kind") in
              ("TemplateTypeParmDecl", "NonTypeTemplateParmDecl")]
    if len(params) != len(targs):
        raise RuntimeError(f"internal: {len(targs)} template arguments for {len(params)} parameters "
                           f"({n.get('name')}, {line_of(n)})")
    keys, cxx = [], []
    for p, a in zip(params, targs):
        where = f"template argument of {n.get('name')}, {line_of(n)}"
        if p["kind"] == "TemplateTypeParmDecl" and "type" in a and "value" not in a:
            qt = raw_type_str(a["type"])
            t = parse_value_type(qt, prog.structs, where, allow_array=False, ns=ns)
            keys.append(type_mangle("val", t))
            cxx.append(qt)
        elif p["kind"] == "NonTypeTemplateParmDecl" and isinstance(a.get("value"), int):
            pt = parse_value_type(raw_type_str(p.get("type", {})), prog.structs, where, ns=ns)
            if pt == ("bool",):
                v = "true" if a["value"] else "false"
                keys.append(v)
                cxx.append(v)
            elif pt[0] == "int" and len(pt) in (2, 3):
                z = wrap(pt[1], a["value"])
                keys.append(str(z))
                lo, _ = kind_range(pt[1])
                v = f"{z}u" if pt[1][0] == "u" else f"({z + 1} - 1)" if z == lo else str(z)
                if len(pt) == 3:
                    # An enum: its value read at the underlying type, converted back.
                    en = ENUMS[pt[2]]
                    if not en["lo"] <= z <= en["hi"]:
                        reject(f"template argument {z} outside the values of enum {pt[2]} ({where})")
                    v = f"static_cast<{pt[2]}>({v})"
                cxx.append(v)
            else:
                raise RuntimeError(f"internal: template parameter of type {pt} ({where})")
        else:
            reject(f"template argument outside the slice ({where}): types and integer values only")
    return "<" + ",".join(keys) + ">", "<" + ", ".join(cxx) + ">"


def enum_decl(prog: Program, n: dict, ns: tuple[str, ...]) -> None:
    """An enumeration at namespace scope ([dcl.enum]), scoped (`enum class`) or
    not, named or anonymous. With a fixed underlying type (`: T`, and every
    scoped enumeration, `int` by default) its values are exactly those of `T`;
    without one the underlying type is the pinned clang's choice, `int` if a
    constant is negative, else `unsigned int` (constants outside them are
    rejected), and its values are `bmin..bmax`, the smallest two's-complement
    bit range holding every constant ([dcl.enum]/8). Each enumerator's value is
    clang's constant evaluation (checked against `const_int`) or the previous
    one's plus 1 (the first 0). The type is its underlying integer type tagged with
    its name (`("int", kind, qname)`), so conversions out of it are the integer
    ones; conversions into one without a fixed type are checked (`check_enum_conv`,
    at run time and in constant initializers)."""
    name = n.get("name")
    where = f"enum {name or '(anonymous)'}, {line_of(n)}"
    if name:
        check_name(name, "enum")
        check_type_name(name, n)
    consts = [c for c in n.get("inner", []) if c]
    if not consts:
        reject(f"enum without enumerators: an opaque declaration or an empty enum ({where})")
    fixed = "fixedUnderlyingType" in n
    kind = None
    if fixed:
        ut, _ = strip_const(raw_type_str(n["fixedUnderlyingType"]))
        if ut not in INT_TYPES:
            reject(f"enum with underlying type {ut} ({where})")
        kind = INT_TYPES[ut]
    qname = "::".join((*ns, name)) if name else f"$enum{len(ENUMS)}"
    if qname in ENUMS or qname in prog.structs:
        reject(f"enum {qname} declared twice or named like a struct ({where})")
    nxt, vals = 0, []
    for c in consts:
        if c.get("kind") != "EnumConstantDecl":
            reject(f"{c.get('kind')} in an enum ({where})")
        check_name(c.get("name", ""), "enumerator", file_scope=bool(not n.get("scopedEnumTag")))
        z = enum_value(prog, c["inner"][-1], where) if c.get("inner") else nxt
        ENUM_CONSTS[c["id"]] = (z, qname)
        vals.append(z)
        nxt = z + 1
    if fixed:
        lo, hi = kind_range(kind)
        if not all(lo <= z <= hi for z in vals):
            raise RuntimeError(f"internal: enumerator outside {kind} ({where})")
    else:
        kind = "i32" if min(vals) < 0 else "u32"
        klo, khi = kind_range(kind)
        if not all(klo <= z <= khi for z in vals):
            reject(f"enum without a fixed underlying type with an enumerator outside int and unsigned int ({where})")
        bmax = (1 << max(abs(min(vals)) - 1 if min(vals) < 0 else 0, max(vals)).bit_length()) - 1
        lo, hi = (0, bmax) if min(vals) >= 0 else (-bmax - 1, bmax)
    ENUMS[qname] = {"kind": kind, "lo": lo, "hi": hi, "fixed": fixed, "scoped": bool(n.get("scopedEnumTag"))}
    if not name:
        loc = n.get("loc", {})
        if "expansionLoc" in loc or loc.get("_line") is None or "col" not in loc:
            reject(f"anonymous enum from a macro ({where})")
        sp = f"(unnamed enum at {prog.src}:{loc['_line']}:{loc['col']})"
        ENUM_SPELLING[sp] = qname
        ENUM_SPELLING["::".join((*ns, sp))] = qname


def enum_value(prog: Program, x: dict, where: str) -> int:
    """An enumerator's initializer: clang's `ConstantExpr` (possibly converted to
    the underlying type), its value clang's, checked against `const_int`."""
    if x.get("kind") == "ImplicitCastExpr" and x.get("castKind") == "IntegralCast":
        x = kid(x, 0)
    if x.get("kind") != "ConstantExpr" or "value" not in x:
        raise RuntimeError(f"internal: enumerator initializer {x.get('kind')} ({where})")
    z = const_text(x["value"])
    _, f = const_int(prog, kid(x, 0))
    if f != z:
        raise RuntimeError(f"internal: enumerator folded to {f}, clang says {z} ({where})")
    return z


def type_alias(prog: Program, n: dict, ns: tuple[str, ...], block: bool = False) -> None:
    """`typedef T name;` / `using name = T;` ([dcl.typedef]): a name for a type of
    the slice (an integer type, `bool`, an enum, a struct or a constant-length
    array of these). clang's types carry the alias's desugaring
    (`desugaredQualType`), which the translation reads, so the alias itself has
    no meaning beyond the check of its type. Aliases of reference, pointer and
    function types are rejected."""
    name = n.get("name", "")
    check_name(name, "type alias", file_scope=not block)
    check_type_name(name, n)
    qt = raw_type_str(n.get("type", {}))
    if "&" in qt or "*" in qt or "(" in qt:
        reject(f"typedef / using type alias of a reference, pointer or function type ({name}, {line_of(n)})")
    parse_value_type(qt, prog.structs, f"type alias {name}, {line_of(n)}", allow_array=True, ns=ns)
    if block and (resolve_alias(name, ns) or resolve_struct(name, prog.structs, ns) or resolve_enum(name, ns)):
        # clang keeps an alias's name in some types (`V[2]`), read as a
        # namespace-scope name (`unalias`), so a block-scope alias must not
        # shadow one.
        reject(f"block-scope type alias {name} shadowing a namespace-scope type ({line_of(n)})")
    if not block:
        # Block-scope aliases are desugared in clang's types except in an array
        # type's element (`V[2]`), which then names no namespace-scope type
        # (above) and is rejected; a function type's string can only name a
        # namespace-scope one.
        qn = "::".join((*ns, name))
        if qn in ALIASES:
            reject(f"type alias {qn} declared twice ({line_of(n)})")
        ALIASES[qn] = qt


def check_type_name(name: str, n: dict) -> None:
    """A program's type (struct, enum, alias) is not named like a standard integer
    type (`int32_t`, `size_t`): those names are read as the pinned typedefs."""
    if name in INT_TYPES:
        reject(f"type named like a standard integer type ({name}, {line_of(n)})")


MAX_GLOBALS = 200


def global_const(prog: Program, n: dict, ns: tuple[str, ...], block: bool = False) -> None:
    """A `const` or `constexpr` object at namespace scope, or a `static const` /
    `static constexpr` one at block scope: an integer, `bool`, enum, struct or
    array of these, its initializer a constant (`const_value`, folded as clang
    does; one undefined at run time is rejected). It has static storage duration
    and constant initialization ([basic.start.static]), so it holds its value
    before any function runs and is never written (it is `const`): a value of the
    translation (`def gvN : Val`), referenced by declaration. Mutable globals and
    static locals, `extern`, `thread_local` and `inline` variables are rejected."""
    name = n.get("name", "")
    where = f"{'static local' if block else 'global variable'} {name}, {line_of(n)}"
    qt = raw_type_str(n.get("type", {}))
    sc = n.get("storageClass")
    if block and not (qt.startswith("const ") or n.get("constexpr")):
        reject(f"storage class {sc} (variable {name}, {line_of(n)}): "
               "only static const and static constexpr locals")
    if not block and not (qt.startswith("const ") or n.get("constexpr")):
        reject(f"global variable {name} ({line_of(n)}): only const and constexpr objects")
    if sc not in (None, "static"):
        reject(f"storage class {sc} ({where})")
    if n.get("tls"):
        reject(f"thread-local variable {name} ({line_of(n)})")
    if n.get("inline"):
        reject(f"inline variable {name} ({line_of(n)})")
    check_name(name, "variable", file_scope=not block)
    if n.get("init") not in ("c", "list") or not n.get("inner"):
        reject(f"constant {name} without an initializer ({line_of(n)})")
    t = parse_value_type(qt, prog.structs, where, allow_array=True, ns=ns)
    if len(prog.globals) >= MAX_GLOBALS:
        reject(f"more than {MAX_GLOBALS} constant objects")
    val, z = const_value(prog, n["inner"][-1], t)
    prog.globals[n["id"]] = (name, t, f"gv{len(prog.globals)}", val, z)


def node_kind(prog: Program, n: dict) -> str | None:
    """The integer kind (or "bool") of an expression's type, None if outside."""
    qt, _ = strip_const(raw_type_str(n.get("type", {})))
    if qt == "bool":
        return "bool"
    if qt in INT_TYPES:
        return INT_TYPES[qt]
    en = resolve_enum(qt)
    return ENUMS[en]["kind"] if en is not None else None


def const_value(prog: Program, n: dict, t) -> tuple[str, int | None]:
    """The Lean `Val` of a constant initializer of type `t` (an initializer list
    of an array or struct, omitted members zero; or a scalar constant,
    `const_int`), and the value of a scalar."""
    k = n.get("kind")
    if t[0] in ("array", "struct"):
        if k == "ImplicitValueInitExpr":
            return zero_val(t, prog.structs), None
        if k != "InitListExpr":
            reject(f"constant initializer {k} of an aggregate ({line_of(n)})")
        filler, inner = n.get("array_filler", []), n.get("inner", [])
        if t[0] == "struct":
            fields = prog.structs[t[1]]
            if filler or len(inner) != len(fields):
                reject(f"initializer shape of struct {t[1]} ({line_of(n)})")
            vals = [const_value(prog, c, ft)[0] for (_, ft), c in zip(fields, inner)]
            return f"(.record {lean_module.lean_str(t[1])} [{', '.join(vals)}])", None
        if filler and inner:
            reject(f"initializer shape of an array ({line_of(n)})")
        elems = filler[1:] if filler else inner
        if len(elems) > t[2] or (not filler and len(elems) != t[2]):
            reject(f"initializer shape of an array ({line_of(n)})")
        vals = [const_value(prog, c, t[1])[0] for c in elems]
        vals += [zero_val(t[1], prog.structs)] * (t[2] - len(vals))
        return f"(.seq {lean_ty(t[1])} [{', '.join(vals)}])", None
    if k == "InitListExpr":
        elems = n.get("inner", [])
        if len(elems) == 1:
            return const_value(prog, elems[0], t)
        if not elems:
            return zero_val(t, prog.structs), 0
        reject(f"scalar initializer in braces ({line_of(n)})")
    rk, z = const_int(prog, n)
    if t == ("bool",):
        if rk != "bool":
            raise RuntimeError(f"internal: bool initialised by {rk}")
        return f"(.bool {'true' if z else 'false'})", z
    if t[1] != rk:
        raise RuntimeError(f"internal: {t} initialised by {rk}")
    return (f"(.int .{rk} {z})" if z >= 0 else f"(.int .{rk} ({z}))"), z


def const_text(v) -> int:
    """The integer of clang's `ConstantExpr` value (`true`/`false` for bool)."""
    return {"true": 1, "false": 0}[v] if v in ("true", "false") else int(v)


def wrap(k: str, z: int) -> int:
    lo, hi = kind_range(k)
    return (z - lo) % (hi - lo + 1) + lo


def check_enum_conv(en: str, z: int | None, n: dict) -> None:
    """A conversion into enum `en` (`FnCtx.e_cast`, `const_int`): into one without
    a fixed underlying type a value outside its values `lo..hi` is undefined
    ([expr.static.cast]/10), which no sanitizer reports at the conversion, so only
    a constant `z` inside them is admitted (None: not a constant)."""
    e = ENUMS[en]
    if e["fixed"]:
        return
    if z is None:
        reject(f"conversion of a non-constant to enum {en} without a fixed underlying type ({line_of(n)})")
    if not e["lo"] <= z <= e["hi"]:
        reject(f"conversion of {z} to enum {en} outside its values {e['lo']}..{e['hi']} ({line_of(n)})")


def const_int(prog: Program, n: dict) -> tuple[str, int]:
    """An integral constant expression of the slice, evaluated as the pinned clang
    does ([expr.const]): literals, enumerators, constant objects (`prog.globals`),
    parentheses, integral and `bool` conversions (modulo 2^N, [conv.integral];
    into an enum without a fixed type only its values, `check_enum_conv`),
    unary `+ - ~ !`, binary `+ - * / % << >> & | ^`, comparisons, `&& ||`, `?:`
    (operands converted by clang's explicit casts). An operation that would be
    undefined at run time (signed overflow, division by zero, a shift count out
    of range) is rejected. Returns (kind or "bool", value)."""
    k = n.get("kind")
    if k in ("ParenExpr", "ConstantExpr"):
        return const_int(prog, kid(n, -1) if k == "ConstantExpr" else kid(n, 0))
    if k == "SubstNonTypeTemplateParmExpr":
        r = kid(n, -1)
        if r.get("kind") == "IntegerLiteral" and node_kind(prog, r) not in (None, "bool"):
            return node_kind(prog, r), int(r["value"])
        return const_int(prog, r)
    where = f"{k}, {line_of(n)}"
    rk = node_kind(prog, n)
    if k == "IntegerLiteral":
        if rk is None or rk == "bool":
            reject(f"integer literal of type {raw_type_str(n['type'])} ({line_of(n)})")
        z = int(n["value"])
        check_literal_token(prog, n, z)
        return rk, z
    if k == "CharacterLiteral":
        return "i8", char_value(prog, n)
    if k == "CXXBoolLiteralExpr":
        return "bool", int(bool(n.get("value")))
    if k == "ImplicitValueInitExpr" and rk is not None:
        return rk, 0
    if k == "DeclRefExpr":
        d = n.get("referencedDecl", {})
        if d.get("kind") == "EnumConstantDecl" and d.get("id") in ENUM_CONSTS:
            z, en = ENUM_CONSTS[d["id"]]
            return (rk if rk is not None else ENUMS[en]["kind"] if en in ENUMS else "i32"), z
        g = prog.globals.get(d.get("id"))
        if g is not None and g[4] is not None:
            return ("bool" if g[1] == ("bool",) else g[1][1]), g[4]
        reject(f"constant initializer naming {d.get('name')} ({line_of(n)}): "
               "only enumerators and scalar constants")
    if k in ("ImplicitCastExpr", "CStyleCastExpr", "CXXStaticCastExpr"):
        ck = n.get("castKind")
        if ck in ("LValueToRValue", "NoOp"):
            return const_int(prog, kid(n, 0))
        _, z = const_int(prog, kid(n, 0))
        if ck == "IntegralCast" and rk not in (None, "bool"):
            en = resolve_enum(strip_const(raw_type_str(n.get("type", {})))[0])
            if en is not None:
                check_enum_conv(en, z, n)
            return rk, wrap(rk, z)
        if ck == "IntegralToBoolean" and rk == "bool":
            return "bool", int(z != 0)
        reject(f"constant initializer with a {ck} cast ({line_of(n)})")
    if k == "UnaryOperator" and n.get("opcode") in ("-", "+", "~", "!"):
        ak, z = const_int(prog, kid(n, 0))
        if n["opcode"] == "!":
            return "bool", int(not z)
        if ak == "bool" or rk != ak:
            raise RuntimeError(f"internal: unpromoted operand of unary {n['opcode']} ({where})")
        lo, hi = kind_range(ak)
        r = {"-": -z, "+": z, "~": -z - 1}[n["opcode"]]
        if ak[0] == "i" and not lo <= r <= hi:
            reject(f"constant initializer overflows {ak} ({line_of(n)})")
        return ak, wrap(ak, r)
    if k == "BinaryOperator" and n.get("opcode") in ("&&", "||"):
        _, a = const_int(prog, kid(n, 0))
        if (n["opcode"] == "&&") != bool(a):
            return "bool", int(bool(a))
        _, b = const_int(prog, kid(n, 1))
        return "bool", int(bool(b))
    if k == "BinaryOperator" and n.get("opcode") in CMP:
        ak, a = const_int(prog, kid(n, 0))
        bk, b = const_int(prog, kid(n, 1))
        if ak != bk:
            raise RuntimeError(f"internal: comparison of {ak} and {bk} ({where})")
        return "bool", int({"<": a < b, ">": a > b, "<=": a <= b, ">=": a >= b, "==": a == b,
                            "!=": a != b}[n["opcode"]])
    if k == "BinaryOperator" and n.get("opcode") in ARITH:
        op = n["opcode"]
        ak, a = const_int(prog, kid(n, 0))
        bk, b = const_int(prog, kid(n, 1))
        if rk in (None, "bool") or ak != rk or (op not in ("<<", ">>") and bk != rk):
            raise RuntimeError(f"internal: constant {op} of {ak}, {bk} at {rk} ({where})")
        r = const_binop(op, rk, a, b)
        if r is None:
            reject(f"constant initializer with undefined behaviour ({op} on {rk}, {line_of(n)})")
        return rk, r
    if k == "ConditionalOperator":
        _, c = const_int(prog, kid(n, 0))
        return const_int(prog, kid(n, 1 if c else 2))
    reject(f"constant initializer outside the slice ({where}): literals, constants, casts and arithmetic only")


def const_binop(op: str, k: str, a: int, b: int) -> int | None:
    """`a op b` at kind `k` as the core computes it (`Core/Int.lean` `binop`:
    C++20 `<<` wraps modulo 2^N); None is undefined."""
    lo, hi = kind_range(k)
    bits = KIND_BITS[k]
    signed = k[0] == "i"

    def fit(z: int) -> int | None:
        if signed:
            return z if lo <= z <= hi else None
        return z % (hi + 1)

    if op in ("/", "%"):
        if b == 0 or (signed and a == lo and b == -1):
            return None
        q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)   # truncating
        return fit(q if op == "/" else a - b * q)
    if op in ("<<", ">>"):
        if b < 0 or b >= bits:
            return None
        return a >> b if op == ">>" else wrap(k, a << b)
    if op in ("&", "|", "^"):
        m = 2 ** bits
        r = {"&": (a % m) & (b % m), "|": (a % m) | (b % m), "^": (a % m) ^ (b % m)}[op]
        return r - m if signed and r > hi else r
    return fit({"+": a + b, "-": a - b, "*": a * b}[op])


def char_value(prog: Program, n: dict) -> int:
    """The value of a character literal: type `char` ([lex.ccon]), the raw token
    one plain character or a simple escape (the raw gate) denoting exactly clang's
    value."""
    if raw_type_str(n.get("type", {})) != "char":
        reject(f"character literal of type {raw_type_str(n.get('type', {}))} ({line_of(n)})")
    z = int(n["value"])
    loc = n.get("range", {}).get("begin", {})
    loc = loc.get("spellingLoc", loc)
    if loc.get("_file") == prog.src and "offset" in loc:
        tok = prog.text[loc["offset"]:loc["offset"] + loc.get("tokLen", 0)]
        m = re.fullmatch(r"'([^'\\]|\\(.))'", tok)
        if not m:
            reject(f"character literal {tok!r} ({line_of(n)})")
        v = ord(m.group(1)) if len(m.group(1)) == 1 else CHAR_ESCAPES.get(m.group(2), -1)
        if v != z:
            reject(f"character literal {tok!r} read as {z} ({line_of(n)})")
    return z


def record(prog: Program, n: dict, ns: tuple[str, ...]) -> None:
    if n.get("tagUsed") != "struct":
        reject(f"non-struct record ({n.get('tagUsed')}, {line_of(n)})")
    name = n.get("name")
    if not name:
        reject(f"anonymous struct ({line_of(n)})")
    check_name(name, "struct")
    check_type_name(name, n)
    if not n.get("completeDefinition"):
        return
    if n.get("bases"):
        reject(f"struct with base class ({name}, {line_of(n)})")
    dd = n.get("definitionData", {})
    if not dd.get("isAggregate") or not dd.get("isTrivial"):
        reject(f"non-trivial or non-aggregate struct {name} ({line_of(n)})")
    qname = "::".join((*ns, name))
    if qname in prog.structs:
        reject(f"struct {qname} defined twice")
    if len(prog.structs) >= MAX_STRUCTS:
        reject(f"more than {MAX_STRUCTS} structs")
    fields = []
    for f in n.get("inner", []):
        if f.get("isImplicit"):
            if f.get("kind") == "CXXMethodDecl" and f.get("name") == "operator=":
                prog.implicit_assign_ids.add(f["id"])
            continue
        fk = f.get("kind")
        if fk == "CXXRecordDecl":
            reject(f"nested struct definition ({line_of(f)})")
        if fk != "FieldDecl":
            v, r = kinds.classify("decl", fk) if fk in KINDS_INV["decl"] else (kinds.REJECTED, "")
            reject(f"{r or fk} in struct {qname} ({line_of(f)})")
        if f.get("isBitfield"):
            reject(f"bit-field {f.get('name')} ({line_of(f)})")
        if f.get("hasInClassInitializer"):
            reject(f"default member initializer on {f.get('name')} ({line_of(f)})")
        if not f.get("name"):
            reject(f"unnamed field ({line_of(f)})")
        check_name(f["name"], "field", file_scope=False)
        ft = parse_value_type(raw_type_str(f["type"]), prog.structs, f"field {f['name']}",
                              allow_array=True, ns=ns)
        fields.append((f["name"], ft))
    if not fields:
        reject(f"empty struct {qname} ({line_of(n)})")
    prog.structs[qname] = fields
    parse_value_type(qname, prog.structs, f"struct {qname}", ns=ns)


def signature(prog: Program, n: dict, qname: str, ns: tuple[str, ...] = ()) -> Func:
    qt = raw_type_str(n["type"])
    m = re.fullmatch(r"(.*?)\s*\((.*)\)", qt)
    if not m:
        reject(f"function type {qt} ({qname})")
    ret = parse_value_type(m.group(1), prog.structs, f"result of {qname}", allow_void=True, ns=ns)
    params = []
    for p in n.get("inner", []):
        if p.get("kind") != "ParmVarDecl":
            continue
        if not p.get("name"):
            reject(f"unnamed parameter ({qname})")
        check_name(p["name"], "parameter", file_scope=False)
        if p.get("storageClass"):
            reject(f"storage class {p['storageClass']} (parameter {p['name']})")
        mode, vt = parse_param_or_local_type(p["type"], prog.structs, f"parameter {p['name']}", ns=ns)
        # A default argument ([dcl.fct.default]) is translated at each call that
        # uses it, where clang materialises it (`FnCtx.e_default_arg`).
        if (p.get("init") or any(c for c in p.get("inner", []) if c)) and mode != "val":
            reject(f"default argument on reference parameter {p['name']} ({qname})")
        params.append((p["id"], p["name"], mode, vt))
    fn = Func(n, qname, ret, params)
    fn.ns = ns
    return fn


# --- expressions ---------------------------------------------------------------------


class Ex:
    def __init__(self, code: str, rep, call: bool = False, risky: bool = False, const: int | None = None):
        self.code, self.rep, self.call, self.risky, self.const = code, rep, call, risky, const


def merge(code: str, rep, parts: list[Ex], risky: bool = False) -> Ex:
    return Ex(code, rep, any(p.call for p in parts), risky or any(p.risky for p in parts))


def unsequenced(parts: list[Ex], where: str, n: dict) -> None:
    calls = [p for p in parts if p.call]
    if len(calls) > 1:
        reject(f"unsequenced calls ({where}, {line_of(n)}): the evaluation order is unspecified")
    if calls and any(p.risky for p in parts if p is not calls[0]):
        reject(f"unsequenced call and operation that may fail ({where}, {line_of(n)}): "
               "the evaluation order is unspecified")


def as_cond(e: Ex) -> str:
    if e.rep == ("bool",):
        return e.code
    if e.rep[0] == "int":
        return f"(.toBool {e.code})"
    raise RuntimeError(f"internal: {e.rep} used as a condition")


def lit_int(k: str, z: int) -> str:
    return f"(.lit (.int .{k} {z}))" if z >= 0 else f"(.lit (.int .{k} ({z})))"


ARITH = {"*": "mul", "/": "div", "%": "rem", "+": "add", "-": "sub", "<<": "shl", ">>": "shr",
         "&": "band", "^": "bxor", "|": "bor"}
RISKY_ARITH = {"*", "/", "%", "+", "-", "<<", ">>"}
CMP = {"<": "lt", ">": "gt", "<=": "le", ">=": "ge", "==": "eq", "!=": "ne"}


class FnCtx:
    def __init__(self, prog: Program, fn: Func):
        self.prog, self.fn = prog, fn
        self.slots: dict[str, int] = {}
        for i, (pid, _, _, _) in enumerate(fn.params):
            self.slots[pid] = i
        self.next = len(fn.params)
        self.decl_types: dict[str, tuple] = {pid: t for pid, _, _, t in fn.params}
        # Local lvalue references: decl_id -> (place_str, read_expr_str, val_type, root_slot)
        self.ref_aliases: dict[str, tuple[str, str, tuple, int]] = {}

    def new_slot(self, decl_id: str | None, t) -> int:
        s = self.next
        self.next += 1
        if self.next > MAX_LOCALS:
            reject(f"more than {MAX_LOCALS} locals in {self.fn.key}")
        if decl_id is not None:
            self.slots[decl_id] = s
            self.decl_types[decl_id] = t
        self.fn.frame += sizeof(t, self.prog.structs)
        self.fn.nlocals += 1
        return s

    def ty(self, n: dict, allow_void: bool = False):
        qt = raw_type_str(n.get("type", {}))
        return parse_value_type(qt, self.prog.structs, f"{n.get('kind')}, {line_of(n)}",
                                allow_array=True, allow_void=allow_void, ns=self.fn.ns)

    def expr(self, n: dict) -> Ex:
        k = n["kind"]
        rule = EXPR_RULES.get(k)
        if rule is None:
            if k in STMT_RULES:
                reject(f"statement in expression position ({k}, {line_of(n)})")
            v, r = kinds.classify("stmt", k) if k in KINDS_INV["stmt"] else (kinds.REJECTED, "")
            reject(f"{r or 'expression'} ({k}, {line_of(n)})")
        return rule(self, n)

    def e_paren(self, n):
        return self.expr(kid(n, 0))

    def e_bool(self, n):
        v = "true" if n.get("value") else "false"
        return Ex(f"(.lit (.bool {v}))", ("bool",))

    def e_int(self, n):
        t = self.ty(n)
        if t[0] != "int":
            reject(f"integer literal of type {raw_type_str(n['type'])} ({line_of(n)})")
        k = t[1]
        z = int(n["value"])
        lo, hi = kind_range(k)
        if not lo <= z <= hi:
            reject(f"integer literal {n['value']} outside {k} ({line_of(n)})")
        check_literal_token(self.prog, n, z)
        return Ex(lit_int(k, z), t, const=z)

    def e_ref(self, n):
        d = n.get("referencedDecl", {})
        if d.get("kind") == "EnumConstantDecl":
            # An enumerator: a constant of its enum type (`enum_decl`).
            if d.get("id") not in ENUM_CONSTS:
                reject(f"enumerator {d.get('name')} of an enum outside namespace scope ({line_of(n)})")
            z = ENUM_CONSTS[d["id"]][0]
            t = self.ty(n)
            return Ex(lit_int(t[1], z), t, const=z)
        if d.get("id") in self.prog.globals:
            _, t, gname, _, z = self.prog.globals[d["id"]]
            return Ex(f"(.lit {gname})", t, const=z if t[0] == "int" else None)
        if d.get("kind") not in ("VarDecl", "ParmVarDecl"):
            if d.get("kind") == "FunctionDecl":
                reject(f"function designator outside a call ({d.get('name')}, {line_of(n)})")
            reject(f"reference to a {d.get('kind')} ({line_of(n)})")
        did = d["id"]
        if did in self.ref_aliases:
            _, read_str, t, _ = self.ref_aliases[did]
            return Ex(read_str, t)
        if did not in self.slots:
            reject(f"reference to {d.get('name')} outside the function's locals ({line_of(n)})")
        t = self.decl_types[did]
        return Ex(f"(.var {self.slots[did]})", t)

    def e_cast(self, n):
        ck = n["castKind"]
        inner = kid(n, 0)
        if ck == "ArrayToPointerDecay":
            reject(f"array decaying to a pointer outside indexing ({line_of(n)})")
        if ck == "FunctionToPointerDecay":
            reject(f"function designator outside a call ({line_of(n)})")
        to = self.ty(n)
        e = self.expr(inner)
        if ck in ("LValueToRValue", "NoOp"):
            return e
        if ck == "IntegralCast":
            if to[0] == "int" and (e.rep == ("bool",) or e.rep[0] == "int"):
                if e.rep == to:
                    return e
                if len(to) > 2:
                    check_enum_conv(to[2], None if e.rep == ("bool",) else e.const, n)
                out = merge(f"(.conv .{to[1]} {e.code})", to, [e])
                if e.const is not None and e.rep != ("bool",):
                    out.const = wrap(to[1], e.const)
                return out
            reject(f"integer conversion to {raw_type_str(n['type'])} ({line_of(n)})")
        if ck == "IntegralToBoolean":
            if to != ("bool",):
                reject(f"conversion to {raw_type_str(n['type'])} ({line_of(n)})")
            if e.rep == ("bool",):
                return e
            return merge(f"(.toBool {e.code})", ("bool",), [e])
        raise RuntimeError(f"internal: unhandled cast {ck}")

    def e_construct(self, n):
        """Trivial copy/move construction of an admitted aggregate struct."""
        t = self.ty(n)
        if t[0] != "struct":
            reject(f"constructor call for non-struct ({line_of(n)})")
        inner = [c for c in n.get("inner", []) if c]
        if len(inner) != 1:
            reject(f"non-copy constructor call for struct {t[1]} ({line_of(n)})")
        e = self.expr(inner[0])
        if e.rep != t:
            reject(f"constructor conversion for struct {t[1]} ({line_of(n)})")
        return e

    def e_opcall(self, n):
        reject(f"operator call inside an expression ({line_of(n)})")

    def e_char(self, n):
        """A character literal: a `char` (`i8`, signed by the pin), its value the
        character's code (`char_value`)."""
        z = char_value(self.prog, n)
        return Ex(lit_int("i8", z), ("int", "i8"), const=z)

    def e_constant(self, n):
        """clang's `ConstantExpr` (a case label, an enumerator, an `if constexpr`
        condition): its operand, a constant expression, whose evaluation cannot be
        undefined."""
        return self.expr(kid(n, 0))

    def e_subst(self, n):
        """A non-type template parameter in a specialization: its argument, the
        node's last operand."""
        r = kid(n, -1)
        if r.get("kind") == "IntegerLiteral":
            # clang's literal of the argument's value, located at the parameter's
            # use: no token of its own to check.
            t = self.ty(r)
            z = int(r["value"])
            if t[0] != "int" or not kind_range(t[1])[0] <= z <= kind_range(t[1])[1]:
                reject(f"template argument {z} of type {raw_type_str(r['type'])} ({line_of(n)})")
            e = Ex(lit_int(t[1], z), t, const=z)
        elif (r.get("kind") == "CStyleCastExpr" and r.get("castKind") == "IntegralCast"
              and len(self.ty(r)) == 3 and len(r.get("inner", [])) == 1
              and r["inner"][0].get("kind") in ("IntegerLiteral", "CharacterLiteral")
              and self.ty(r["inner"][0]) == ("int", self.ty(r)[1])):
            # An enum argument: clang's literal of its underlying type (a
            # `CharacterLiteral` of the value's unsigned bits for a char-sized
            # one) cast to the enum, at the parameter's use.
            t = self.ty(r)
            z = wrap(t[1], int(r["inner"][0]["value"]))
            if not ENUMS[t[2]]["lo"] <= z <= ENUMS[t[2]]["hi"]:
                reject(f"template argument {z} outside the values of enum {t[2]} ({line_of(n)})")
            e = Ex(lit_int(t[1], z), t, const=z)
        else:
            e = self.expr(r)
        if e.rep != self.ty(n):
            raise RuntimeError(f"internal: template argument of {e.rep} for {self.ty(n)} ({line_of(n)})")
        return e

    def e_default_arg(self, n):
        """A default argument ([dcl.fct.default]): clang materialises the
        parameter's initializer at the call; it is evaluated there, each call."""
        e = self.expr(kid(n, 0))
        if e.rep != self.ty(n):
            raise RuntimeError(f"internal: default argument of {e.rep} for {self.ty(n)} ({line_of(n)})")
        return e

    def e_unary(self, n):
        op = n["opcode"]
        if op in ("++", "--"):
            reject(f"++ or -- inside an expression ({line_of(n)}): side effects only as statements")
        e = self.expr(kid(n, 0))
        if op == "-":
            if e.rep[0] != "int":
                reject(f"unary - on non-integer ({line_of(n)})")
            risky = e.rep[1].startswith("i")
            out = merge(f"(.neg {e.code})", e.rep, [e], risky=risky)
            if e.const is not None:
                lo, hi = kind_range(e.rep[1])
                if not risky or lo <= -e.const <= hi:
                    out.const = wrap(e.rep[1], -e.const)
            return out
        if op == "+":
            if e.rep[0] != "int":
                reject(f"unary + on non-integer ({line_of(n)})")
            return e
        if op == "~":
            if e.rep[0] != "int":
                reject(f"unary ~ on non-integer ({line_of(n)})")
            return merge(f"(.bnot {e.code})", e.rep, [e])
        if op == "!":
            return merge(f"(.lnot {as_cond(e)})", ("bool",), [e])
        raise RuntimeError(f"internal: unary {op}")

    def e_binary(self, n):
        op = n["opcode"]
        if op == "=":
            reject(f"assignment inside an expression ({line_of(n)}): side effects only as statements")
        a, b = self.expr(kid(n, 0)), self.expr(kid(n, 1))
        if op in ("&&", "||"):
            c = "land" if op == "&&" else "lor"
            return merge(f"(.{c} {as_cond(a)} {as_cond(b)})", ("bool",), [a, b])
        unsequenced([a, b], f"operands of {op}", n)
        if op in CMP:
            if a.rep != b.rep or (a.rep[0] != "int" and a.rep != ("bool",)):
                reject(f"comparison {op} on {a.rep} and {b.rep} ({line_of(n)})")
            return merge(f"(.cmp .{CMP[op]} {a.code} {b.code})", ("bool",), [a, b])
        if op in ARITH:
            t = self.ty(n)
            if t[0] != "int":
                reject(f"operator {op} at type {raw_type_str(n['type'])} ({line_of(n)})")
            return merge(f"(.bin .{ARITH[op]} {a.code} {b.code})", t, [a, b], risky=op in RISKY_ARITH)
        raise RuntimeError(f"internal: binary {op}")

    def e_compound(self, n):
        reject(f"compound assignment inside an expression ({line_of(n)}): side effects only as statements")

    def e_cond(self, n):
        c, a, b = (self.expr(kid(n, i)) for i in range(3))
        t = self.ty(n)
        if a.rep != t or b.rep != t:
            reject(f"conditional operator branch type mismatch ({line_of(n)})")
        return merge(f"(.cond {as_cond(c)} {a.code} {b.code})", t, [c, a, b])

    def e_member(self, n):
        if n.get("isArrow"):
            reject(f"pointer dereference (->, {line_of(n)})")
        base = self.expr(kid(n, 0))
        if base.rep[0] != "struct":
            raise RuntimeError("internal: member of a non-struct")
        names = [f for f, _ in self.prog.structs[base.rep[1]]]
        i = names.index(n["name"])
        return merge(f"(.field {base.code} {i})", self.prog.structs[base.rep[1]][i][1], [base])

    def e_subscript(self, n):
        base, idx = kid(n, 0), kid(n, 1)
        if not (base.get("kind") == "ImplicitCastExpr" and base.get("castKind") == "ArrayToPointerDecay"):
            reject(f"indexing through a pointer ({line_of(n)}): only a declared array may be indexed")
        arr = kid(base, 0)
        if not designator(arr):
            reject(f"indexing an array that is not a variable, field or element ({line_of(n)})")
        a = self.expr(arr)
        if a.rep[0] != "array":
            raise RuntimeError("internal: subscript of a non-array")
        i = self.expr(idx)
        unsequenced([a, i], "array and index", n)
        safe = i.const is not None and 0 <= i.const < a.rep[2]
        return merge(f"(.index {a.code} {i.code})", a.rep[1], [a, i], risky=not safe)

    def resolve_call(self, n: dict) -> tuple[str | None, Func | None]:
        """Returns ('abort', None) for std::abort/abort, else (key, Func)."""
        callee = kid(n, 0)
        if not (callee.get("kind") == "ImplicitCastExpr" and callee.get("castKind") == "FunctionToPointerDecay"
                and kid(callee, 0).get("kind") == "DeclRefExpr"
                and kid(callee, 0).get("referencedDecl", {}).get("kind") == "FunctionDecl"):
            reject(f"call through a function pointer ({line_of(n)})")
        ref = kid(callee, 0)["referencedDecl"]
        def_id = self.prog.decl_to_def.get(ref["id"])
        if def_id is not None:
            fn = self.prog.funcs_by_id[def_id]
            return fn.key, fn
        if ref.get("name") == "abort":
            return "abort", None
        reject(f"library or undefined function {ref.get('name')} ({line_of(n)})")

    def e_call(self, n):
        key, callee_fn = self.resolve_call(n)
        raw_args = n.get("inner", [])[1:]
        if key == "abort":
            if raw_args:
                raise RuntimeError("internal: abort with arguments")
            return Ex('(.lib "cpp::abort" [])', ("void",), call=True, risky=True)
        assert callee_fn is not None
        if callee_fn.has_mut_refs:
            reject(f"call to {callee_fn.qname} with non-const reference parameter inside an expression ({line_of(n)})")
        args = [self.expr(a) for a in raw_args]
        unsequenced(args, f"arguments of {callee_fn.qname}", n)
        rt = self.ty(n, allow_void=True)
        self.fn.calls.add(callee_fn.key)
        self.fn.frame += sizeof(rt, self.prog.structs) + sum(
            sizeof(pt, self.prog.structs) for _, _, _, pt in callee_fn.params
        )
        return Ex(f"(.call {lean_module.lean_str(callee_fn.key)} [{', '.join(a.code for a in args)}])",
                  rt, call=True, risky=True)

    def e_init_list(self, n):
        t = self.ty(n)
        parts: list[Ex] = []
        if t[0] == "struct":
            fields = self.prog.structs[t[1]]
            elems = [c for c in n.get("inner", [])]
            if n.get("array_filler") or len(elems) != len(fields):
                reject(f"initializer shape of struct {t[1]} ({line_of(n)})")
            codes = []
            for (_, ft), c in zip(fields, elems):
                e = self.init(c, ft)
                parts.append(e)
                codes.append(e.code)
            unsequenced(parts, "initializer list", n)
            return merge(f"(.mkRecord {lean_module.lean_str(t[1])} [{', '.join(codes)}])", t, parts)
        if t[0] == "array":
            filler = n.get("array_filler", [])
            inner = n.get("inner", [])
            if filler and inner:
                reject(f"initializer shape of an array ({line_of(n)})")
            elems = filler[1:] if filler else inner
            if len(elems) > t[2] or (not filler and len(elems) != t[2]):
                reject(f"initializer shape of an array ({line_of(n)})")
            codes = []
            for c in elems:
                e = self.init(c, t[1])
                parts.append(e)
                codes.append(e.code)
            unsequenced(parts, "initializer list", n)
            rest = t[2] - len(elems)
            lst = "[" + ", ".join(codes) + "]"
            if rest:
                z = f"(.lit {zero_val(t[1], self.prog.structs)})"
                lst = f"({lst} ++ List.replicate {rest} {z})" if codes else f"(List.replicate {rest} {z})"
            return merge(f"(.mkSeq {lean_ty(t[1])} {lst})", t, parts)
        # Scalar brace initialization: `int x{5};` or `int x{};`
        elems = [c for c in n.get("inner", [])]
        if len(elems) == 0:
            return Ex(f"(.lit {zero_val(t, self.prog.structs)})", t)
        if len(elems) == 1:
            return self.init(elems[0], t)
        reject(f"scalar initializer in braces ({line_of(n)})")

    def e_value_init(self, n):
        t = self.ty(n)
        return Ex(f"(.lit {zero_val(t, self.prog.structs)})", t)

    def init(self, n: dict, t) -> Ex:
        e = self.expr(n)
        if e.rep != t:
            raise RuntimeError(f"internal: initializer of {t} has {e.rep}")
        return e


def kid(n: dict, i: int) -> dict:
    inner = [c for c in n.get("inner", [])]
    if i >= len(inner) or not inner[i]:
        raise RuntimeError(f"internal: {n.get('kind')} without operand {i}")
    return inner[i]


def strip_noop(n: dict) -> dict:
    while n.get("kind") == "ParenExpr" or (
        n.get("kind") == "ImplicitCastExpr" and n.get("castKind") == "NoOp"
    ):
        n = kid(n, 0)
    return n


def designator(n: dict) -> bool:
    while True:
        k = n.get("kind")
        if k == "DeclRefExpr":
            return n.get("referencedDecl", {}).get("kind") in ("VarDecl", "ParmVarDecl")
        if k == "ParenExpr" or (k == "ImplicitCastExpr" and n.get("castKind") == "NoOp"):
            n = kid(n, 0)
        elif k == "MemberExpr" and not n.get("isArrow"):
            n = kid(n, 0)
        elif k == "ArraySubscriptExpr":
            b = kid(n, 0)
            if b.get("castKind") != "ArrayToPointerDecay":
                return False
            n = kid(b, 0)
        else:
            return False


def check_literal_token(prog: Program, n: dict, z: int) -> None:
    loc = n.get("range", {}).get("begin", {})
    loc = loc.get("spellingLoc", loc)
    if loc.get("_file") != prog.src or "offset" not in loc:
        return
    tok = prog.text[loc["offset"]:loc["offset"] + loc.get("tokLen", 0)]
    m = re.fullmatch(r"(0[xX][0-9a-fA-F]+|0[bB][01]+|0[0-7]*|[1-9][0-9]*)(?:[uU](?:ll|LL|l|L)?|(?:ll|LL|l|L)[uU]?)?", tok)
    if not m:
        reject(f"integer literal {tok!r} ({line_of(n)})")
    body = m.group(1)
    if body.startswith(("0x", "0X")):
        v = int(body, 16)
    elif body.startswith(("0b", "0B")):
        v = int(body, 2)
    elif body.startswith("0") and len(body) > 1:
        v = int(body, 8)
    else:
        v = int(body)
    if v != z:
        reject(f"integer literal {tok!r} read as {z} ({line_of(n)})")


# --- statements ----------------------------------------------------------------------

COMPOUND_OPS = {
    "*=": "mul", "/=": "div", "%=": "rem", "+=": "add", "-=": "sub",
    "<<=": "shl", ">>=": "shr", "&=": "band", "^=": "bxor", "|=": "bor",
}


def place(ctx: FnCtx, n: dict, static_only: bool = False) -> tuple[str, str, object, bool, int, set[int]]:
    """An assignable lvalue place:
    (Lean Place, Lean Expr reading it, val_type, has_risky_index, root_slot, idx_slots).
    If `static_only` is True (for local lvalue reference binding), array indices
    must be compile-time constants in bounds."""
    n = strip_noop(n)
    k = n.get("kind")
    if k == "DeclRefExpr":
        d = n.get("referencedDecl", {})
        if d.get("kind") not in ("VarDecl", "ParmVarDecl"):
            reject(f"lvalue reference to a {d.get('kind')} ({line_of(n)})")
        did = d["id"]
        if did in ctx.ref_aliases:
            p, r, t, root = ctx.ref_aliases[did]
            return p, r, t, False, root, set()
        if did not in ctx.slots:
            reject(f"reference to {d.get('name')} outside the function's locals ({line_of(n)})")
        slot = ctx.slots[did]
        return f"(.var {slot})", f"(.var {slot})", ctx.decl_types[did], False, slot, set()
    if k == "MemberExpr" and not n.get("isArrow"):
        p, r, t, ix, root, islots = place(ctx, kid(n, 0), static_only=static_only)
        names = [f for f, _ in ctx.prog.structs[t[1]]]
        i = names.index(n["name"])
        return f"(.field {p} {i})", f"(.field {r} {i})", ctx.prog.structs[t[1]][i][1], ix, root, islots
    if k == "ArraySubscriptExpr":
        b = kid(n, 0)
        if b.get("castKind") != "ArrayToPointerDecay":
            reject(f"indexing through a pointer ({line_of(n)}): only a declared array may be indexed")
        p, r, t, ix, root, islots = place(ctx, kid(b, 0), static_only=static_only)
        idx_node = kid(n, 1)
        i = ctx.expr(idx_node)
        if i.call:
            reject(f"call in the index of an assigned element ({line_of(n)})")
        safe = i.const is not None and 0 <= i.const < t[2]
        if static_only:
            if i.const is None:
                reject(f"local reference to dynamically indexed array element ({line_of(n)})")
            if not safe:
                reject(f"local reference to out-of-bounds array element ({line_of(n)})")
        used = islots | used_slots(ctx, idx_node)
        return f"(.index {p} {i.code})", f"(.index {r} {i.code})", t[1], ix or not safe, root, used
    if k == "MemberExpr":
        reject(f"pointer dereference (->, {line_of(n)})")
    reject(f"non-lvalue or unsupported place ({k}, {line_of(n)})")


def used_slots(ctx: FnCtx, n: dict) -> set[int]:
    """Every root slot read inside AST subtree `n`."""
    out: set[int] = set()
    stack = [n]
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            if x.get("kind") == "DeclRefExpr":
                did = x.get("referencedDecl", {}).get("id")
                if did in ctx.ref_aliases:
                    out.add(ctx.ref_aliases[did][3])
                elif did in ctx.slots:
                    out.add(ctx.slots[did])
            stack.extend(v for v in x.values() if isinstance(v, (dict, list)))
        elif isinstance(x, list):
            stack.extend(x)
    return out


class Stmts:
    def __init__(self, ctx: FnCtx):
        self.ctx = ctx
        # The innermost enclosing loop or switch: "loop", or a switch's continue
        # flag slot (`s_switch`).
        self.targets: list = []

    def loop_body(self, n: dict) -> str:
        self.targets.append("loop")
        try:
            return self.stmt(n)
        finally:
            self.targets.pop()

    def stmt(self, n: dict) -> str:
        k = n.get("kind")
        rule = STMT_RULES.get(k)
        if rule is None:
            if k in EXPR_RULES:
                reject(f"expression statement without effect or outside the slice ({k}, {line_of(n)})")
            v, r = kinds.classify("stmt", k) if k in KINDS_INV["stmt"] else (kinds.REJECTED, "")
            reject(f"{r or 'statement'} ({k}, {line_of(n)})")
        return rule(self, n)

    def s_block(self, n):
        return "(.block [" + ", ".join(self.stmt(c) for c in n.get("inner", [])) + "])"

    def s_null(self, n):
        return ".skip"

    def emit_mut_ref_call(self, call_node: dict, callee_fn: Func,
                          dest_decl: tuple[str, tuple] | None = None,
                          dest_place: tuple[str, tuple, bool, int, set[int]] | None = None) -> str:
        """Emit a call to a function with non-const reference parameters using
        copy-in / copy-out, checking that no reference arguments alias."""
        raw_args = call_node.get("inner", [])[1:]
        arg_exprs: list[Ex] = []
        mut_places: list[tuple[str, int, set[int]]] = []  # (place_str, root_slot, idx_slots)
        cref_roots: list[int] = []
        mut_roots: set[int] = set()

        for (_, _, mode, pt), a_node in zip(callee_fn.params, raw_args):
            if mode == "ref":
                p, r, at, ix, root, islots = place(self.ctx, a_node)
                if at != pt:
                    reject(f"reference argument type mismatch ({line_of(call_node)})")
                if root in mut_roots:
                    reject(f"aliased reference arguments in call to {callee_fn.qname} ({line_of(call_node)})")
                mut_roots.add(root)
                mut_places.append((p, root, islots))
                arg_exprs.append(Ex(r, at, risky=ix))
            elif mode == "cref":
                # Must be an lvalue designator (not a temporary)
                _, r, at, ix, root, _ = place(self.ctx, a_node)
                cref_roots.append(root)
                arg_exprs.append(Ex(r, at, risky=ix))
            else:
                arg_exprs.append(self.ctx.expr(a_node))

        # Check no mut_ref aliases a cref, nor any index of a mut_ref, nor dest_place.
        for cr in cref_roots:
            if cr in mut_roots:
                reject(f"aliased const and non-const reference arguments in call to {callee_fn.qname} ({line_of(call_node)})")
        for _, _, islots in mut_places:
            if islots & mut_roots:
                reject(f"aliased reference argument and index in call to {callee_fn.qname} ({line_of(call_node)})")
        if dest_place is not None:
            dp_str, _, dp_ix, dp_root, dp_islots = dest_place
            if dp_root in mut_roots or (dp_islots & mut_roots):
                reject(f"assignment target aliases reference argument in call to {callee_fn.qname} ({line_of(call_node)})")
            if dp_ix:
                reject(f"unsequenced call and operation that may fail (assignment to an element, {line_of(call_node)})")

        unsequenced(arg_exprs, f"arguments of {callee_fn.qname}", call_node)
        self.ctx.fn.calls.add(callee_fn.key)
        self.ctx.fn.frame += sizeof(callee_fn.ret, self.ctx.prog.structs) + sum(
            sizeof(pt, self.ctx.prog.structs) for _, _, _, pt in callee_fn.params
        )
        tmp = self.ctx.new_slot(None, ("int", "i64"))
        call_code = f"(.call {lean_module.lean_str(callee_fn.key)} [{', '.join(a.code for a in arg_exprs)}])"
        stmts = [f"(.decl {tmp} {call_code})"]
        for idx, (p, _, _) in enumerate(mut_places, start=1):
            stmts.append(f"(.assign {p} (.field (.var {tmp}) {idx}))")
        if dest_decl is not None:
            did, dt = dest_decl
            slot = self.ctx.new_slot(did, dt)
            stmts.append(f"(.decl {slot} (.field (.var {tmp}) 0))")
        elif dest_place is not None:
            stmts.append(f"(.assign {dest_place[0]} (.field (.var {tmp}) 0))")
        return "(.block [" + ", ".join(stmts) + "])"

    def maybe_mut_ref_call(self, n: dict) -> tuple[dict, Func] | None:
        inner = strip_noop(n)
        if inner.get("kind") == "CallExpr":
            key, fn = self.ctx.resolve_call(inner)
            if fn is not None and fn.has_mut_refs:
                return inner, fn
        return None

    def s_decl(self, n):
        out = []
        for d in n.get("inner", []):
            if d.get("kind") in ("TypedefDecl", "TypeAliasDecl"):
                type_alias(self.ctx.prog, d, self.ctx.fn.ns, block=True)
                out.append(".skip")
                continue
            if d.get("kind") == "EnumDecl":
                reject(f"enum in a block ({line_of(d)}): enums at namespace scope only")
            if d.get("kind") == "VarDecl" and d.get("storageClass") == "static" and (
                    raw_type_str(d.get("type", {})).startswith("const ") or d.get("constexpr")):
                # A block-scope `static const` / `static constexpr` object: a value
                # of the translation like a namespace-scope one (`global_const`).
                global_const(self.ctx.prog, d, self.ctx.fn.ns, block=True)
                out.append(".skip")
                continue
            if d.get("kind") != "VarDecl":
                v, r = kinds.classify("decl", d.get("kind", "")) if d.get("kind") in KINDS_INV["decl"] \
                    else (kinds.REJECTED, "")
                reject(f"{r or 'declaration'} in a block ({d.get('kind')}, {line_of(d)})")
            check_name(d.get("name", ""), "variable", file_scope=False)
            if d.get("storageClass"):
                reject(f"storage class {d['storageClass']} (variable {d['name']}, {line_of(d)})")
            mode, t = parse_param_or_local_type(d["type"], self.ctx.prog.structs,
                                                f"variable {d['name']}", allow_array=True, ns=self.ctx.fn.ns)
            # A `constexpr` local is a `const` one whose initializer is a constant
            # expression: an ordinary local, initialized at each entry.
            if d.get("constexpr") and mode != "val":
                reject(f"constexpr reference {d['name']} ({line_of(d)})")
            if "init" not in d or not d.get("inner"):
                reject(f"declaration without an initializer ({d['name']}, {line_of(d)})")
            if d.get("init") not in ("c", "list"):
                reject(f"initialization style {d.get('init')} ({d['name']}, {line_of(d)})")
            init = d["inner"][-1]
            if mentions(init, d["id"]):
                reject(f"variable {d['name']} used in its own initializer ({line_of(d)})")
            if mode in ("ref", "cref"):
                p, r, pt, _, root, _ = place(self.ctx, init, static_only=True)
                if pt != t:
                    reject(f"reference {d['name']} type mismatch ({line_of(d)})")
                self.ctx.ref_aliases[d["id"]] = (p, r, t, root)
                out.append(".skip")
            else:
                mc = self.maybe_mut_ref_call(init)
                if mc is not None:
                    call_node, callee_fn = mc
                    if callee_fn.ret != t:
                        reject(f"initializer type mismatch for {d['name']} ({line_of(d)})")
                    out.append(self.emit_mut_ref_call(call_node, callee_fn, dest_decl=(d["id"], t)))
                else:
                    e = self.ctx.init(init, t)
                    slot = self.ctx.new_slot(d["id"], t)
                    out.append(f"(.decl {slot} {e.code})")
        return out[0] if len(out) == 1 else "(.block [" + ", ".join(out) + "])"

    def s_if(self, n):
        inner = n.get("inner", [])
        if n.get("isConstexpr") or n.get("isConsteval"):
            reject(f"if constexpr / if consteval ({line_of(n)})")
        if n.get("hasInit") or n.get("hasVar"):
            reject(f"if with a declaration ({line_of(n)})")
        c = self.ctx.expr(inner[0])
        t = self.stmt(inner[1])
        e = self.stmt(inner[2]) if n.get("hasElse") else ".skip"
        return f"(.ite {as_cond(c)} {t} {e})"

    def s_while(self, n):
        if n.get("hasVar"):
            reject(f"while with a declaration ({line_of(n)})")
        c = self.ctx.expr(kid(n, 0))
        return f"(.loop {as_cond(c)} {self.loop_body(kid(n, 1))} .skip)"

    def s_do(self, n):
        body = self.loop_body(kid(n, 0))
        c = self.ctx.expr(kid(n, 1))
        return f"(.doWhile {body} {as_cond(c)})"

    def s_for(self, n):
        init, var, cond, inc, body = (n.get("inner", []) + [{}] * 5)[:5]
        if var:
            reject(f"for with a condition declaration ({line_of(n)})")
        i = self.stmt(init) if init else ".skip"
        c = as_cond(self.ctx.expr(cond)) if cond else "(.lit (.bool true))"
        st = self.stmt(inc) if inc else ".skip"
        return f"(.block [{i}, (.loop {c} {self.loop_body(body)} {st})])"

    def s_for_range(self, n):
        """`for (T x : a) body` ([stmt.ranged]) over a declared array `a` of `N`
        elements: `for (i = 0; i < N; i++) { T x = a[i]; body }` with a fresh
        index `i`, which is always inside `a` (`x` by value), or with `x` an alias
        of the element `a[i]` (`const T& x`, `T& x`), as the reference to `*__begin`
        is. The range is bound once, as `auto&& __range = a;` is: a local or
        parameter place without a dynamic index (as a local reference,
        `place(static_only)`), or a constant object (`global_const`), which is
        immutable, so it is copied once into a fresh local. The loop variable has
        the element type (no conversion). An init statement is rejected."""
        ctx = self.ctx
        inner = (n.get("inner", []) + [{}] * 8)[:8]
        if inner[0]:
            reject(f"range-based for loop with an init statement ({line_of(n)})")
        rexpr = inner[1]["inner"][0]["inner"][-1]
        var = inner[6]["inner"][0]
        name = var.get("name", "")
        check_name(name, "variable", file_scope=False)
        if var.get("storageClass") or var.get("constexpr"):
            reject(f"range-based for loop variable {name} with a storage class or constexpr ({line_of(n)})")
        mode, vt = parse_param_or_local_type(var["type"], ctx.prog.structs, f"variable {name}", ns=ctx.fn.ns)
        root = strip_noop(rexpr)
        while root.get("kind") in ("MemberExpr", "ArraySubscriptExpr", "ImplicitCastExpr", "ParenExpr"):
            if root.get("kind") == "ImplicitCastExpr" and root.get("castKind") not in ("NoOp", "ArrayToPointerDecay"):
                break
            root = kid(root, 0)
        pre = []
        if root.get("kind") == "DeclRefExpr" and root.get("referencedDecl", {}).get("id") in ctx.prog.globals:
            if not designator(rexpr):
                reject(f"range-based for loop over an array that is not a variable, field or element ({line_of(n)})")
            e = ctx.expr(rexpr)
            at = e.rep
            if at[0] != "array":
                reject(f"range-based for loop over a non-array ({line_of(n)})")
            tmp = ctx.new_slot(None, at)
            pre.append(f"(.decl {tmp} {e.code})")
            arr_p, rroot = f"(.var {tmp})", tmp
        else:
            arr_p, _, at, _, rroot, _ = place(ctx, rexpr, static_only=True)
            if at[0] != "array":
                reject(f"range-based for loop over a non-array ({line_of(n)})")
        if vt != at[1]:
            reject(f"range-based for loop variable {name} of another type than the elements ({line_of(n)})")
        i = ctx.new_slot(None, ("int", "i64"))
        elem_p = f"(.index {arr_p} (.var {i}))"
        if mode == "val":
            x = ctx.new_slot(var["id"], vt)
            first = f"(.decl {x} {elem_p})"
        else:
            ctx.ref_aliases[var["id"]] = (elem_p, elem_p, vt, rroot)
            first = ".skip"
        body = self.loop_body(inner[7])
        step = f"(.assign (.var {i}) (.bin .add (.var {i}) {lit_int('i64', 1)}))"
        cond = f"(.cmp .lt (.var {i}) {lit_int('i64', at[2])})"
        return "(.block [" + ", ".join(pre + [f"(.decl {i} {lit_int('i64', 0)})",
                                             f"(.loop {cond} (.block [{first}, {body}]) {step})"]) + "])"

    def s_switch(self, n):
        """`switch (e) body` ([stmt.switch]), the labels `case c:` and `default:`
        directly in the body's top-level statement list (`switch_items`). The
        condition, after clang's promotion, is evaluated once into a fresh local
        `t`; the entry index `k` is the position of the first item labelled by a
        case equal to `t` (each case constant converted to `t`'s type), else the
        `default:` item's, else past the last item. A loop that runs once executes
        each item `i` with `k <= i` in order (falling through) and leaves by
        `break`, which `break` in the body also does. A `continue` in the body (not
        in a nested loop) belongs to the enclosing loop: it sets the switch's flag
        and breaks out, and the flag continues the enclosing loop after the switch."""
        if n.get("hasInit") or n.get("hasVar"):
            reject(f"switch statement with a declaration ({line_of(n)})")
        ctx = self.ctx
        cond = kid(n, 0)
        ct = ctx.ty(cond)
        if ct[0] != "int":
            raise RuntimeError(f"internal: switch on {ct} ({line_of(n)})")
        k = ct[1]
        items = switch_items(ctx.prog, n, k)
        tv = ctx.new_slot(None, ct)
        ki = ctx.new_slot(None, ("int", "i32"))
        fl = ctx.new_slot(None, ("bool",))
        self.targets.append(fl)
        try:
            codes = [self.stmt(st) for st, _, _ in items]
        finally:
            self.targets.pop()
        uses_flag = any(f"(.assign (.var {fl})" in c for c in codes)
        default = next((i for i, (_, _, d) in enumerate(items) if d), len(items))
        entry = lit_int("i32", default)
        for i in reversed(range(len(items))):
            for v in reversed(items[i][1]):
                entry = f"(.cond (.cmp .eq (.var {tv}) {lit_int(k, v)}) {lit_int('i32', i)} {entry})"
        run = [f"(.ite (.cmp .le (.var {ki}) {lit_int('i32', i)}) {c} .skip)" for i, c in enumerate(codes)]
        out = [f"(.decl {tv} {ctx.expr(cond).code})", f"(.decl {ki} {entry})"]
        if uses_flag:
            out.append(f"(.decl {fl} (.lit (.bool false)))")
        out.append(f"(.loop (.lit (.bool true)) (.block [{', '.join(run + ['.brk'])}]) .skip)")
        if uses_flag:
            out.append(f"(.ite (.var {fl}) {self.s_continue(n)} .skip)")
        return "(.block [" + ", ".join(out) + "])"

    def s_label(self, n):
        reject(f"case or default label not directly in a switch body's statement list ({line_of(n)})")

    def s_attributed(self, n):
        """`[[fallthrough]];` ([dcl.attr.fallthrough]): no effect. Any other
        attributed statement is rejected."""
        inner = [c for c in n.get("inner", []) if c]
        if [c.get("kind") for c in inner] != ["FallThroughAttr", "NullStmt"]:
            reject(f"attribute on a statement ({line_of(n)})")
        return ".skip"

    def wrap_ret(self, ret_expr: str | None) -> str:
        if not self.ctx.fn.has_mut_refs:
            return "(.ret none)" if ret_expr is None else f"(.ret (some {ret_expr}))"
        rv = "(.lit .unit)" if ret_expr is None else ret_expr
        outs = [rv] + [f"(.var {i})" for i in self.ctx.fn.mut_ref_indices]
        return f"(.ret (some (.mkRecord \"$out\" [{', '.join(outs)}])))"

    def s_return(self, n):
        inner = [c for c in n.get("inner", []) if c]
        if not inner:
            return self.wrap_ret(None)
        e = self.ctx.expr(inner[0])
        if self.ctx.fn.ret == ("void",):
            reject(f"return with a value in a void function ({line_of(n)})")
        return self.wrap_ret(e.code)

    def s_break(self, n):
        return ".brk"

    def s_continue(self, n):
        # In a switch body: the enclosing loop's continue, through the switch's
        # flag (`s_switch`).
        t = self.targets[-1] if self.targets else "loop"
        if t == "loop":
            return ".cont"
        return f"(.block [(.assign (.var {t}) (.lit (.bool true))), .brk])"

    def s_call(self, n):
        key, callee_fn = self.ctx.resolve_call(n)
        if callee_fn is not None and callee_fn.has_mut_refs:
            return self.emit_mut_ref_call(n, callee_fn)
        return f"(.eval {self.ctx.expr(n).code})"

    def s_opcall(self, n):
        """Implicit trivial copy/move assignment (`operator=`) of an aggregate struct."""
        callee = kid(n, 0)
        if not (callee.get("kind") == "ImplicitCastExpr" and callee.get("castKind") == "FunctionToPointerDecay"
                and kid(callee, 0).get("kind") == "DeclRefExpr"):
            reject(f"operator call ({line_of(n)})")
        ref = kid(callee, 0).get("referencedDecl", {})
        if ref.get("id") not in self.ctx.prog.implicit_assign_ids:
            reject(f"user-defined operator {ref.get('name', '')} ({line_of(n)})")
        p, _, t, ix, root, islots = place(self.ctx, kid(n, 1))
        rhs = kid(n, 2)
        mc = self.maybe_mut_ref_call(rhs)
        if mc is not None:
            call_node, callee_fn = mc
            if callee_fn.ret != t:
                reject(f"assignment type mismatch ({line_of(n)})")
            return self.emit_mut_ref_call(call_node, callee_fn, dest_place=(p, t, ix, root, islots))
        e = self.ctx.init(rhs, t)
        self.order(ix, e, n)
        return f"(.assign {p} {e.code})"

    def s_binary(self, n):
        if n.get("opcode") != "=":
            reject(f"expression statement without effect ({n.get('opcode')}, {line_of(n)})")
        p, _, t, ix, root, islots = place(self.ctx, kid(n, 0))
        rhs = kid(n, 1)
        mc = self.maybe_mut_ref_call(rhs)
        if mc is not None:
            call_node, callee_fn = mc
            if callee_fn.ret != t:
                reject(f"assignment type mismatch ({line_of(n)})")
            return self.emit_mut_ref_call(call_node, callee_fn, dest_place=(p, t, ix, root, islots))
        e = self.ctx.init(rhs, t)
        self.order(ix, e, n)
        return f"(.assign {p} {e.code})"

    def s_compound(self, n):
        op = n["opcode"]
        p, r, t, ix, _, _ = place(self.ctx, kid(n, 0))
        if t[0] != "int":
            reject(f"compound assignment {op} to a non-integer ({line_of(n)})")
        comp_t = parse_value_type(raw_type_str(n.get("computeLHSType", {})), self.ctx.prog.structs,
                                  f"compound assignment {op}, {line_of(n)}", ns=self.ctx.fn.ns)
        if comp_t[0] != "int":
            reject(f"compound assignment {op} at non-integer compute type ({line_of(n)})")
        e = self.ctx.expr(kid(n, 1))
        self.order(ix, e, n)
        lhs_val = r if comp_t == t else f"(.conv .{comp_t[1]} {r})"
        res = f"(.bin .{COMPOUND_OPS[op]} {lhs_val} {e.code})"
        if comp_t != t:
            res = f"(.conv .{t[1]} {res})"
        return f"(.assign {p} {res})"

    def s_unary(self, n):
        op = n.get("opcode")
        if op not in ("++", "--"):
            reject(f"expression statement without effect ({op}, {line_of(n)})")
        p, r, t, _, _, _ = place(self.ctx, kid(n, 0))
        if t[0] != "int":
            reject(f"{op} on a non-integer ({line_of(n)})")
        k = t[1]
        bop = "add" if op == "++" else "sub"
        if KIND_BITS[k] < 32:
            res = f"(.conv .{k} (.bin .{bop} (.conv .i32 {r}) (.lit (.int .i32 1))))"
        else:
            res = f"(.bin .{bop} {r} (.lit (.int .{k} 1)))"
        return f"(.assign {p} {res})"

    def s_paren(self, n):
        return self.stmt(kid(n, 0))

    def order(self, indexed: bool, e: Ex, n: dict) -> None:
        if indexed and e.call:
            reject(f"unsequenced call and operation that may fail (assignment to an element, {line_of(n)}): "
                   "the evaluation order is unspecified")


def switch_items(prog: Program, n: dict, k: str) -> list[tuple[dict, list[int], bool]]:
    """The statements of a switch body as (statement, its case values, whether it
    is labelled `default:`): the body's top-level statements, each with the chain
    of labels directly before it. A label anywhere else (inside a nested block,
    `if` or loop: a jump into it) is rejected, as is a declaration at the top
    level of the body followed by a label (clang rejects a jump past an
    initialization). Each case constant is clang's evaluation of a converted
    constant expression (checked against `const_int`), converted to the promoted
    condition's kind `k`; duplicates do not compile."""
    body = kid(n, 1)
    stmts = body.get("inner", []) if body.get("kind") == "CompoundStmt" else [body]
    items = []
    for s0 in stmts:
        vals, dflt, st = [], False, s0
        while st.get("kind") in ("CaseStmt", "DefaultStmt"):
            if st["kind"] == "DefaultStmt":
                dflt = True
                st = kid(st, 0)
                continue
            if st.get("caseStmtIsGNURange") or len([c for c in st.get("inner", []) if c]) != 2:
                reject(f"case range ({line_of(st)})")
            vals.append(case_value(prog, kid(st, 0), k))
            st = kid(st, 1)
        items.append((st, vals, dflt))
    seen = [v for _, vs, _ in items for v in vs]
    if len(set(seen)) != len(seen) or sum(d for _, _, d in items) > 1:
        raise RuntimeError(f"internal: duplicate case labels ({line_of(n)})")
    labelled = [i for i, (_, vs, d) in enumerate(items) if vs or d]
    for i, (st, _, _) in enumerate(items):
        if st.get("kind") == "DeclStmt" and labelled and i < labelled[-1]:
            reject(f"declaration jumped over by a case label ({line_of(st)}): declare it in a block")
    stack = [st for st, _, _ in items]
    while stack:
        x = stack.pop()
        if not isinstance(x, dict) or x.get("kind") == "SwitchStmt":
            continue
        if x.get("kind") in ("CaseStmt", "DefaultStmt"):
            reject(f"case or default label not directly in a switch body's statement list ({line_of(x)})")
        stack.extend(c for c in x.get("inner", []) if c)
    return items


def case_value(prog: Program, x: dict, k: str) -> int:
    """A case constant converted to the condition's kind `k`."""
    if x.get("kind") == "ImplicitCastExpr":
        if x.get("castKind") != "IntegralCast":
            raise RuntimeError(f"internal: case constant {x.get('castKind')} ({line_of(x)})")
        x = kid(x, 0)
    if x.get("kind") != "ConstantExpr":
        raise RuntimeError(f"internal: case constant {x.get('kind')} ({line_of(x)})")
    _, z = const_int(prog, kid(x, 0))
    if "value" in x and const_text(x["value"]) != z:
        raise RuntimeError(f"internal: case constant folded to {z}, clang says {x['value']} ({line_of(x)})")
    return wrap(k, z)


def mentions(n, decl_id: str) -> bool:
    stack = [n]
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            if x.get("kind") == "DeclRefExpr" and x.get("referencedDecl", {}).get("id") == decl_id:
                return True
            stack.extend(v for v in x.values() if isinstance(v, (dict, list)))
        elif isinstance(x, list):
            stack.extend(x)
    return False


EXPR_RULES = {
    "ParenExpr": FnCtx.e_paren,
    "IntegerLiteral": FnCtx.e_int,
    "CXXBoolLiteralExpr": FnCtx.e_bool,
    "DeclRefExpr": FnCtx.e_ref,
    "ImplicitCastExpr": FnCtx.e_cast,
    "CStyleCastExpr": FnCtx.e_cast,
    "CXXStaticCastExpr": FnCtx.e_cast,
    "UnaryOperator": FnCtx.e_unary,
    "BinaryOperator": FnCtx.e_binary,
    "CompoundAssignOperator": FnCtx.e_compound,
    "ConditionalOperator": FnCtx.e_cond,
    "MemberExpr": FnCtx.e_member,
    "ArraySubscriptExpr": FnCtx.e_subscript,
    "CallExpr": FnCtx.e_call,
    "InitListExpr": FnCtx.e_init_list,
    "ImplicitValueInitExpr": FnCtx.e_value_init,
    "CXXConstructExpr": FnCtx.e_construct,
    "CXXOperatorCallExpr": FnCtx.e_opcall,
    "CharacterLiteral": FnCtx.e_char,
    "ConstantExpr": FnCtx.e_constant,
    "SubstNonTypeTemplateParmExpr": FnCtx.e_subst,
    "CXXDefaultArgExpr": FnCtx.e_default_arg,
}
STMT_RULES = {
    "CompoundStmt": Stmts.s_block,
    "NullStmt": Stmts.s_null,
    "DeclStmt": Stmts.s_decl,
    "IfStmt": Stmts.s_if,
    "WhileStmt": Stmts.s_while,
    "DoStmt": Stmts.s_do,
    "ForStmt": Stmts.s_for,
    "ReturnStmt": Stmts.s_return,
    "BreakStmt": Stmts.s_break,
    "ContinueStmt": Stmts.s_continue,
    "CallExpr": Stmts.s_call,
    "BinaryOperator": Stmts.s_binary,
    "CompoundAssignOperator": Stmts.s_compound,
    "UnaryOperator": Stmts.s_unary,
    "ParenExpr": Stmts.s_paren,
    "CXXOperatorCallExpr": Stmts.s_opcall,
    "SwitchStmt": Stmts.s_switch,
    "CaseStmt": Stmts.s_label,
    "DefaultStmt": Stmts.s_label,
    "AttributedStmt": Stmts.s_attributed,
    "CXXForRangeStmt": Stmts.s_for_range,
}
# The node kinds the translator dispatches on: exactly kinds.STMT_HANDLED
# (features_test.py checks it).
DISPATCHED = set(EXPR_RULES) | set(STMT_RULES)


# --- bounds ----------------------------------------------------------------------------


def frame_weight(prog: Program, f: Func) -> int:
    params = sum(sizeof(t, prog.structs) for _, _, _, t in f.params)
    ret = sizeof(f.ret, prog.structs)
    return FRAME_FACTOR * (f.frame + params + ret) + 64 * (f.nlocals + len(f.params) + len(f.calls)) + FRAME_BASE


def check_calls(prog: Program) -> None:
    memo: dict[str, tuple[int, int]] = {}
    state: dict[str, int] = {}
    for root in prog.order:
        stack = [(root, 0)]
        while stack:
            f, i = stack.pop()
            if i == 0:
                if state.get(f) == 2:
                    continue
                state[f] = 1
            callees = sorted(prog.funcs_by_key[f].calls)
            if i < len(callees):
                stack.append((f, i + 1))
                g = callees[i]
                if state.get(g) == 1:
                    reject(f"recursion ({f} calls {g})")
                if state.get(g) != 2:
                    stack.append((g, 0))
                continue
            depth = 1 + max((memo[g][0] for g in callees), default=0)
            weight = frame_weight(prog, prog.funcs_by_key[f]) + max((memo[g][1] for g in callees), default=0)
            if depth > MAX_CALL_DEPTH:
                reject(f"call chain deeper than {MAX_CALL_DEPTH} (from {f})")
            if weight > STACK_BUDGET:
                reject(f"call chain stack weight {weight} over {STACK_BUDGET} bytes (from {f})")
            memo[f] = (depth, weight)
            state[f] = 2


# --- the translation -------------------------------------------------------------------


def translate(src: str, module: str | None) -> tuple[str, dict]:
    text = open(src, encoding="utf-8", errors="surrogateescape", newline="").read()
    macros = raw_gate(text)
    toolchain.check()
    r = tool(toolchain.syntax_check, src)
    if r.returncode != 0:
        errs = [ln for ln in r.stderr.splitlines() if ": error: " in ln]
        reject(f"does not compile: {(errs[0].split(': error: ', 1)[1] if errs else r.stderr.strip()[-200:])}")
    r = tool(toolchain.ast_json, src)
    if r.returncode != 0:
        raise RuntimeError(f"clang++ -ast-dump failed after a clean compile: {r.stderr[-500:]}")
    tu = json.loads(r.stdout)
    load_inventory()
    annotate_files(tu)
    prog = Program(text, src)
    own = [n for n in tu.get("inner", []) if not n.get("isImplicit") and loc_file(n) == src]
    if not own:
        reject("no declarations")
    collect(prog, tu)
    nodes = 0
    for n in own:
        nodes += check_tree(n)
        if nodes > MAX_NODES:
            reject(f"program over {MAX_NODES} AST nodes")
    if not prog.funcs_by_key:
        reject("no function definitions")
    lean_funcs = []
    for key in prog.order:
        f = prog.funcs_by_key[key]
        ctx = FnCtx(prog, f)
        st = Stmts(ctx)
        body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
        code = st.stmt(body)
        if f.ret != ("void",):
            code = f"(.block [{code}, .fallOffEnd])"
        elif f.has_mut_refs:
            code = f"(.block [{code}, {st.wrap_ret(None)}])"
        params = "[" + ", ".join(str(i) for i in range(len(f.params))) + "]"
        lean_funcs.append(f"  {{ name := {lean_module.lean_str(key)}, params := {params},\n    body := {code} }}")
    check_calls(prog)
    # Only functions without non-const ref parameters can be direct case entry points.
    sigs = {
        "macros": macros,
        "enums": {k: [v["lo"], v["hi"]] for k, v in ENUMS.items() if not k.startswith("$")},
        "structs": {k: [[fn, t] for fn, t in v] for k, v in prog.structs.items()},
        "funcs": {
            key: {
                "qname": prog.funcs_by_key[key].qname + prog.funcs_by_key[key].cxx_targs,
                "params": [t for _, _, _, t in prog.funcs_by_key[key].params],
                "ret": prog.funcs_by_key[key].ret,
                "has_mut_refs": prog.funcs_by_key[key].has_mut_refs,
            }
            for key in prog.order
        },
    }
    if module is None:
        return "", sigs
    out = lean_module.render(module, os.path.basename(src), "cpp2lhl.py", lean_funcs,
                             imports="Cpp.Semantics.Run", opens="Cxx Cpp")
    tail = f"end {module}"
    assert out.endswith(tail)
    structs = "[" + ", ".join(
        f"({lean_module.lean_str(k)}, [{', '.join(lean_cppty(t) for _, t in v)}])"
        for k, v in prog.structs.items()
    ) + "]"
    fsigs = "[" + ", ".join(
        f"({lean_module.lean_str(k)}, ([{', '.join(lean_cppty(t) for _, _, _, t in f.params)}], "
        f"{lean_cppty(f.ret)}))"
        for k, f in ((k, prog.funcs_by_key[k]) for k in prog.order if not prog.funcs_by_key[k].has_mut_refs)
    ) + "]"
    extra = (
        "/-- The structs (field types in order) and the signatures, for `Cpp.runCase`. -/\n"
        f"def structs : List (String × List CppTy) := {structs}\n"
        f"def sigs : List (String × List CppTy × CppTy) := {fsigs}\n"
    )
    out = out[: -len(tail)] + extra + tail
    gdefs = "".join(f"/-- The constant `{g[0]}`. -/\ndef {g[2]} : Val := {g[3]}\n" for g in prog.globals.values())
    out = out.replace("open Cxx Cpp\n", "open Cxx Cpp\nset_option maxRecDepth 100000\n" + gdefs, 1)
    return out, sigs


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--module")
    ap.add_argument("--sigs", action="store_true")
    a = ap.parse_args()
    sys.setrecursionlimit(20000)
    if not a.sigs and not a.module:
        ap.error("--module or --sigs")
    try:
        out, sigs = translate(a.src, None if a.sigs else a.module)
    except Reject as e:
        print(f"REJECT {e}", file=sys.stderr)
        sys.exit(3)
    except toolchain.ToolchainError as e:
        print(f"ERROR toolchain not the pin: {e}", file=sys.stderr)
        sys.exit(1)
    if a.sigs:
        print(json.dumps(sigs))
    else:
        sys.stdout.write(out + "\n")


if __name__ == "__main__":
    main()
