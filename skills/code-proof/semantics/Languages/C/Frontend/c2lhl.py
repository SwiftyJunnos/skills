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

"""Translate a C file's functions into the core syntax (`Core/Syntax.lean`,
namespace `Cxx`), run by the core interpreter with the C library
(`Languages/C/Lib/Std.lean`, `Languages/C/Semantics/Run.lean`).

    c2lhl.py --src FILE.c --module NS > out.lean     exit 0 a translation, 3 a rejection
    c2lhl.py --src FILE.c --sigs                     the macros, structs and signatures as JSON (for the oracle)

Compile first: the pinned clang (`oracle.toml`, `toolchain.py`) checks the file
with the pinned flags plus the rejection-only `frontend_flags`; any error is a
rejection. A raw-text gate runs before it (below). Then clang's JSON AST is
read; every node kind, cast kind and operator is looked up in `kinds.py` (the
classification of the pinned clang's whole AST, `FEATURES.md`); a rejected
kind, or a handled kind outside the shapes below, is `REJECT <reason>` on
stderr and exit 3 (fail-closed). A failure of the frontend itself is a Python
error (exit 1), never 3; a compiler that is not the pin is exit 1 too.

The slice (anything else is rejected):

- raw text: ASCII, at most `MAX_BYTES`; preprocessing only `#include` of
  `<stdbool.h>`, `<stdlib.h>`, `<limits.h>`, `<stdint.h>`, `<stddef.h>` and
  object-like `#define NAME ...`
  (no string or character literals anywhere, no trigraphs, no digraph `%:`,
  no line splices, no control characters but tab and newline, no comment on
  a directive's line); the macro names go to the oracle harness (`--sigs`);
- top level: struct definitions (named, complete, fields of slice types;
  bit-fields of `signed int` and `unsigned int`, width 1..32, wrapped on
  every store: `bitfield`), functions with prototypes (`static` allowed, `inline` only
  with `static`, no variadics), every declared function defined; typedefs of integer types,
  `_Bool` and structs (`typedef`; an anonymous struct identified by its
  typedef name, `record`, `STRUCT_PENDING`); enumerations, their constants `int`
  constants and their types their compatible integer types (`enum_decl`);
  `static const` objects with constant initializers (`static_const`,
  `const_int`; an unsigned literal there may convert to a signed type,
  `literal_narrowing`), read as their values; mutable globals threaded as
  state (`mutable_global`, `global_uses`); no `extern` objects; unions of
  integer, integer-array and integer-struct members (padding allowed; a
  struct member used as a whole: `union_whole`) as their
  object representation (`union_decl`, `union_access`, README "Unions";
  also anonymous at block scope, `block_anon_unions`);
- types: the integer types (`INT_KINDS`: `signed char` to `__int128` and the
  unsigned forms, core kinds `i8`..`u128`; plain `char` is `i8`, signed by
  the pinned `-fsigned-char`), the
  admitted typedef names (`STD_TYPEDEFS` and the program's), `_Bool`/`bool`,
  `struct T`, and constant-length arrays of these (1..`MAX_ARRAY_LEN`
  elements) as locals, struct fields and `static const` objects
  (multidimensional ones, each dimension so bounded, only as `static
  const` objects and mutable file-scope objects: `parse_type` `allow_multi`); no type over
  `MAX_TYPE_BYTES` or nested deeper than `MAX_TYPE_DEPTH`, at most
  `MAX_STRUCTS` structs; `const` only on locals, `static const` objects
  and the pointee of a pointer parameter; no other qualifiers, no other
  pointers (but a struct field of an object pointer type that no function
  uses: `unused_pointer_field`); `double` (IEEE binary64, `Lib/F64.lean`) as scalar locals,
  parameters and out-parameters, with `+ - * /`, the comparisons, `?:`, the integer<->double
  conversions (out of range: undefined), literals of type `double`, and `fabs`/`floor` of
  `<math.h>` (`MATH_FUNCS`); no other floating type, no `double` arrays, struct fields or
  case signatures;
- pointers (README, "Out-parameters"): only parameters `T *p` (an
  out-parameter, copy-in/copy-out) and `const T *p` (an in-parameter, by
  value), `T` an integer type, `_Bool` or a struct, used only as `*p`,
  `p->m` and passed on to a pointer parameter (`check_pointers`); a
  `const T *p` cast to `T *` and written through is an out-parameter
  (`cast_away`, `const_callers`: never given a const object); `&D` only
  as an argument for one, `D` a variable or parameter or `.` fields of one,
  or `*q`/`q->m`; a function with out-parameters returns the record `$out`
  of its result and their final values, and a call of it runs before the
  rest of its statement (`FnCtx.out_call`), never in a loop condition or a
  conditional operand, with no out-argument's object named elsewhere in the
  statement (but two out-arguments may be disjoint fields of one object,
  `&v.a` / `&p->b`: `field_path`); a null argument only for an out-parameter its callee guards
  with `if (!p) p = &d;` or writes only as `if (p) *p = e;` (a "present"
  flag, `Func.tw`) (`find_guards`, `pointee_written`);
- statements: blocks, block-scope `static const` objects (as file-scope
  ones, `block_static_consts`), local declarations (each with an initializer that does not
  mention the variable itself, or a scalar without one assigned before every
  read on every path: `check_assigned`), `if`/`else`, `while`, `do`-`while`, `for`,
  `switch` with `case`/`default` labels on the body's top-level statements
  (`Stmts.s_switch`, `switch_items`), `goto` to a label directly in a block
  enclosing the goto, never past a declaration (`check_gotos`,
  `Stmts.goto_block`),
  `break`, `continue`, `return`, `;`, and as expression statements only:
  `(void)e` (`e` evaluated and discarded, `Stmts.s_void_cast`), `a, b`
  (each operand a statement or a discarded expression, `Stmts.s_binary`),
  calls, `=`, compound assignment (not to a `_Bool`; computed at clang's
  `computeLHSType`, converted back; also inside an expression, hoisted:
  `FnCtx.e_compound`), `++`/`--` (not on a `_Bool`; at the
  promoted type); a place is a variable, a field or an array element whose
  index expressions call no function;
- expressions: integer literals (checked on the raw token), variables, fields
  (`.`), indexing a declared array (`a[i]`, never through a pointer), calls of
  the file's functions, of `abort()` and of the builtins `__builtin_clz*`,
  `__builtin_ctz*` (`BUILTINS`) and `__builtin_{add,sub,mul}_overflow` (`builtin_overflow`), `+ - * / % << >>` (`<<` is C17's,
  `c::shl`) and unary `- + ~`, `& | ^`, comparisons, `! && ||`, `?:`, `,`
  (`FnCtx.e_comma`), casts
  between integer types and to `_Bool`, `sizeof` of a slice type or of an
  expression without side effects (`sizeof_value`, a `size_t` constant), and
  the initializer lists of arrays and structs (omitted elements are zero); every promotion and usual
  arithmetic conversion is an explicit cast in clang's AST, emitted as
  `conv`;
- C's int/Boolean model: comparisons, `!`, `&&`, `||` yield the core's `bool`,
  converted with `conv .i32` wherever C uses them as `int`; an `int` condition
  is `toBool`; `_Bool` stores take `toBool`, `_Bool` reads in arithmetic `conv .i32`
  (clang's explicit IntegralCast / IntegralToBoolean nodes);
- evaluation order (C17 6.5p2, 6.5.2.2p10, 6.7.9p23): side effects other than
  calls exist only at statement level, and calls can only end abruptly
  (`abort`, undefined behaviour, no return), so an unsequenced set of operands
  is rejected when one of them calls a function and another may end abruptly
  (calls, `+ - * / % << >>`, negation, indexing): the outcome would depend on the order;
- bounds: no recursion; call chains at most `MAX_CALL_DEPTH` deep and of frame
  weight at most `STACK_BUDGET` (`frame_weight`); at most `MAX_FUNCS`
  functions, `MAX_LOCALS` locals a function, AST depth `MAX_DEPTH`, lists of
  `MAX_LIST`, `MAX_NODES` nodes;
- names: ASCII identifiers; no `main`, no `lhl_` prefix (the oracle harness),
  no identifier the C library reserves (C17 7.1.3: `__x` and `_X` in every
  scope, any other leading underscore at file scope only; the names the
  standard headers declare, the future library directions of 7.31); in a
  program marked `// lhl-implementation`, its own functions, tags, typedefs
  and fields may have reserved names unless they clash with the pinned
  toolchain (`check_name`, `own`).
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

INT_MIN, INT_MAX = -2 ** 31, 2 ** 31 - 1
MAX_BYTES = 200_000
# Arrays: the core's `seq` is a list, so indexing is linear in the length; 4096
# elements keep a full sweep of the largest array well inside the fuel and time
# of a case (README, "Limits").
MAX_ARRAY_LEN = 4096
# No object larger than 64 KiB (sizeof, the target's layout: int 4, _Bool 1,
# struct fields aligned).
MAX_TYPE_BYTES = 65536
# Type nesting (`type_depth`: `int`/`_Bool` 1, an array or struct one more than
# its element or deepest field) and the number of structs. The case runner
# converts arguments with fuel `C.typeFuel` (Semantics/Run.lean), which must be
# at least the depth (features_test.py checks MAX_TYPE_DEPTH <= typeFuel); the
# pinned clang's initializer checker crashes far above 64 (README, "Types").
MAX_TYPE_DEPTH = 64
MAX_STRUCTS = 200
MAX_CALL_DEPTH = 64
# The stack a call chain may use, by `frame_weight` (an over-estimate of a
# sanitized -O0 frame: 4x the bytes of its parameters, locals, result and the
# temporaries of its calls, plus 512), against the oracle's 8 MiB stack
# (oracle.toml stack_bytes): a quarter of it.
STACK_BUDGET = 2 * 1024 * 1024
FRAME_FACTOR = 4
FRAME_BASE = 512
MAX_FUNCS = 200
MAX_GLOBALS = 200
MAX_LOCALS = 256
MAX_DEPTH = 200
MAX_LIST = 4000
# Passes of the definite assignment analysis over a body with gotos (`flow`):
# the goto states only shrink, each pass removing at least one key from one
# label's state, so a body within the other bounds converges far below this.
MAX_GOTO_PASSES = 100_000
# The pending jump of a `break` / `continue` leaving a goto block (`Stmts.goto_block`).
PENDING_BREAK, PENDING_CONTINUE = -2, -3
MAX_NODES = 100_000
INCLUDES = {"stdbool.h", "stdlib.h", "limits.h", "stdint.h", "stddef.h", "errno.h", "math.h", "ctype.h"}
# The <ctype.h> classification functions the slice admits (C locale, the
# locale at program startup, C17 7.11.1.1p4; README "ctype"), and the bit
# each one tests in glibc's table (`_ISdigit`, `_ISspace`).
CTYPE_FNS = {"isdigit": "c::isdigit", "isspace": "c::isspace"}
CHAR_ESCAPES = {"n": 10, "t": 9, "v": 11, "b": 8, "r": 13, "f": 12, "a": 7, "0": 0, "\\": 92, "'": 39, '"': 34, "?": 63}
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
# C17 7.31 future library directions of the headers in the oracle's translation
# unit (<stdlib.h>, <stdio.h>, <string.h> and the admitted ones; <ctype.h>'s
# is*/to* are not included), and a few more, plus 7.1.3's leading underscore.
FUTURE = re.compile(r"^(_|(str|mem|wcs|atomic_|memory_|cnd_|mtx_|thrd_|tss_)[a-z]|E[0-9A-Z]|"
                    r"SIG_?[A-Z]|LC_[A-Z]|PRI[a-zX]|SCN[a-zX]|u?int\w*_t$|FE_[A-Z]|TIME_[A-Z])")
RESERVED = {"main"}
KEYWORDS = {"auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else", "enum",
            "extern", "float", "for", "goto", "if", "inline", "int", "long", "register", "restrict", "return",
            "short", "signed", "sizeof", "static", "struct", "switch", "typedef", "union", "unsigned", "void",
            "volatile", "while", "_Alignas", "_Alignof", "_Atomic", "_Bool", "_Complex", "_Generic",
            "_Imaginary", "_Noreturn", "_Static_assert", "_Thread_local", "defined"}
# Macro names the harness or the admitted headers rely on.
MACRO_RESERVED = KEYWORDS | {"bool", "true", "false", "NULL", "EXIT_SUCCESS", "EXIT_FAILURE", "RAND_MAX",
                             "MB_CUR_MAX", "CHAR_BIT", "INT_MAX", "INT_MIN", "assert", "errno"}


# The <math.h> functions of the slice (`c::f64::…`, Lib/F64.lean).
MATH_FUNCS = {"fabs", "floor"}


class Reject(Exception):
    pass


def reject(msg: str):
    raise Reject(msg)


# --- the raw text -----------------------------------------------------------------


def raw_gate(text: str) -> list[str]:
    """ASCII, size, the preprocessor subset, no literals the AST might not show.
    Returns the names of the program's macros, in order: the oracle harness
    `#undef`s exactly these (`--sigs` passes them on), so the frontend and the
    harness share one notion of a directive. A comment on a directive's line
    (inside it, before it or after it) is rejected, so that notion is also
    clang's, whatever it makes of a comment there."""
    if len(text.encode("utf-8", "surrogatepass")) > MAX_BYTES:
        reject(f"program size over {MAX_BYTES} bytes")
    if not text.isascii():
        reject("non-ASCII source text")
    # Lines are split at "\n" only: clang also ends a line at a lone "\r".
    m = re.search(r"[^\t\n\x20-\x7e]", text)
    if m:
        reject(f"control character {m.group()!r} in the source text")
    if "??" in text:
        reject("trigraph")
    if "%:" in text:
        reject("digraph directive")
    if "\\\n" in text or "\\\r" in text:
        reject("line splice")
    # Lex comments away exactly (no string or character literals exist: a quote
    # anywhere is a rejection, so a comment marker cannot hide in one).
    out, i, n = [], 0, len(text)
    commented: set[int] = set()   # the lines a comment touches (0-based)
    line_no = 0
    while i < n:
        c = text[i]
        if c == '"':
            reject("string literals")
        if c == "'":
            # A character constant (C17 6.4.4.4) of one plain character or a
            # simple escape (`CHAR_ESCAPES`); prefixed (L'x', u'x', U'x', u8'x'),
            # multi-character, octal, hex and other escapes are rejected.
            m = re.match(r"'([^'\\]|\\[ntvbrfa0\\'\"?])'", text[i:])
            if not m:
                reject("character constant other than one plain character or a simple escape")
            if i > 0 and (text[i - 1].isalnum() or text[i - 1] == "_"):
                reject("prefixed character constant")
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
    macros: list[str] = []
    for no, line in enumerate("".join(out).split("\n")):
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
                if m.group(1) in MACRO_RESERVED or re.fullmatch(r"(INT|UINT|LONG|ULONG|LLONG|ULLONG|SHRT|USHRT|"
                                                               r"SCHAR|UCHAR|CHAR|MB_LEN)_(MAX|MIN)", m.group(1)):
                    reject(f"macro redefining {m.group(1)}")
                check_name(m.group(1), "macro")
                macros.append(m.group(1))
                continue
        reject(f"preprocessor directive {s.split()[0] if s.split() else '#'}")
    return macros


def check_name(name: str, what: str, file_scope: bool = True, own: bool = False) -> None:
    """Names: ASCII identifiers, not the oracle harness's (`main`, `lhl_*`),
    none C17 7.1.3 reserves: `__x` and `_X` (an underscore and an uppercase
    letter) in every scope; any other leading underscore (`_x`, `_0`, `_`)
    at file scope only (functions, objects, typedefs, struct tags, macros;
    block-scope variables, parameters and fields may use it); at file scope
    also none the standard headers declare or 7.31 reserves.

    With `own` (a function, a struct or enum tag, a typedef or a field the
    program declares itself) in a program that declares itself part of a C
    implementation (a line `// lhl-implementation`, `IMPLEMENTATION`), a name
    with a reserved leading underscore is admitted: such a program (a C
    library, or a library written like one) declares its own `struct _span`,
    `__to_secs`, `__gmtoff` field, and the reservation of 7.1.3 is for
    the implementation. Without the line the reservation holds as for any
    user program. 7.1.3 makes a program's behaviour
    undefined only through a clash with the implementation, so the name is
    rejected where it would clash with the pinned toolchain: a keyword or
    builtin of the compiler (`reserved_probe`), a macro of the headers or the
    compiler, a name the standard headers declare at file scope, for a
    function a symbol that the startup objects, C library, libgcc or
    sanitizer runtimes of any oracle build define or reference
    (`link_symbols`: `_init`, `__gmon_start__`, `__cxa_atexit`), and (except
    for a field, whose name lives in its struct alone) any identifier token
    of the preprocessed standard headers (`library_tokens`: a typedef named
    like a parameter of a header's prototype would change how the oracle
    harness's `#include`s after the program parse). Each
    admitted one is recorded (`OWN_RESERVED`) and listed in the translation's
    header comment."""
    if not IDENT.fullmatch(name):
        reject(f"{what} name {name!r}")
    if name in RESERVED or name.startswith("lhl_"):
        reject(f"reserved name {name} (the oracle harness)")
    under = bool(re.match(r"_[A-Z_]", name) or (file_scope and name.startswith("_")))
    if under and own and IMPLEMENTATION[0]:
        if name in library_names(macros=True):
            reject(f"reserved name {name} (a macro of the C library or the compiler)")
        if name in library_names() or (what != "field" and name in library_tokens()):
            reject(f"reserved name {name} (used by the C library headers)")
        if name in reserved_probe():
            reject(f"reserved name {name} (a keyword or builtin of the compiler)")
        if what == "function" and name in link_symbols():
            reject(f"reserved name {name} (a symbol of the pinned toolchain's link)")
        OWN_RESERVED.setdefault(name, what)
        return
    if under:
        reject(f"reserved name {name} (C library)")
    if own and IMPLEMENTATION[0] and what in ("struct", "enum") and not FUTURE.match(name) \
            and name in library_names() and name not in library_names(macros=True):
        # A tag a header outside the oracle's translation unit declares
        # (`struct tm` of <time.h>), defined by a C library itself: no
        # clash with the pinned toolchain unless a header of that unit
        # (the admitted ones and the harness's, `HARNESS_HEADERS`) names it.
        if name in library_tokens(HARNESS_HEADERS):
            reject(f"reserved name {name} (a tag named by a header the oracle's translation unit includes)")
        OWN_RESERVED.setdefault(name, what)
        return
    if file_scope and (FUTURE.match(name) or name in library_names()):
        reject(f"reserved name {name} (C library)")
    if file_scope and name in library_names(macros=True):
        reject(f"reserved name {name} (a macro of the C library)")


# The program's own declarations with reserved names (`check_name`, `own`):
# name -> what it names. `PROBE_NAMES` are the reserved identifiers of the
# program's text, probed against the compiler once (`reserved_probe`).
OWN_RESERVED: dict[str, str] = {}
# Whether the program declares itself part of a C implementation.
IMPLEMENTATION = [False]
PROBE_NAMES: list[str] = []
_PROBED: set[str] | None = None


def reserved_probe() -> set[str]:
    """Those of `PROBE_NAMES` the pinned compiler treats as its own: a keyword
    (`__is_identifier` is false: `__int128`, `__func__`, `__attribute__`) or a
    builtin (`__has_builtin`: `__builtin_expect`, `__sync_synchronize`).
    Asked of the preprocessor of the pinned compiler, with the pinned flags."""
    global _PROBED
    if _PROBED is None:
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "probe.c")
            open(p, "w").write("".join(f"#if !__is_identifier({x}) || __has_builtin({x})\nlhl_clash {x}\n#endif\n"
                                       for x in PROBE_NAMES))
            r = tool(toolchain.run, [*toolchain.lang_flags(), "-E", "-P", p])
            if r.returncode != 0:
                raise RuntimeError(f"cannot probe reserved names: {r.stderr[-500:]}")
        _PROBED = set(re.findall(r"^lhl_clash (\w+)$", r.stdout, re.M))
    return _PROBED


_LINK: set[str] | None = None
# Symbols GNU ld defines itself, outside its linker script and every input file.
LD_SYMBOLS = {"_GLOBAL_OFFSET_TABLE_", "_DYNAMIC", "_PROCEDURE_LINKAGE_TABLE_", "__ehdr_start",
              "__GNU_EH_FRAME_HDR", "_TLS_MODULE_BASE_", "__executable_start", "__dso_handle"}
# glibc startup symbols that are local in libc: some builds keep them in the symbol table and
# some strip them (an Ubuntu 24.04 image does), so they are reserved
# whatever the host's libc lists.
LIBC_LOCAL_SYMBOLS = {"__libc_start_call_main"}


def link_symbols() -> set[str]:
    """Every symbol of the pinned toolchain's link, in each oracle build (the
    pin's `modes`: O0, O2, sanitized): defined or undefined in an input file
    of the link of a program that is only `main` (`ld -t`: the startup
    objects `Scrt1.o`, `crti.o`, `crtbeginS.o`, `crtendS.o`, `crtn.o`; libc,
    `libc_nonshared.a`, the dynamic linker, libgcc, libgcc_s, the sanitizer
    runtimes and the libraries they bring), as the pinned toolchain's
    `llvm-nm` lists them (static and dynamic symbol tables, versions
    dropped; local symbols too: glibc's `__libc_start_call_main` is local in
    one build and may not be in another), the names the linker's script
    defines (`ld --verbose`: `_end`, `__bss_start`) and those it defines
    itself (`LD_SYMBOLS`). An
    own function named so would interpose on them (the startup code calls
    `__gmon_start__`; the runtimes call `__cxa_atexit`) or not link."""
    global _LINK
    if _LINK is None:
        import tempfile
        nm = os.path.join(os.path.dirname(toolchain.clang()), "llvm-nm")
        if not os.path.exists(nm):
            raise RuntimeError(f"no llvm-nm next to the pinned compiler ({nm})")
        files: set[str] = set()
        syms = set(LD_SYMBOLS) | LIBC_LOCAL_SYMBOLS
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "main.c")
            open(p, "w").write("int main(void) { return 0; }\n")
            for mode in toolchain.PIN["modes"]:
                r = tool(toolchain.build_args, mode, [p], os.path.join(d, f"main-{mode}"),
                         ["-Wl,-t", "-Wl,--verbose"])
                if r.returncode != 0:
                    raise RuntimeError(f"cannot link a program ({mode}): {r.stderr[-500:]}")
                out = r.stdout + r.stderr
                script = out.split("=" * 50)
                if len(script) < 3:
                    raise RuntimeError(f"no linker script in the verbose link ({mode})")
                syms |= set(re.findall(r"PROVIDE(?:_HIDDEN)?\s*\(\s*(\w+)\s*=", script[1]))
                syms |= set(re.findall(r"(?:^|[;{\s])(\w+)\s*=[^=]", script[1]))
                for line in out.splitlines():
                    # A file, or an archive member `lib.a(member.o)` (newer ld).
                    m = re.fullmatch(r"(/\S+?)(?:\([^()]*\))?", line.strip())
                    f = m and m.group(1)
                    if f and os.path.isfile(f) and not f.startswith(d):
                        files.add(os.path.realpath(f))
        for f in sorted(files):
            head = open(f, "rb").read(8)
            if head.startswith(b"\x7fELF"):
                opts = [[], ["-D"]]
            elif head.startswith(b"!<arch>"):
                opts = [[]]
            else:
                continue   # a linker script (libc.so): its inputs are listed too
            for o in opts:
                r = subprocess.run([nm, *o, "-j", f], capture_output=True, text=True,
                                   env=toolchain.compile_env(), timeout=toolchain.TIMEOUT)
                syms |= {x.split("@")[0] for x in r.stdout.split()}
        if not {"__gmon_start__", "_init", "__libc_start_main", "__asan_init",
                "__ubsan_handle_add_overflow_abort"} <= syms:
            raise RuntimeError("the link's symbol set misses the startup symbols")
        _LINK = {x for x in syms if IDENT.fullmatch(x)}
    return _LINK


_LIB: set[str] | None = None
_MACROS: set[str] | None = None
_TOKENS: dict[tuple, set[str]] = {}


def library_tokens(headers: list[str] | None = None) -> set[str]:
    """Every identifier token of the pinned compiler's standard C headers
    (`HEADERS`, or `headers`), preprocessed with the pinned flags."""
    hs = tuple(headers or HEADERS)
    if hs not in _TOKENS:
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "lib.c")
            open(p, "w").write("".join(f"#include <{h}.h>\n" for h in hs))
            r = tool(toolchain.run, [*toolchain.lang_flags(), "-E", "-P", p])
            if r.returncode != 0:
                raise RuntimeError(f"cannot preprocess the standard headers: {r.stderr[-500:]}")
        _TOKENS[hs] = set(IDENT.findall(r.stdout))
    return _TOKENS[hs]


def library_names(macros: bool = False) -> set[str]:
    """Every identifier the pinned compiler's standard C headers declare at file
    scope (functions, objects, typedefs, tags): reserved by C17 7.1.3; with
    `macros`, every macro they (and the compiler) define, which no identifier
    of any scope may be (the oracle harness includes headers after the program)."""
    global _LIB, _MACROS
    if macros and _MACROS is None:
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "lib.c")
            open(p, "w").write("".join(f"#include <{h}.h>\n" for h in HEADERS))
            r = tool(toolchain.run, [*toolchain.lang_flags(), "-E", "-dM", p])
            if r.returncode != 0:
                raise RuntimeError(f"cannot read the standard headers' macros: {r.stderr[-500:]}")
        _MACROS = set(re.findall(r"^#define (\w+)", r.stdout, re.M))
    if macros:
        return _MACROS
    if _LIB is None:
        import tempfile
        hdrs = HEADERS
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "lib.c")
            open(p, "w").write("".join(f"#include <{h}.h>\n" for h in hdrs))
            r = tool(toolchain.ast_json, p)
            if r.returncode != 0:
                raise RuntimeError(f"cannot read the standard headers: {r.stderr[-500:]}")
            names = {n.get("name") for n in json.loads(r.stdout).get("inner", [])}
        _LIB = {x for x in names if x}
    return _LIB


# The headers of the oracle's translation unit: those a program may include
# (`INCLUDES`) and the harness's (`Conformance/oracle/hooks.py`).
HARNESS_HEADERS = sorted({h[:-2] for h in INCLUDES} | {"stdio", "stdlib", "string"})
_FIELD_MACROS: set[str] | None = None


def field_macro_clash(name: str) -> None:
    """A field name is in its struct's own name space (C17 6.2.3): no
    library function, object or type name clashes with it, so `exp`, `log`
    or `abs` are fine field names. Only a macro can (a field is named after
    the program's own includes, and in the oracle harness after its
    `<stdio.h>`, `<stdlib.h>`, `<string.h>`): a field may not be a macro of
    the standard headers (`errno`, `stdout`), except one that only
    `<tgmath.h>` defines (`exp`, `log`, `sqrt`: type-generic spellings of
    library functions). Neither the program (`INCLUDES`) nor the harness
    includes `<tgmath.h>`, so those macros cannot reach a field."""
    global _FIELD_MACROS
    if _FIELD_MACROS is None:
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "lib.c")
            open(p, "w").write("".join(f"#include <{h}.h>\n" for h in HEADERS if h != "tgmath"))
            r = tool(toolchain.run, [*toolchain.lang_flags(), "-E", "-dM", p])
            if r.returncode != 0:
                raise RuntimeError(f"cannot read the standard headers' macros: {r.stderr[-500:]}")
        _FIELD_MACROS = set(re.findall(r"^#define (\w+)", r.stdout, re.M))
        if "tgmath.h" in INCLUDES or not {"errno", "stdout"} <= _FIELD_MACROS or "exp" in _FIELD_MACROS:
            raise RuntimeError("internal: the field macro set")
    if name in _FIELD_MACROS:
        reject(f"reserved name {name} (a macro of the C library)")


HEADERS = ["assert", "complex", "ctype", "errno", "fenv", "float", "inttypes", "iso646", "limits", "locale",
           "math", "setjmp", "signal", "stdalign", "stdarg", "stdatomic", "stdbool", "stddef", "stdint", "stdio",
           "stdlib", "stdnoreturn", "string", "tgmath", "threads", "time", "uchar", "wchar", "wctype"]


def tool(fn, *args):
    """A run of the pinned compiler: a timeout is a rejection naming the tool."""
    try:
        return fn(*args)
    except subprocess.TimeoutExpired as e:
        reject(f"clang failed: no result within {e.timeout:g} s")


# --- types --------------------------------------------------------------------------
# A type is ("int",) (C's `int`), ("integer", k) (another integer type, of
# core kind `k`), ("bool",), ("struct", tag), ("array", elem, n) or ("void",).

# The integer types of the slice and their kinds on the pinned target (LP64,
# `-fsigned-char`: plain `char` is signed, the core's `i8`, as `signed char`;
# character and string literals stay outside the slice, `raw_gate`).
INT_KINDS = {"char": "i8", "signed char": "i8", "unsigned char": "u8", "short": "i16", "unsigned short": "u16",
             "int": "i32", "unsigned int": "u32", "long": "i64", "unsigned long": "u64",
             "long long": "i64", "unsigned long long": "u64", "__int128": "i128",
             "unsigned __int128": "u128"}
KIND_BITS = {"i8": 8, "u8": 8, "i16": 16, "u16": 16, "i32": 32, "u32": 32, "i64": 64, "u64": 64,
             "i128": 128, "u128": 128}


def kind_range(k: str) -> tuple[int, int]:
    b = KIND_BITS[k]
    return (-2 ** (b - 1), 2 ** (b - 1) - 1) if k[0] == "i" else (0, 2 ** b - 1)


def int_type(k: str):
    return ("int",) if k == "i32" else ("integer", k)


def kind_of(t) -> str | None:
    """The core integer kind of an integer type, else None."""
    if t == ("int",):
        return "i32"
    if t[0] == "integer":
        return t[1]
    return None


def promoted(k: str) -> str:
    """The integer promotion (C17 6.3.1.1p2): every kind narrower than `int`
    fits in `int` on the pinned target."""
    return "i32" if KIND_BITS[k] < 32 else k


INT_ALT = "|".join(re.escape(k) for k in sorted(INT_KINDS, key=len, reverse=True))
# The typedef names of the standard headers the slice admits (<stdint.h>'s
# exact-width types and pointer-sized and widest integer types, <stddef.h>'s size_t
# and ptrdiff_t) and the compiler's 128-bit names, by
# what they denote on the pinned target (`check_std_typedefs` compares this
# with the headers' own declarations).
STD_TYPEDEFS = {"int8_t": "signed char", "int16_t": "short", "int32_t": "int", "int64_t": "long",
                "uint8_t": "unsigned char", "uint16_t": "unsigned short", "uint32_t": "unsigned int",
                "uint64_t": "unsigned long", "size_t": "unsigned long", "__int128_t": "__int128",
                "__uint128_t": "unsigned __int128",
                # <stddef.h>'s ptrdiff_t and <stdint.h>'s intptr_t, uintptr_t,
                # intmax_t, uintmax_t: integer types of the pinned target (LP64),
                # used as integers (no pointer conversions are in the slice).
                "ptrdiff_t": "long", "intptr_t": "long", "uintptr_t": "unsigned long",
                "intmax_t": "long", "uintmax_t": "unsigned long"}
# <stdint.h>'s minimum-width and fastest minimum-width types (C17
# 7.20.1.2-3): which type each is is implementation-defined; glibc's x86-64
# choice, checked against the headers (`std_typedefs`): least-N is the
# exact-width type, fast-8 is signed/unsigned char, fast-16/32/64 are long.
STD_TYPEDEFS.update({
    "int_least8_t": "signed char", "int_least16_t": "short", "int_least32_t": "int",
    "int_least64_t": "long", "uint_least8_t": "unsigned char", "uint_least16_t": "unsigned short",
    "uint_least32_t": "unsigned int", "uint_least64_t": "unsigned long",
    "int_fast8_t": "signed char", "int_fast16_t": "long", "int_fast32_t": "long", "int_fast64_t": "long",
    "uint_fast8_t": "unsigned char", "uint_fast16_t": "unsigned long", "uint_fast32_t": "unsigned long",
    "uint_fast64_t": "unsigned long"})
# The typedef names in scope: the admitted standard ones and the program's own
# (file scope only), each to the type it denotes (an integer type, `_Bool` or
# a struct, never an array or a qualified type); and every typedef name the
# translation unit declares (a name outside TYPEDEFS is rejected where a type
# uses it).
TYPEDEFS: dict[str, str] = {}
ALL_TYPEDEFS: set[str] = set()
# Enumerations (`enum_decl`): the spellings of each enum type in clang's type
# strings (`enum tag`; an anonymous enum named by a typedef, `enum T` and
# `T`) to its compatible integer type; the enum decl ids to the same; the
# enumeration constants' decl ids to their values; the program's typedef
# names of enum types.
ENUM_TYPES: dict[str, str] = {}
ENUM_IDS: dict[str, str] = {}
ENUM_CONSTS: dict[str, int] = {}
ENUM_TYPEDEFS: set[str] = set()
# Unions (`union_decl`): key -> {"size", "align", "members": {name: member}}
# with member ("int", k) | ("array", k, n) | ("struct", {field: (k, off)}, size);
# the spellings `union X` -> key; anonymous unions waiting for their typedef,
# by decl id.
UNIONS: dict[str, dict] = {}
UNION_PENDING: dict[str, dict] = {}
# The constants' values of each enum type, by spelling (`switch_items`).
ENUM_VALS: dict[str, list[int]] = {}


def desugar(qt: str, where: str) -> str:
    """`qt` with its typedef names replaced by what they denote. Leading
    qualifiers are kept (`parse_type` rejects all but `const`), so a
    `volatile` on a typedef name is desugared like a `const` one."""
    for _ in range(MAX_TYPE_DEPTH):
        m = re.fullmatch(r"((?:(?:const|volatile|restrict|_Atomic) )*)((?:enum )?[A-Za-z_][A-Za-z0-9_]*)(.*)", qt)
        if m and m.group(2) in ENUM_TYPES:
            # An enum type: its compatible integer type (`enum_decl`).
            qt = m.group(1) + ENUM_TYPES[m.group(2)] + m.group(3)
            continue
        m = re.fullmatch(r"((?:(?:const|volatile|restrict|_Atomic) )*)([A-Za-z_][A-Za-z0-9_]*)(.*)", qt)
        if not m or m.group(2) in KEYWORDS or m.group(2) in ("__int128",):
            return qt
        name = m.group(2)
        if name not in TYPEDEFS:
            if name in ALL_TYPEDEFS:
                reject(f"typedef name {name} outside the slice ({where})")
            return qt
        qt = m.group(1) + TYPEDEFS[name] + m.group(3)
    reject(f"typedef chain deeper than {MAX_TYPE_DEPTH} ({where})")


def node_qt(tyd: dict, where: str) -> str:
    """The type string of a node's `type`, desugared; where clang prints its
    own desugared form, the two must agree."""
    if "(unnamed" in tyd.get("qualType", "") or "(unnamed" in tyd.get("desugaredQualType", ""):
        tyd = {**tyd, "qualType": anon_union_spelling(tyd.get("qualType", ""))}
        if "desugaredQualType" in tyd:
            tyd["desugaredQualType"] = anon_union_spelling(tyd["desugaredQualType"])
    if re.search(r"\b(struct|union) (\w+::)?\((unnamed|anonymous)", tyd.get("qualType", "")):
        reject(f"anonymous struct or union outside an access to a union member ({where})")
    qt = desugar(tyd.get("qualType", ""), where)
    if re.match(r"((const|volatile) )*enum\b", qt):
        # An enum type `enum_decl` did not record: declared in a parameter
        # list, a cast, a `sizeof`, a struct or a block.
        reject(f"enum outside file scope ({qt}, {where}): enums at file scope only")
    dq = tyd.get("desugaredQualType")
    # clang spells an anonymous enum named by a typedef with that name: its
    # desugared form is an enum spelling (`ENUM_TYPES`), desugared further.
    if dq is not None and dq != qt and desugar(dq, where) != qt:
        raise RuntimeError(f"internal: {tyd.get('qualType')} desugars to {qt}, clang says {dq} ({where})")
    return qt


def parse_type(qt: str, structs: dict, where: str, allow_array: bool = False, allow_void: bool = False,
               allow_const: bool = False, allow_multi: bool = False):
    """The slice type of clang's type string `qt`. `const` is admitted (and
    dropped: clang rejects every write to a const object) only where
    `allow_const` says: local variables, `static const` file-scope objects and
    the types of expressions. A multidimensional array `T[m][n]` (an array of
    `m` arrays of `n`) only where `allow_multi` says: `static const` objects,
    mutable file-scope objects (state threaded as a nested `.seq`, written by
    nested `.index` places) and the types of expressions (which only such
    objects can give), each dimension 1..`MAX_ARRAY_LEN`."""
    qt = desugar(qt, where)
    if allow_const:
        # `const T` and `const T[n]` (an array of const elements).
        qt = re.sub(r"^(const )+", "", qt)
    um = re.fullmatch(r"union ([A-Za-z_][A-Za-z0-9_]*)(\[\d+\])?", qt)
    if um:
        if um.group(1) not in UNIONS:
            reject(f"incomplete union {um.group(1)} ({where})")
        if um.group(2):
            reject(f"array of unions ({where})")
        return ("union", um.group(1))
    m = re.fullmatch(r"(int|_Bool|bool|void|double|struct ([A-Za-z_][A-Za-z0-9_]*)|" + INT_ALT + r")((?:\[\d+\])*)", qt)
    if m and m.group(3).count("[") > 1 and not allow_multi:
        reject(f"multidimensional array ({where}): only static const objects")
    if not m:
        if re.search(r"\[\]|\[[^\]0-9]", qt):
            reject(f"array without a constant length ({where})")
        if "*" in qt:
            reject(f"pointer type {qt} ({where})")
        if re.search(r"\b(const|volatile|restrict|_Atomic)\b", qt):
            reject(f"qualified type {qt} ({where})")
        if qt.startswith("union "):
            reject(f"union ({where})")
        if qt.startswith("enum "):
            reject(f"enum ({where})")
        if re.search(r"\]\[", qt):
            reject(f"multidimensional array ({where})")
        reject(f"type {qt} outside the slice ({where})")
    base = m.group(1)
    if base in INT_KINDS:
        t = int_type(INT_KINDS[base])
    elif base in ("_Bool", "bool"):
        t = ("bool",)
    elif base == "double":
        if m.group(3):
            reject(f"array of double ({where})")
        t = ("double",)
    elif base == "void":
        if m.group(3) or not allow_void:
            reject(f"type void outside the slice ({where})")
        return ("void",)
    else:
        if m.group(2) not in structs:
            reject(f"incomplete struct {m.group(2)} ({where})")
        t = ("struct", m.group(2))
    if m.group(3):
        if not allow_array:
            reject(f"array type {qt} outside the slice ({where}): arrays are locals or struct fields")
        # `T[a][b]` is an array of `a` arrays of `b` `T` (C17 6.7.6.2): built
        # from the innermost (rightmost) dimension out.
        for d in reversed(re.findall(r"\[(\d+)\]", m.group(3))):
            n = int(d)
            if not 1 <= n <= MAX_ARRAY_LEN:
                reject(f"array length {n} outside 1..{MAX_ARRAY_LEN} ({where})")
            t = ("array", t, n)
    if sizeof(t, structs) > MAX_TYPE_BYTES:
        reject(f"object size over {MAX_TYPE_BYTES} bytes ({where})")
    if type_depth(t, structs) > MAX_TYPE_DEPTH:
        reject(f"type nesting deeper than {MAX_TYPE_DEPTH} ({where})")
    return t


def type_depth(t, structs) -> int:
    """The nesting of `t`: the fuel `C.toVal` and `C.zero` need for it."""
    if t[0] == "array":
        return 1 + type_depth(t[1], structs)
    if t[0] == "struct":
        return 1 + max((type_depth(ft, structs) for _, ft in structs[t[1]]), default=0)
    if t[0] == "union":
        return 3
    return 1


# Byte order (`--byte-order big`, README "Byte order"): the translation of the pinned
# target with big-endian object representation, for a big-endian target
# (`BIG_TARGET`, Arm big-endian ILP32). Unions are then read and written through
# `c::ugetBE`/`c::usetBE`. Accepted only if the program is target-independent
# apart from the byte order (`target_independence`): clang's AST of the program for
# `BIG_TARGET` (its own defaults: 32-bit long, unsigned plain char) has the same
# shape and the same integer kind at every node as for the pinned target;
# bit-fields (allocated from the other end on a big-endian target) and pointer
# fields (4 bytes there) are rejected.
BE_SUFFIX = ""
BIG_TARGET = "armebv7m-none-eabi"
BIG_KINDS = dict(INT_KINDS, **{"char": "u8", "long": "i32", "unsigned long": "u32"})
TY_WORD = re.compile(r"\b(?:unsigned |signed )?(?:__int128|long long|long|int|short|char)\b(?: int)?")


def canon_type(t: dict | None, kinds: dict) -> str:
    """A node's type, typedefs resolved, each integer type name as its kind."""
    if not t:
        return ""
    q = t.get("desugaredQualType", t.get("qualType", ""))

    def sub(m):
        w = m.group(0)
        w = w[:-4] if w.endswith(" int") and w not in ("unsigned int",) else w
        w = {"signed int": "int", "long int": "long", "unsigned long int": "unsigned long",
             "long long int": "long long", "short int": "short", "unsigned short int": "unsigned short"}.get(w, w)
        return kinds.get(w, w)
    return TY_WORD.sub(sub, q)


def target_independence(src: str, tu: dict) -> None:
    flags = [f for f in toolchain.lang_flags() if not f.startswith("--target=") and f != "-fsigned-char"]
    r = tool(toolchain.run, [f"--target={BIG_TARGET}", "-ffreestanding", *flags, "-fsyntax-only",
                             "-Xclang", "-ast-dump=json", src])
    if r.returncode != 0:
        errs = [ln for ln in r.stderr.splitlines() if ": error: " in ln]
        reject(f"target-dependent: does not compile for {BIG_TARGET}: "
               f"{(errs[0].split(': error: ', 1)[1] if errs else r.stderr.strip()[-200:])}")
    big = json.loads(r.stdout)

    def own(t):
        return [n for n in t.get("inner", []) if not n.get("isImplicit") and loc_file(n) == src]

    def walk(a, b):
        if a.get("kind") != b.get("kind") or len(a.get("inner", [])) != len(b.get("inner", [])):
            reject(f"target-dependent: the program's AST differs on {BIG_TARGET} "
                   f"({a.get('kind')} vs {b.get('kind')}, line {line_of(a)})")
        if a.get("kind") == "FieldDecl" and a.get("isBitfield"):
            reject(f"bit-field {a.get('name')} with --byte-order big ({line_of(a)})")
        ta, tb = canon_type(a.get("type"), INT_KINDS), canon_type(b.get("type"), BIG_KINDS)
        if ta != tb:
            reject(f"target-dependent type: {a.get('type', {}).get('qualType')} is {ta} on the pinned "
                   f"target and {tb} on {BIG_TARGET} ({line_of(a)})")
        for k in ("castKind", "opcode", "value", "name"):
            if a.get(k) != b.get(k):
                reject(f"target-dependent: {k} differs on {BIG_TARGET} ({line_of(a)})")
        for x, y in zip(a.get("inner", []), b.get("inner", [])):
            walk(x, y)
    oa = own(tu)
    annotate_files(big)
    ob = [n for n in big.get("inner", []) if not n.get("isImplicit") and loc_file(n) == src]
    if len(oa) != len(ob):
        reject(f"target-dependent: the program's declarations differ on {BIG_TARGET}")
    for x, y in zip(oa, ob):
        walk(x, y)


def sizeof(t, structs) -> int:
    return layout(t, structs)[0]


def layout(t, structs) -> tuple[int, int]:
    """(size, alignment) on the pinned target."""
    if t[0] == "int":
        return 4, 4
    if t[0] == "integer":
        b = KIND_BITS[t[1]] // 8
        return b, b
    if t[0] == "bool":
        return 1, 1
    if t[0] == "double":
        return 8, 8
    if t[0] == "union":
        return UNIONS[t[1]]["size"], UNIONS[t[1]]["align"]
    if t[0] == "ptrfield":
        if BE_SUFFIX:
            reject("pointer field with --byte-order big (4 bytes on the big-endian target)")
        return 8, 8
    if t[0] == "array":
        s, a = layout(t[1], structs)
        return s * t[2], a
    if t[0] == "struct":
        off, al = 0, 1
        for _, ft in structs[t[1]]:
            s, a = layout(ft, structs)
            off = (off + a - 1) // a * a + s
            al = max(al, a)
        return (off + al - 1) // al * al, al
    return 0, 1


def lean_ty(t) -> str:
    if t[0] == "int":
        return "(.int .i32)"
    if t[0] == "integer":
        return f"(.int .{t[1]})"
    if t[0] == "bool":
        return ".bool"
    if t[0] == "double":
        return ".f64"
    if t[0] == "struct":
        return f"(.record {lean_module.lean_str(t[1])})"
    if t[0] == "array":
        return f"(.seq {lean_ty(t[1])})"
    if t[0] == "union":
        return "(.seq (.opt (.int .u8)))"
    raise ValueError(t)


def lean_cty(t) -> str:
    if t[0] == "double":
        reject("double in a struct field or a case signature (the case harness passes integers)")
    if t[0] == "int":
        return ".int"
    if t[0] == "integer":
        return f"(.integer .{t[1]})"
    if t[0] == "bool":
        return ".bool"
    if t[0] == "void":
        return ".void"
    if t[0] == "struct":
        return f"(.struct {lean_module.lean_str(t[1])})"
    return f"(.array {lean_cty(t[1])} {t[2]})"


def zero_val(t, structs) -> str:
    """The zero value of `t` as a Lean `Val`."""
    if t[0] == "int":
        return "(.int .i32 0)"
    if t[0] == "integer":
        return f"(.int .{t[1]} 0)"
    if t[0] == "bool":
        return "(.bool false)"
    if t[0] == "double":
        return "(.f64 0)"
    if t[0] == "ptrfield":
        return ".unit"
    if t[0] == "struct":
        return f"(.record {lean_module.lean_str(t[1])} [{', '.join(zero_val(ft, structs) for _, ft in structs[t[1]])}])"
    if t[0] == "union":
        return union_bytes(t, "(some (.int .u8 0))")
    return f"(.seq {lean_ty(t[1])} (List.replicate {t[2]} {zero_val(t[1], structs)}))"


def union_bytes(t, byte: str) -> str:
    """A union value of type `t` all of whose bytes are `byte` (`none`: never
    written; Lib/Std.lean "Unions")."""
    return f"(.seq (.opt (.int .u8)) (List.replicate {UNIONS[t[1]]['size']} (.opt (.int .u8) {byte})))"


def has_union(t, structs) -> bool:
    if t[0] == "union":
        return True
    if t[0] == "array":
        return has_union(t[1], structs)
    if t[0] == "struct":
        return any(has_union(ft, structs) for _, ft in structs[t[1]])
    return False


# --- the AST ---------------------------------------------------------------------------


def annotate_files(root: dict) -> None:
    """clang's JSON prints a location's `file` only when it differs from the
    previous location printed: resolve it into `_file` on every location, in
    document order. Iterative."""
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
            # `includedFrom` names the includer, not this location's file.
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
    and size bounded. Iterative, before any recursion. Returns the node count."""
    inv = KINDS_INV
    stmt_kinds, decl_kinds = set(inv["stmt"]), set(inv["decl"])
    comment_kinds = set(inv["comment"])
    count = 0
    stack = [(root, 0)]
    while stack:
        n, d = stack.pop()
        k = n.get("kind", "")
        if k in comment_kinds or id(n) in SKIP_IDS:
            # A guard of a nullable out-parameter and its fallback's
            # declaration (`find_guards`) are not translated.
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
            v, r = kinds.REJECTED, f"AST node {k!r} unknown to the pinned clang's inventory"
        if v != kinds.HANDLED:
            reject(f"{r} ({k}, {line_of(n)})")
        if "castKind" in n and id(n) not in ADMITTED_CASTS:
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
        # A typedef's children are type nodes, checked by `typedef`; an
        # enum's constants and their constant expressions, by `enum_decl`.
        kids = [c for c in n.get("inner", []) if c] if k not in ("TypedefDecl", "EnumDecl") else []
        if k == "FieldDecl" and n.get("isBitfield"):
            # The width, an integer constant expression clang has evaluated
            # (`bitfield` reads its value).
            kids = [c for c in kids if c.get("kind") != "ConstantExpr"]
        if k == "CaseStmt":
            # The case constant: folded and checked by `case_value`
            # (`const_int` rejects every shape outside the slice).
            kids = kids[1:]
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
    def __init__(self, node: dict, ret, params: list, modes: dict | None = None):
        self.node = node
        self.name = node["name"]
        self.ret = ret
        self.params = params          # [(decl id, name, type)]; a pointer parameter's type is its pointee's
        # Pointer parameters (`ptr_param_type`): decl id -> "out" (`T *p`,
        # copy-in/copy-out) or "in" (`const T *p`, by value).
        self.modes: dict[str, str] = {}
        self.modes = modes or {}
        # `const T *p` parameters written through a cast to `T *`
        # (`cast_away`): out-parameters, their callers' objects non-const.
        self.cast_away: set[str] = set()
        # Local aliases `T *d = (T *)p;` of those: decl id -> p's decl id;
        # and the id() of the admitted casts.
        self.aliases: dict[str, str] = {}
        self.casts: set[int] = set()
        self.calls: set[str] = set()
        # Mutable file-scope objects (`mutable_global`) this function or a
        # callee uses: extra trailing parameters, in this order; those
        # written, copied out after the out-parameters (`global_uses`).
        self.gparams: list[str] = []
        self.gw: list[str] = []
        # Nullable out-parameters written only by test-and-write guards
        # `if (p) *p = e;` (`find_guards`): their decl ids, in parameter
        # order; each takes a trailing boolean "present" parameter, after
        # the mutable globals.
        self.tw: list[str] = []
        # A function returning one of its out-parameters (`T *f(..., T *p)`,
        # `ret_ptr_param`): the pointee type, and the parameter's position.
        self.ret_ptr_type = None
        self.ret_ptr_type_text = ""
        self.ret_ptr: int | None = None
        # ... which also returns NULL on some path (`ret_ptr_null`): its
        # `$out` field 0 is then a boolean, whether the result is non-null.
        self.ret_null = False
        # Walked pointer parameters (`walk_params`, README "Pointer walks"):
        # decl ids; the slot holds the record `$ptr` of the array (copied
        # in) and the offset (`i128`) into it.
        self.walked: set[str] = set()
        # End pointers (`end_pointers`, README "Pointer walks"): the decl id
        # of a local `const T *end = p + n;` (or `const T *end;` and one
        # `end = p + n;`) -> the walked parameter `p`; the `id()`s of the
        # `end` operands of those assignments (`end_assigns`); the comparisons and differences using them (`id()`); the `id()`s
        # of the references to walked parameters inside those
        # (`check_pointers` admits them).
        self.ends: dict[str, str] = {}
        self.end_assigns: set[int] = set()
        # Pointers into static const tables (`table_pointers`): the decl id
        # of a local `const T *ip = t[i];` -> its initializer (the decayed
        # row, or `&t[i][k]`). Each is also in `modes` ("in") and `walked`,
        # so it is used as a walked in-parameter is.
        self.table_ptrs: dict[str, dict] = {}
        self.table_ptr_types: dict[str, tuple] = {}
        self.ptr_exprs: set[int] = set()
        self.ptr_ok: set[int] = set()
        self.frame = 0                # bytes: params, locals, result, call temporaries
        self.nlocals = 0

    def copies_out(self) -> bool:
        """It returns the record `$out` (out-parameters or written globals)."""
        return bool(self.outs() or self.gw)

    def outs(self) -> list[int]:
        """The positions of the out-parameters (`T *p`)."""
        return [i for i, (pid, _, _) in enumerate(self.params) if self.modes.get(pid) == "out"]

    def pointer_mode(self, i: int) -> str | None:
        return self.modes.get(self.params[i][0]) if i < len(self.params) else None

    def nparams(self) -> int:
        """The Lean function's parameters: the C ones, the mutable globals,
        the presence flags of `tw`."""
        return len(self.params) + len(self.gparams) + len(self.tw)


class Program:
    def __init__(self, text: str, src: str):
        self.text = text
        self.src = src
        self.structs: dict[str, list] = {}     # tag -> [(field name, type)]
        self.funcs: dict[str, Func] = {}
        self.order: list[str] = []
        # `static const` file-scope objects: decl id -> (name, type, Lean def
        # name, Lean value); each read is its value (clang rejects every write).
        self.globals: dict[str, tuple] = {}
        # Bit-fields (`record`): (struct tag, field index) and the field's
        # decl id -> (width, signed).
        self.bitfields: dict[tuple[str, int], tuple[int, bool]] = {}
        self.bitfield_ids: dict[str, tuple[int, bool]] = {}
        # Mutable file-scope objects: decl id -> (name, type, Lean def name
        # of the initial value, Lean value).
        self.mglobals: dict[str, tuple] = {}
        # Nullable out-parameters (`find_guards`): the decl ids of the guards'
        # fallback locals.
        self.guard_locals: set[str] = set()
        # (function, parameter index) -> `id()` of its fallback guard.
        self.guard_ifs: dict[tuple[str, int], int] = {}
        # (function, parameter index) -> the Lean value a null argument copies
        # in (the fallback's constant initializer), or None (no initializer:
        # admitted only if `pointee_written`).
        self.guards: dict[tuple[str, int], str | None] = {}
        # `pointee_written`'s memo.
        self.written: dict[tuple[str, int, bool], bool] = {}
        # goto (`check_gotos`): id() of each block holding targeted labels ->
        # {label decl id: its segment index}; per function, each targeted
        # label's code (its pending-jump value, 0, 1, ...).
        self.label_blocks: dict[int, dict[str, int]] = {}
        self.label_codes: dict[str, dict[str, int]] = {}


ERRNO_ID = "$errno"


def errno_refs(prog: Program, tu: dict) -> None:
    """`errno` (C17 7.5; README "errno"): glibc's `<errno.h>` defines it
    as `(*__errno_location ())`. Each expansion of the macro `errno` in the
    program (a ParenExpr expanded at a token `errno` of the source, holding
    exactly `*` of a call of `__errno_location` without arguments) is
    rewritten in place into a reference to a mutable global `errno` of type
    `int` (`ERRNO_ID`, `Program.mglobals`), threaded like any other
    (`global_uses`): every function reading it takes it as a parameter, so
    its value at entry is a parameter of the translation (unknown, an
    `int`); a function writing it (`errno = e;`) copies it out to its
    callers. The library functions in the slice (`abort`) never change it,
    and no pointer to it is ever made (`&errno` is `&` of a global,
    rejected), so the program's own writes are its only changes. A case
    entry passes 0: errno is zero at program startup (C17 7.5p3) and the
    harness calls only `atoi` on a decimal numeral before the case
    function, which does not set it (measured in every build). Any other
    use of `__errno_location` stays a call of a library function
    (rejected)."""
    found = []
    stack = [tu]
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            if x.get("kind") == "ParenExpr" and len(x.get("inner", [])) == 1:
                u = x["inner"][0]
                c = u.get("inner", [{}])[0] if u.get("kind") == "UnaryOperator" and u.get("opcode") == "*" else {}
                callee = c.get("inner", [{}])[0] if c.get("kind") == "CallExpr" and len(c.get("inner", [])) == 1 \
                    else {}
                ref = callee.get("inner", [{}])[0] if callee.get("castKind") == "FunctionToPointerDecay" else {}
                b = x.get("range", {}).get("begin", {}).get("expansionLoc", {})
                if ref.get("kind") == "DeclRefExpr" and ref.get("referencedDecl", {}).get("name") == "__errno_location" \
                        and b.get("_file") == prog.src and "offset" in b and \
                        prog.text[b["offset"]:b["offset"] + b.get("tokLen", 0)] == "errno":
                    found.append(x)
                    continue
            stack.extend(v for k, v in x.items() if isinstance(v, (dict, list)) and k != "referencedDecl")
        elif isinstance(x, list):
            stack.extend(x)
    if not found:
        return
    for x in found:
        rng = x.get("range")
        x.clear()
        x.update({"kind": "DeclRefExpr", "range": rng, "type": {"qualType": "int"}, "valueCategory": "lvalue",
                  "referencedDecl": {"id": ERRNO_ID, "kind": "VarDecl", "name": "errno",
                                     "type": {"qualType": "int"}}})
    prog.mglobals[ERRNO_ID] = ("errno", ("int",), f"gm{len(prog.mglobals)}", "(.int .i32 0)")


def ctype_refs(prog: Program, tu: dict) -> None:
    """`isdigit(c)`, `isspace(c)` (C17 7.4.1.5, 7.4.1.10; README "ctype"):
    glibc's `<ctype.h>` defines each as a macro reading its classification
    table, `((*__ctype_b_loc ())[(int) ((c))] & (unsigned short int)
    _ISdigit)`. Each expansion of such a macro in the program (a ParenExpr
    expanded at a token `isdigit`/`isspace` of the source, of exactly that
    shape) is rewritten in place into a call of the function of the same
    name with the argument `(int) ((c))`; the call is the library entry
    `CTYPE_FNS[name]` (`FnCtx.e_call`), glibc's value in the C locale.
    Any other use of `__ctype_b_loc` stays a call of a library function
    (rejected)."""
    found = []
    stack = [tu]
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            b = x.get("range", {}).get("begin", {}).get("expansionLoc", {})
            tok = prog.text[b["offset"]:b["offset"] + b.get("tokLen", 0)] \
                if b.get("_file") == prog.src and "offset" in b else ""
            if x.get("kind") == "ParenExpr" and tok in CTYPE_FNS and len(x.get("inner", [])) == 1:
                band = x["inner"][0]
                ok = band.get("kind") == "BinaryOperator" and band.get("opcode") == "&" and len(band.get("inner", [])) == 2
                idx = None
                if ok:
                    sub = band["inner"][0]
                    while sub.get("kind") == "ImplicitCastExpr" and len(sub.get("inner", [])) == 1:
                        sub = sub["inner"][0]
                    ok = sub.get("kind") == "ArraySubscriptExpr" and len(sub.get("inner", [])) == 2
                    if ok:
                        base, idx = sub["inner"]
                        while base.get("kind") in ("ImplicitCastExpr", "ParenExpr") and len(base.get("inner", [])) == 1:
                            base = base["inner"][0]
                        u = base
                        c = u.get("inner", [{}])[0] if u.get("kind") == "UnaryOperator" and u.get("opcode") == "*" else {}
                        callee = c.get("inner", [{}])[0] if c.get("kind") == "CallExpr" and len(c.get("inner", [])) == 1 \
                            else {}
                        ref = callee.get("inner", [{}])[0] if callee.get("castKind") == "FunctionToPointerDecay" else {}
                        ok = ref.get("kind") == "DeclRefExpr" and ref.get("referencedDecl", {}).get("name") == "__ctype_b_loc" \
                            and idx.get("kind") == "CStyleCastExpr" and idx.get("type", {}).get("qualType") == "int"
                if ok:
                    found.append((x, tok, idx))
                    continue
            stack.extend(v for k, v in x.items() if isinstance(v, (dict, list)) and k != "referencedDecl")
        elif isinstance(x, list):
            stack.extend(x)
    for x, name, idx in found:
        rng = x.get("range")
        x.clear()
        x.update({"kind": "CallExpr", "range": rng, "type": {"qualType": "int"}, "valueCategory": "prvalue",
                  "inner": [{"kind": "ImplicitCastExpr", "castKind": "FunctionToPointerDecay", "range": rng,
                             "type": {"qualType": "int (*)(int)"}, "valueCategory": "prvalue",
                             "inner": [{"kind": "DeclRefExpr", "range": rng, "type": {"qualType": "int (int)"},
                                        "valueCategory": "prvalue",
                                        "referencedDecl": {"id": "$ctype_" + name, "kind": "FunctionDecl",
                                                           "name": name, "type": {"qualType": "int (int)"}}}]},
                            idx]})


def collect(prog: Program, tu: dict) -> None:
    """The program's top-level declarations: structs, then function signatures."""
    decls = [n for n in tu.get("inner", []) if not n.get("isImplicit") and loc_file(n) == prog.src]
    for d in (ENUM_TYPES, ENUM_IDS, ENUM_CONSTS, ENUM_TYPEDEFS, ENUM_SPELLING_OWNER, ENUM_VALS, UNIONS,
              UNION_PENDING, PTR_FIELDS, STRUCT_PENDING, ANON_STRUCTS, STRUCT_TAGS, ANON_UNION_SPELLING):
        d.clear()
    ANON_UNION_DECLS.clear()
    declared: dict[str, dict] = {}
    # `inline` (C17 6.7.4): a function with internal linkage (some declaration
    # of it `static`) is an ordinary internal function, inline has no meaning
    # then (6.7.4p6, a suggestion); with external linkage, an inline
    # definition (6.7.4p7, another definition may be called instead) is
    # rejected.
    inline_decls: list[dict] = []
    static_names: set[str] = set()
    for n in decls:
        k = n.get("kind")
        if k == "RecordDecl":
            record(prog, n)
        elif k == "FunctionDecl":
            check_name(n.get("name", ""), "function", own=True)
            if n.get("variadic"):
                reject(f"variadic function {n['name']}")
            if n.get("inline"):
                inline_decls.append(n)
            if n.get("storageClass") == "static":
                static_names.add(n["name"])
            if n.get("storageClass") not in (None, "static", "extern"):
                reject(f"storage class {n['storageClass']} ({n['name']})")
            body = [c for c in n.get("inner", []) if c.get("kind") == "CompoundStmt"]
            if body:
                if n["name"] in prog.funcs:
                    reject(f"function {n['name']} defined twice")
                prog.funcs[n["name"]] = signature(prog, n)
                prog.order.append(n["name"])
            else:
                declared[n["name"]] = n
        elif k == "VarDecl":
            static_const(prog, n)
        elif k == "TypedefDecl":
            typedef(n)
        elif k == "EnumDecl":
            enum_decl(prog, n)
        else:
            v, r = kinds.classify("decl", k) if k in KINDS_INV["decl"] else (kinds.REJECTED, "")
            reject(f"{r or 'declaration'} at file scope ({k}, {line_of(n)})")
    for n in inline_decls:
        if n["name"] not in static_names:
            reject(f"inline function {n['name']} with external linkage ({line_of(n)}): C99 inline definition "
                   "semantics, write static inline")
    if STRUCT_PENDING:
        n = next(iter(STRUCT_PENDING.values()))
        reject(f"anonymous struct ({line_of(n)}): only as the type of a typedef (typedef struct {{ ... }} T;)")
    for name in prog.order:
        block_static_consts(prog, prog.funcs[name])
        block_anon_unions(prog, prog.funcs[name])
    for name, n in declared.items():
        if name not in prog.funcs:
            reject(f"function {name} declared but not defined ({line_of(n)})")
    if len(prog.funcs) > MAX_FUNCS:
        reject(f"more than {MAX_FUNCS} functions")


def std_typedefs(tu: dict, src: str) -> None:
    """The typedef names the translation unit declares outside the program
    (the headers' and the compiler's): all go to ALL_TYPEDEFS (a type using one
    outside STD_TYPEDEFS is rejected); those of STD_TYPEDEFS are admitted after
    checking that the headers declare them as the table says."""
    TYPEDEFS.clear()
    ALL_TYPEDEFS.clear()
    decls: dict[str, dict] = {}
    for n in tu.get("inner", []):
        if n.get("kind") != "TypedefDecl" or (loc_file(n) == src and not n.get("isImplicit")):
            if n.get("kind") == "TypedefDecl":
                ALL_TYPEDEFS.add(n.get("name", ""))
            continue
        name = n.get("name", "")
        ALL_TYPEDEFS.add(name)
        decls[name] = n
        if name in STD_TYPEDEFS:
            ty = n.get("type", {})
            got = ty.get("desugaredQualType", ty.get("qualType"))
            if got != STD_TYPEDEFS[name]:
                raise RuntimeError(f"the headers declare {name} as {got}, not {STD_TYPEDEFS[name]}")
            TYPEDEFS[name] = STD_TYPEDEFS[name]
    # The headers' own aliases an admitted name is declared through
    # (`int_least32_t` is `__int_least32_t`, which is `__int32_t`): clang
    # spells the common type of two admitted names by the sugar they share
    # (`int_least32_t * int32_t` has type `__int32_t`), so each is admitted
    # as the type it denotes, checked against its own declaration. A program
    # cannot declare such a name (`__x` is reserved, `check_name`).
    for name in list(TYPEDEFS):
        cur = decls[name].get("type", {}).get("qualType")
        for _ in range(MAX_TYPE_DEPTH):
            if cur not in decls or cur in TYPEDEFS:
                break
            ty = decls[cur].get("type", {})
            if ty.get("desugaredQualType", ty.get("qualType")) != TYPEDEFS[name]:
                raise RuntimeError(f"the headers declare {cur} as {ty}, not {TYPEDEFS[name]}")
            TYPEDEFS[cur] = TYPEDEFS[name]
            cur = ty.get("qualType")


TYPEDEF_TARGET = re.compile(r"(_Bool|bool|(?:struct|union) [A-Za-z_][A-Za-z0-9_]*|" + INT_ALT + r")")


# Anonymous structs (`record`) waiting for their typedef, by decl id:
# (program, the RecordDecl); the typedef names identifying anonymous structs;
# the struct tags the program declares (each spelled `struct T`, as is an
# anonymous struct named by a typedef `T`).
STRUCT_PENDING: dict[str, tuple] = {}
ANON_STRUCTS: set[str] = set()
STRUCT_TAGS: set[str] = set()


def typedef(n: dict) -> None:
    """A file-scope `typedef T name;` with `T` an integer type, `_Bool` or a
    struct (possibly through another admitted typedef name): `name` denotes
    `T` wherever a type names it (`desugar`)."""
    name = n.get("name", "")
    check_name(name, "typedef", own=True)
    where = f"typedef {name}, {line_of(n)}"
    # A typedef of an enum type: an anonymous enum takes the typedef's name
    # in clang's type strings (`enum T`, `T`).
    stack = list(n.get("inner", []))
    while stack:
        x = stack.pop()
        if x.get("kind") == "EnumType" and x.get("decl", {}).get("id") in ENUM_IDS and not x["decl"].get("name"):
            for sp in (n.get("type", {}).get("qualType"), n.get("type", {}).get("desugaredQualType")):
                if sp:
                    enum_spelling(sp, x["decl"]["id"], where)
        stack.extend(x.get("inner", []))
    if is_enum_type(n.get("type", {})):
        ENUM_TYPEDEFS.add(name)
    for x in n.get("inner", []):
        owned = x.get("ownedTagDecl", {}).get("id")
        if owned in STRUCT_PENDING and n.get("type", {}).get("qualType") == f"struct {name}":
            # `typedef struct { ... } T;` (C17 6.7.8p3): the struct is
            # identified by `T`; clang spells its type `struct T`, the
            # spelling of a tag `T` (`STRUCT_TAGS`: a tag of that name is
            # rejected).
            if name in STRUCT_TAGS:
                reject(f"struct spelling struct {name} for two struct types ({where}): a struct tag named like "
                       "the typedef of an anonymous struct")
            prog_ = STRUCT_PENDING.pop(owned)
            record_fields(prog_[0], prog_[1], name)
            ANON_STRUCTS.add(name)
            TYPEDEFS[name] = f"struct {name}"
            return
        if owned in UNION_PENDING:
            # `typedef union { ... } T;`: clang spells the type `union T`.
            if name in UNIONS:
                reject(f"union spelling union {name} for two union types ({where})")
            UNIONS[name] = UNION_PENDING.pop(owned)
            TYPEDEFS[name] = f"union {name}"
            return
    qt = node_qt(n.get("type", {}), where)
    if not TYPEDEF_TARGET.fullmatch(qt):
        reject(f"typedef of {qt} outside the slice ({where}): only integer types, _Bool and structs")
    TYPEDEFS[name] = qt


def enum_decl(prog: Program, n: dict) -> None:
    """A file-scope enumeration (C17 6.7.2.2), named or not, possibly inside a
    typedef. Each enumeration constant has type `int` (6.7.2.2p3) and the value
    of its constant expression (`const_int`, which rejects one that would be
    undefined, compared with clang's evaluation) or the previous one's plus 1
    (the first 0). The enum type's compatible integer type is
    implementation-defined (6.7.2.2p4): the pinned clang picks `unsigned int`
    when no constant is negative, else `int` (measured; a constant outside
    `int` does not compile with `-pedantic-errors`). The type is that integer
    type wherever a type names it (`desugar`), so conversions in and out are
    the integer rules."""
    tag = n.get("name")
    where = f"enum {tag or '(anonymous)'}, {line_of(n)}"
    if tag:
        check_name(tag, "enum", own=True)
    if "fixedUnderlyingType" in n:
        reject(f"enum with a fixed underlying type ({where})")
    nxt, vals = 0, []
    for c in n.get("inner", []):
        if c.get("kind") != "EnumConstantDecl":
            reject(f"{c.get('kind')} in an enum ({where})")
        check_name(c.get("name", ""), "enumeration constant")
        if c.get("type", {}).get("qualType") != "int":
            reject(f"enumeration constant {c.get('name')} of type {c.get('type', {}).get('qualType')} ({where})")
        z = enum_value(prog, c["inner"][-1], where) if c.get("inner") else nxt
        if not INT_MIN <= z <= INT_MAX:
            raise RuntimeError(f"internal: enumeration constant {c.get('name')} = {z} outside int ({where})")
        ENUM_CONSTS[c["id"]] = z
        vals.append(z)
        nxt = z + 1
    if not vals:
        raise RuntimeError(f"internal: an enum without constants ({where})")
    und = "int" if min(vals) < 0 else "unsigned int"
    ENUM_IDS[n["id"]] = und
    ENUM_DECL_VALS[n["id"]] = vals
    if tag:
        enum_spelling(f"enum {tag}", n["id"], where)


ENUM_SPELLING_OWNER: dict[str, str] = {}


def enum_spelling(sp: str, decl_id: str, where: str) -> None:
    """Record `sp`, a spelling in clang's type strings of the enum type
    `decl_id`. clang spells an anonymous enum named by a typedef `T` as
    `enum T`, as it spells a tag `T`: a tag and such a typedef name alike
    are rejected (one spelling, two types)."""
    if ENUM_SPELLING_OWNER.setdefault(sp, decl_id) != decl_id:
        reject(f"enum spelling {sp} for two enum types ({where})")
    ENUM_TYPES[sp] = ENUM_IDS[decl_id]
    ENUM_VALS[sp] = ENUM_DECL_VALS[decl_id]


ENUM_DECL_VALS: dict[str, list[int]] = {}


def enum_value(prog: Program, x: dict, where: str) -> int:
    """The value of an enumeration constant's initializer: clang's
    `ConstantExpr` (possibly converted to `int`), folded by `const_int` and
    checked against clang's value."""
    cast = None
    if x.get("kind") == "ImplicitCastExpr":
        if x.get("castKind") != "IntegralCast" or x.get("type", {}).get("qualType") != "int":
            raise RuntimeError(f"internal: enumerator initializer {x.get('castKind')} ({where})")
        cast, x = x, kid(x, 0)
    if x.get("kind") != "ConstantExpr" or "value" not in x:
        raise RuntimeError(f"internal: enumerator initializer {x.get('kind')} ({where})")
    if cast is not None:
        # The conversion to `int` of the expression under clang's ConstantExpr.
        literal_narrowing({**cast, "inner": [kid(x, 0)]}, "i32")
    _, z = const_int(prog, kid(x, 0))
    if z != int(x["value"]):
        raise RuntimeError(f"internal: enumerator folded to {z}, clang says {x['value']} ({where})")
    return z


def enum_const(d: dict, n: dict) -> int:
    """The value of the enumeration constant `d` a reference `n` names; one
    of an enum outside file scope (in a parameter list, a cast, a `sizeof`)
    is rejected."""
    if d.get("id") not in ENUM_CONSTS:
        reject(f"enum outside file scope ({d.get('name')}, {line_of(n)}): enums at file scope only")
    return ENUM_CONSTS[d["id"]]


def is_enum_type(tyd: dict) -> bool:
    """The type `tyd` names an enum type (also through typedef names)."""
    qt = re.sub(r"^((const|volatile) )+", "", tyd.get("qualType", ""))
    return qt.startswith("enum ") or qt in ENUM_TYPES or qt in ENUM_TYPEDEFS


def static_const(prog: Program, n: dict, block: bool = False) -> None:
    """A file-scope `static const T name = init;`: `T` an integer type, `_Bool`,
    a struct or an array of these, `init` a constant initializer
    (`const_value`). Any other file-scope object is rejected. With `block`,
    the same declaration in a block (a lookup table inside a function,
    `block_static_consts`): an object of static storage duration with the
    same rules, its name the block's (references resolve by declaration)."""
    name = n.get("name", "")
    where = f"{'static local' if block else 'global variable'} {name}, {line_of(n)}"
    qt = node_qt(n.get("type", {}), where)
    if block and (n.get("storageClass") != "static" or not qt.startswith("const ")):
        reject(f"storage class {n.get('storageClass')} (variable {name}, {line_of(n)}): "
               "only static const objects among static locals")
    if not qt.startswith("const "):
        mutable_global(prog, n, qt, where)
        return
    if n.get("storageClass") != "static":
        reject(f"global variable {name} ({line_of(n)}): only static const objects at file scope")
    check_name(name, "variable", file_scope=not block)
    if n.get("init") != "c" or not n.get("inner"):
        reject(f"static const {name} without an initializer ({line_of(n)})")
    t = parse_type(qt, prog.structs, where, allow_array=True, allow_const=True, allow_multi=True)
    if has_union(t, prog.structs):
        reject(f"union global variable {name} ({line_of(n)})")
    if len(prog.globals) >= MAX_GLOBALS:
        reject(f"more than {MAX_GLOBALS} static const objects")
    val = const_value(prog, n["inner"][-1], t)
    prog.globals[n["id"]] = (name, t, f"gv{len(prog.globals)}", val)


def mutable_global(prog: Program, n: dict, qt: str, where: str) -> None:
    """A mutable file-scope object `T name = init;` or `T name;` (`static` or
    not; README "Mutable globals"): `T` an integer type, `_Bool`, a struct
    or an array of these; its initial value the constant initializer
    (`const_value`) or zero (C17 6.7.9p10). It is threaded through the
    translation as state: an extra parameter of every function that uses it
    (`global_uses`). Rejected: `extern` (defined elsewhere), thread-local
    storage, a second declaration (tentative definitions), qualifiers."""
    name = n.get("name", "")
    if n.get("storageClass") not in (None, "static"):
        reject(f"{n['storageClass']} global variable {name} ({line_of(n)}): only objects defined here")
    if n.get("tls"):
        reject(f"thread-local global variable {name} ({line_of(n)})")
    check_name(name, "variable")
    if any(g[0] == name for g in prog.mglobals.values()) or any(g[0] == name for g in prog.globals.values()):
        reject(f"global variable {name} declared twice ({line_of(n)})")
    t = parse_type(qt, prog.structs, where, allow_array=True, allow_multi=True)
    if has_union(t, prog.structs):
        reject(f"union global variable {name} ({line_of(n)})")
    if len(prog.globals) + len(prog.mglobals) >= MAX_GLOBALS:
        reject(f"more than {MAX_GLOBALS} file-scope objects")
    if n.get("inner"):
        if n.get("init") != "c":
            reject(f"initialization style {n.get('init')} ({name}, {line_of(n)})")
        val = const_value(prog, n["inner"][-1], t)
    else:
        val = zero_val(t, prog.structs)
    prog.mglobals[n["id"]] = (name, t, f"gm{len(prog.mglobals)}", val)


def global_uses(prog: Program) -> None:
    """Each function's mutable globals (`Func.gparams`): those its body
    names, and its callees' (to a fixed point over the call graph); and
    those written (`Func.gw`): the root of an assigned place (`=`, compound
    assignment, `++`/`--`), and its callees'. `&g` is rejected
    (`check_pointers`), so no pointer reaches a global."""
    if not prog.mglobals:
        return
    uses: dict[str, set[str]] = {}
    writes: dict[str, set[str]] = {}
    callees: dict[str, set[str]] = {}
    for name, f in prog.funcs.items():
        body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
        u, w, c = set(), set(), set()
        st = [body]
        while st:
            x = st.pop()
            if not isinstance(x, dict):
                continue
            st.extend(x.get("inner", []))
            st.extend(x.get("array_filler", []))
            k = x.get("kind")
            if k == "DeclRefExpr":
                d = x.get("referencedDecl", {})
                if d.get("id") in prog.mglobals:
                    u.add(d["id"])
                elif d.get("kind") == "FunctionDecl" and d.get("name") in prog.funcs:
                    c.add(d["name"])
            lhs = None
            if (k == "BinaryOperator" and x.get("opcode") == "=") or k == "CompoundAssignOperator":
                lhs = kid(x, 0)
            elif k == "UnaryOperator" and x.get("opcode") in ("++", "--"):
                lhs = kid(x, 0)
            while lhs is not None:
                lk = lhs.get("kind")
                if lk == "DeclRefExpr":
                    if lhs.get("referencedDecl", {}).get("id") in prog.mglobals:
                        w.add(lhs["referencedDecl"]["id"])
                    break
                if lk in ("ParenExpr", "MemberExpr", "ArraySubscriptExpr", "ImplicitCastExpr"):
                    lhs = kid(lhs, 0)
                else:
                    break
        uses[name], writes[name], callees[name] = u, w, c
    changed = True
    while changed:
        changed = False
        for name in prog.funcs:
            for g in callees[name]:
                if not uses[g] <= uses[name] or not writes[g] <= writes[name]:
                    uses[name] |= uses[g]
                    writes[name] |= writes[g]
                    changed = True
    order = list(prog.mglobals)
    for name, f in prog.funcs.items():
        f.gparams = [g for g in order if g in uses[name]]
        f.gw = [g for g in order if g in writes[name]]


def block_static_consts(prog: Program, f: Func) -> None:
    """The `static` locals of `f`'s body: each must be a `static const` object
    with a constant initializer (`static_const`), made a global value before
    any body is translated, in declaration order; `Stmts.s_decl` then emits
    nothing for it. Its initializer is evaluated once, before the program
    starts (C17 6.2.4p3, 6.7.9p4), so it holds the same value at every
    entry of its block."""
    body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
    stack = [body]
    found = []
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            if x.get("kind") == "DeclStmt":
                found += [d for d in x.get("inner", []) if d.get("kind") == "VarDecl" and d.get("storageClass")]
            stack.extend(v for k, v in x.items() if isinstance(v, (dict, list)) and k != "referencedDecl")
        elif isinstance(x, list):
            stack.extend(x)
    found.sort(key=lambda d: d.get("loc", {}).get("offset", 0))
    for d in found:
        # Any other `static` or `extern` local is rejected later, where the
        # pointer and statement checks name it (`Stmts.s_decl`).
        if d.get("storageClass") == "static" and d.get("type", {}).get("qualType", "").startswith("const "):
            static_const(prog, d, block=True)


# Block-scope anonymous unions (`block_anon_unions`): clang's spellings of
# their types (`union (unnamed union at F:L:C)`, `union (unnamed at F:L:C)`)
# -> `union <key>`; the ids of their RecordDecls.
ANON_UNION_SPELLING: dict[str, str] = {}
ANON_UNION_DECLS: set[int] = set()


def block_anon_unions(prog: Program, f: Func) -> None:
    """A block-scope declaration `union { ... } u;` (an anonymous union type
    defined with its variables, C17 6.7.2.3p6): the union is checked as a
    file-scope one (`union_decl`) and registered under a fresh key
    `lhl_u<N>` (a name no program may declare); its type's spellings in
    clang's type strings, read from the declaration's variables, map to it
    (`anon_union_spelling`). No other declaration can name the type. A named
    union, or any struct, defined in a block stays rejected (`Stmts.s_decl`)."""
    body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
    stack = [body]
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            if x.get("kind") == "DeclStmt":
                recs = [d for d in x.get("inner", []) if d.get("kind") == "RecordDecl"]
                for rd in recs:
                    if rd.get("tagUsed") != "union" or rd.get("name") or not rd.get("completeDefinition"):
                        reject(f"declaration in a block of {rd.get('tagUsed')} {rd.get('name') or '(anonymous)'} "
                               f"({line_of(rd)}): only an anonymous union with its variables")
                if len(recs) == 1 and recs[0].get("tagUsed") == "union" and not recs[0].get("name") and \
                        recs[0].get("completeDefinition"):
                    rd = recs[0]
                    union_decl(prog, rd)
                    key = f"lhl_u{len(ANON_UNION_DECLS)}"
                    UNIONS[key] = UNION_PENDING.pop(rd["id"])
                    ANON_UNION_DECLS.add(id(rd))
                    for d in x.get("inner", []):
                        for sp in (d.get("type", {}).get("qualType", ""),
                                   d.get("type", {}).get("desugaredQualType", "")):
                            m = re.search(r"union \(unnamed (?:union )?at [^()]*\)", sp)
                            if m and d.get("kind") == "VarDecl":
                                if ANON_UNION_SPELLING.setdefault(m.group(), f"union {key}") != f"union {key}":
                                    reject(f"two anonymous union types spelled alike ({m.group()}, {line_of(d)}): "
                                           "an anonymous union from a macro")
            stack.extend(v for k, v in x.items() if isinstance(v, (dict, list)) and k != "referencedDecl")
        elif isinstance(x, list):
            stack.extend(x)


def anon_union_spelling(qt: str) -> str:
    """`qt` with the spellings of block-scope anonymous unions replaced by
    their keys (`block_anon_unions`)."""
    if "(unnamed" not in qt or not ANON_UNION_SPELLING:
        return qt
    return re.sub(r"union \(unnamed (?:union )?at [^()]*\)", lambda m: ANON_UNION_SPELLING.get(m.group(), m.group()),
                  qt)


def const_value(prog: Program, n: dict, t, bf: tuple[int, bool] | None = None) -> str:
    """The Lean `Val` of a constant initializer of type `t`: an initializer list
    (of an array or struct, omitted members zero) or an integer constant
    (`const_int`)."""
    k = n.get("kind")
    if t[0] in ("array", "struct"):
        if k == "ImplicitValueInitExpr":
            return zero_val(t, prog.structs)
        if k != "InitListExpr":
            reject(f"constant initializer {k} of an aggregate ({line_of(n)})")
        filler, inner = n.get("array_filler", []), n.get("inner", [])
        if t[0] == "struct":
            fields = prog.structs[t[1]]
            if filler or len(inner) != len(fields):
                reject(f"initializer shape of struct {t[1]} ({line_of(n)})")
            vals = [ptr_field_init(c, fname) or ".unit" if ft[0] == "ptrfield"
                    else const_value(prog, c, ft, prog.bitfields.get((t[1], i)))
                    for i, ((fname, ft), c) in enumerate(zip(fields, inner))]
            return f"(.record {lean_module.lean_str(t[1])} [{', '.join(vals)}])"
        if filler and inner:
            reject(f"initializer shape of an array ({line_of(n)})")
        elems = filler[1:] if filler else inner
        if len(elems) > t[2] or (not filler and len(elems) != t[2]):
            reject(f"initializer shape of an array ({line_of(n)})")
        vals = [const_value(prog, c, t[1]) for c in elems]
        vals += [zero_val(t[1], prog.structs)] * (t[2] - len(vals))
        return f"(.seq {lean_ty(t[1])} [{', '.join(vals)}])"
    rk, z = const_int(prog, n)
    if t == ("bool",):
        if rk != "bool":
            raise RuntimeError(f"internal: _Bool initialised by {rk}")
        return f"(.bool {'true' if z else 'false'})"
    if kind_of(t) != rk:
        raise RuntimeError(f"internal: {t} initialised by {rk}")
    z = bitfield_value(bf, z)
    return f"(.int .{rk} {z})" if z >= 0 else f"(.int .{rk} ({z}))"


def const_int(prog: Program, n: dict) -> tuple[str, int]:
    """An integer constant expression of the slice, evaluated as the pinned
    clang does (C17 6.6): a literal, parentheses, integer conversions (modulo
    2^N, 6.3.1.3), `_Bool` conversion, unary `+ - ~`, binary `+ - * / % << >>
    & | ^` (operands converted by clang's explicit casts). An operation that
    would be undefined at run time (signed overflow, division by zero, a shift
    count out of range, `<<` of a negative value or into the sign) is
    rejected: clang folds some of them, with a warning, to a value. Returns
    (kind or "bool", value)."""
    k = n.get("kind")
    if k == "ParenExpr":
        return const_int(prog, kid(n, 0))
    where = f"{k}, {line_of(n)}"
    if k == "IntegerLiteral":
        qt = n.get("type", {}).get("qualType")
        if qt not in INT_KINDS:
            reject(f"integer literal of type {qt} ({line_of(n)})")
        z = int(n["value"])
        check_literal_token(prog, n, z)
        return INT_KINDS[qt], z
    if k == "CharacterLiteral":
        return "i32", char_const(prog, n)
    if k == "ImplicitValueInitExpr":
        t = parse_type(node_qt(n.get("type", {}), where), prog.structs, where, allow_const=True)
        return ("bool", 0) if t == ("bool",) else (kind_of(t), 0)
    if k == "DeclRefExpr" and n.get("referencedDecl", {}).get("kind") == "EnumConstantDecl":
        return "i32", enum_const(n["referencedDecl"], n)
    if k in ("ImplicitCastExpr", "CStyleCastExpr"):
        ck = n.get("castKind")
        t = parse_type(node_qt(n.get("type", {}), where), prog.structs, where, allow_const=True)
        _, z = const_int(prog, kid(n, 0))
        if ck == "IntegralCast" and kind_of(t):
            literal_narrowing(n, kind_of(t), unsigned_ok=True)
            lo, hi = kind_range(kind_of(t))
            return kind_of(t), (z - lo) % (hi - lo + 1) + lo
        if ck == "IntegralToBoolean" and t == ("bool",):
            return "bool", int(z != 0)
        reject(f"constant initializer with a {ck} cast ({line_of(n)})")
    if k == "UnaryOperator" and n.get("opcode") in ("-", "+", "~"):
        rk, z = const_int(prog, kid(n, 0))
        if rk == "bool":
            raise RuntimeError("internal: unpromoted _Bool operand")
        lo, hi = kind_range(rk)
        r = {"-": -z, "+": z, "~": -z - 1}[n["opcode"]]
        if rk[0] == "i" and not lo <= r <= hi:
            reject(f"constant initializer overflows {rk} ({line_of(n)})")
        return rk, (r - lo) % (hi - lo + 1) + lo
    if k == "BinaryOperator" and n.get("opcode") in CONST_BINOPS:
        op = n["opcode"]
        ak, a = const_int(prog, kid(n, 0))
        bk, b = const_int(prog, kid(n, 1))
        t = parse_type(node_qt(n.get("type", {}), where), prog.structs, where, allow_const=True)
        rk = kind_of(t)
        if rk is None or ak != rk or (op not in SHIFTS and bk != rk):
            raise RuntimeError(f"internal: constant {op} of {ak}, {bk} at {t}")
        r = const_binop(op, rk, a, b)
        if r is None:
            reject(f"constant initializer with undefined behaviour ({op} on {rk}, {line_of(n)})")
        return rk, r
    if k == "UnaryExprOrTypeTraitExpr":
        return "u64", sizeof_value(prog, n)
    reject(f"constant initializer outside the slice ({where}): literals, casts and arithmetic only")


CONST_BINOPS = {"+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^"}


def const_binop(op: str, k: str, a: int, b: int) -> int | None:
    """`a op b` at kind `k` as the core and the C library compute it
    (`Core/Int.lean` `binop`, `Lib/Std.lean` `shl`); None is undefined."""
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
        if op == ">>":
            return a >> b
        if signed and a < 0:
            return None
        return fit(a << b)
    if op in ("&", "|", "^"):
        m = 2 ** bits
        r = {"&": (a % m) & (b % m), "|": (a % m) | (b % m), "^": (a % m) ^ (b % m)}[op]
        return r - m if signed and r > hi else r
    return fit({"+": a + b, "-": a - b, "*": a * b}[op])


def union_decl(prog: Program, n: dict) -> None:
    """A union at file scope (C17 6.7.2.1), named or anonymous inside a
    typedef (`typedef union { ... } T;`). Its members: integer types (also
    through typedef and enum names), constant-length arrays of them, and
    structs of integer fields without padding (a named struct, or an
    anonymous one defined in the union: `struct { uint32_t low, high; } s;`).
    Every member starts at offset 0; the size is the largest member's
    rounded to the largest alignment (the pinned target's layout). A union
    value is its object representation (Lib/Std.lean "Unions"). Rejected:
    `_Bool`, bit-field, union, pointer and nested-array members, a struct
    member with padding or with non-integer fields, unnamed members (C11
    anonymous members), a flexible array."""
    name = n.get("name")
    where = f"union {name or '(anonymous)'}, {line_of(n)}"
    if name:
        check_name(name, "union")
    if not n.get("completeDefinition"):
        return
    members: dict[str, tuple] = {}
    size, align = 0, 1
    anon = None
    for f in n.get("inner", []):
        if f.get("kind") == "RecordDecl":
            if f.get("name") or f.get("tagUsed") != "struct":
                reject(f"nested {f.get('tagUsed')} definition in a union ({line_of(f)}): only an anonymous struct "
                       "type of a named member")
            anon = f
            continue
        if f.get("kind") != "FieldDecl":
            reject(f"{f.get('kind')} in a union ({line_of(f)}): an unnamed (anonymous) member")
        if not f.get("name"):
            reject(f"unnamed field ({line_of(f)})")
        check_name(f["name"], "field", file_scope=False)
        field_macro_clash(f["name"])
        if f.get("isBitfield"):
            reject(f"bit-field in a union ({f['name']}, {line_of(f)})")
        fw = f"union member {f['name']}, {line_of(f)}"
        fq = f.get("type", {}).get("qualType", "")
        if "(unnamed" in fq:
            if anon is None:
                raise RuntimeError(f"internal: anonymous struct member without its definition ({fw})")
            fields = [(g.get("name"), g) for g in anon.get("inner", [])]
            anon = None
            mem = union_struct_member(prog, fields, fw)
        else:
            if anon is not None:
                reject(f"anonymous struct without a member name in a union ({fw})")
            t = parse_type(node_qt(f["type"], fw), prog.structs, fw, allow_array=True)
            if kind_of(t):
                mem = ("int", kind_of(t))
            elif t[0] == "array" and kind_of(t[1]):
                mem = ("array", kind_of(t[1]), t[2])
            elif t[0] == "struct":
                fields = [(fn_, ("type", ft)) for fn_, ft in prog.structs[t[1]]]
                if any((t[1], i) in prog.bitfields for i in range(len(fields))):
                    reject(f"struct with a bit-field as a union member ({fw})")
                mem = union_struct_member(prog, fields, fw, t[1])
            else:
                reject(f"union member of type {fq} ({fw}): only integer types, arrays of them and structs of "
                       "integer fields")
        msize, malign = union_member_layout(mem)
        members[f["name"]] = mem
        size, align = max(size, msize), max(align, malign)
    if anon is not None:
        reject(f"anonymous struct without a member name in a union ({where})")
    if not members:
        raise RuntimeError(f"internal: an empty union ({where})")
    size = (size + align - 1) // align * align
    if size > MAX_TYPE_BYTES:
        reject(f"object size over {MAX_TYPE_BYTES} bytes ({where})")
    u = {"size": size, "align": align, "members": members}
    if name:
        if name in UNIONS:
            reject(f"union spelling union {name} for two union types ({where})")
        UNIONS[name] = u
    else:
        UNION_PENDING[n["id"]] = u


def union_struct_member(prog: Program, fields: list, where: str, tag: str | None = None) -> tuple:
    """A struct member of a union: integer fields, at the offsets of the
    pinned target's layout (each aligned to its size), padding between them
    and after the last allowed. Returns ("struct", {field: (kind, offset)},
    size, the struct's tag (None for an anonymous struct type, which no
    expression can use as a whole), [(offset, length)] of its padding)."""
    out, off, pads = {}, 0, []
    for fname, g in fields:
        if isinstance(g, tuple):
            t = g[1]
        else:
            if g.get("kind") != "FieldDecl" or not fname:
                reject(f"{g.get('kind')} in a struct member of a union ({where})")
            if g.get("isBitfield"):
                reject(f"bit-field in a union ({fname}, {where})")
            check_name(fname, "field", file_scope=False)
            field_macro_clash(fname)
            t = parse_type(node_qt(g["type"], where), prog.structs, where, allow_array=True)
        k = kind_of(t)
        if k is None:
            reject(f"struct member of a union with a field of type {t[0]} ({fname}, {where}): only integer fields")
        b = KIND_BITS[k] // 8
        if off % b:
            pads.append((off, b - off % b))
            off += b - off % b
        out[fname] = (k, off)
        off += b
    if not out:
        raise RuntimeError(f"internal: an empty struct ({where})")
    al = max(KIND_BITS[k] // 8 for k, _ in out.values())
    if off % al:
        pads.append((off, al - off % al))
        off += al - off % al
    return ("struct", out, off, tag, pads)


def union_member_layout(mem: tuple) -> tuple[int, int]:
    if mem[0] == "int":
        b = KIND_BITS[mem[1]] // 8
        return b, b
    if mem[0] == "array":
        b = KIND_BITS[mem[1]] // 8
        return b * mem[2], b
    return mem[2], max(KIND_BITS[k] // 8 for k, _ in mem[1].values())


def record(prog: Program, n: dict) -> None:
    if n.get("tagUsed") == "union":
        union_decl(prog, n)
        return
    if n.get("tagUsed") != "struct":
        reject(f"{n.get('tagUsed')} ({line_of(n)})")
    name = n.get("name")
    if not name:
        if not n.get("completeDefinition"):
            raise RuntimeError(f"internal: an incomplete anonymous struct ({line_of(n)})")
        # `typedef struct { ... } T;`: its typedef (next) names it.
        STRUCT_PENDING[n["id"]] = (prog, n)
        return
    check_name(name, "struct", own=True)
    if name in ANON_STRUCTS:
        reject(f"struct spelling struct {name} for two struct types ({line_of(n)}): a struct tag named like the "
               "typedef of an anonymous struct")
    STRUCT_TAGS.add(name)
    if not n.get("completeDefinition"):
        return   # a forward declaration; a use of an incomplete type does not compile
    if name in prog.structs:
        reject(f"struct {name} defined twice")
    record_fields(prog, n, name)


def record_fields(prog: Program, n: dict, name: str) -> None:
    """The fields of the complete struct `n`, recorded as `prog.structs[name]`."""
    if len(prog.structs) >= MAX_STRUCTS:
        reject(f"more than {MAX_STRUCTS} structs")
    fields = []
    for f in n.get("inner", []):
        if f.get("kind") == "RecordDecl":
            reject(f"nested struct definition ({line_of(f)})")
        if f.get("kind") != "FieldDecl":
            reject(f"{f.get('kind')} in a struct ({line_of(f)})")
        if not f.get("name"):
            reject(f"unnamed field ({line_of(f)})")
        check_name(f["name"], "field", file_scope=False, own=True)
        field_macro_clash(f["name"])
        fqt = node_qt(f["type"], f"field {f['name']}")
        if "*" in fqt and not f.get("isBitfield"):
            if not n.get("name"):
                reject(f"pointer field {f['name']} of an anonymous struct ({line_of(f)})")
            ft = unused_pointer_field(f, fqt)
        else:
            ft = parse_type(fqt, prog.structs, f"field {f['name']}", allow_array=True)
        if has_union(ft, prog.structs):
            reject(f"union as a struct member ({f['name']}, {line_of(f)})")
        if f.get("isBitfield"):
            if is_enum_type(f["type"]):
                reject(f"bit-field {f['name']} of enum type ({line_of(f)})")
            bf = bitfield(prog, f, ft)
            prog.bitfields[(name, len(fields))] = bf
            prog.bitfield_ids[f["id"]] = bf
        fields.append((f["name"], ft))
    prog.structs[name] = fields
    parse_type(f"struct {name}", prog.structs, f"struct {name}")   # the size bound


# The `id()`s of AST nodes the translation removes (`find_guards`): no
# check or analysis looks inside them.
SKIP_IDS: set[int] = set()


# The pointer fields of the program's structs (`unused_pointer_field`): decl id
# -> name.
PTR_FIELDS: dict[str, str] = {}


def unused_pointer_field(f: dict, qt: str):
    """A struct field of an object pointer type (`const char *zone;`) that no
    translated function uses: the struct is admitted with the field as a
    placeholder (`("ptrfield", qt)`: the value `.unit` in the record, the
    target's 8 bytes in its layout), and every use of the field is rejected
    (`FnCtx.e_member`, `place`, an initializer other than an omitted one,
    `check_tree`'s pointer conversions); a struct holding one is not a case
    type (`case_funcs`). Pointers to functions and to arrays, and qualified
    pointers, are rejected."""
    where = f"field {f['name']}, {line_of(f)}"
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_ ]*?( ?\*)+", qt):
        reject(f"pointer type {qt} ({where}): a pointer field must be an object pointer that is never used")
    PTR_FIELDS[f["id"]] = f["name"]
    return ("ptrfield", qt)


def check_ptr_fields(prog: Program, own: list) -> None:
    """No expression names a pointer field (`unused_pointer_field`): no read,
    write, `&`, `sizeof` or `->` of it, in any function or initializer, and
    no initializer list gives it a value (`ptr_field_init`)."""
    if not PTR_FIELDS:
        return
    stack = list(own)
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            m = re.fullmatch(r"(?:const )?struct (\w+)", x.get("type", {}).get("desugaredQualType",
                                                                            x.get("type", {}).get("qualType", "")))
            if x.get("kind") == "InitListExpr" and m and m.group(1) in prog.structs:
                for (fname, ft), c in zip(prog.structs[m.group(1)], x.get("inner", [])):
                    if ft[0] == "ptrfield":
                        ptr_field_init(c, fname)
            if x.get("kind") == "MemberExpr" and x.get("referencedMemberDecl") in PTR_FIELDS:
                reject(f"use of the pointer field {PTR_FIELDS[x['referencedMemberDecl']]} ({line_of(x)}): "
                       "a pointer field is admitted only if no function reads or writes it")
            stack.extend(v for k, v in x.items() if isinstance(v, (dict, list)) and k != "referencedMemberDecl")
        elif isinstance(x, list):
            stack.extend(x)


def ptr_field_init(c: dict, name: str) -> None:
    """An initializer of a pointer field: only an omitted one (`{a, b}` leaving
    the field out): an explicit one, even a null pointer, is a use."""
    if c.get("kind") != "ImplicitValueInitExpr":
        reject(f"use of the pointer field {name} ({line_of(c)}): an initializer of it")


def has_ptr_field(prog: Program, t) -> bool:
    if t[0] == "array":
        return has_ptr_field(prog, t[1])
    if t[0] == "struct":
        return any(ft[0] == "ptrfield" or has_ptr_field(prog, ft) for _, ft in prog.structs[t[1]])
    return False


def bitfield(prog: Program, f: dict, t) -> tuple[int, bool]:
    """A bit-field `T name : w` (C17 6.7.2.1): `T` is `signed int` or
    `unsigned int` (through typedef names too), `w` 1..32. Its value is held
    at `T`'s kind and every store wraps it to `w` bits (`bitfield_store`).
    A plain `int` bit-field (spelled without `signed`, also through a typedef
    name) is rejected: whether it is signed is implementation-defined
    (C17 6.7.2p5). Returns (w, signed)."""
    where = f"bit-field {f['name']}, {line_of(f)}"
    if t not in (("int",), ("integer", "u32")):
        reject(f"bit-field of type {f['type'].get('qualType')} ({where}): only signed int and unsigned int")
    if t == ("int",):
        b, e = f.get("range", {}).get("begin", {}), f.get("loc", {})
        b, e = b.get("expansionLoc", b), e.get("expansionLoc", e)
        if b.get("_file") != prog.src or "offset" not in b or "offset" not in e or \
                not re.search(r"\bsigned\b", prog.text[b["offset"]:e["offset"]]):
            reject(f"bit-field {f['name']} of plain int ({where}): its signedness is implementation-defined, "
                   "write signed int")
    w = [c for c in f.get("inner", []) if c.get("kind") == "ConstantExpr"]
    if len(w) != 1 or "value" not in w[0]:
        raise RuntimeError(f"internal: bit-field width ({where})")
    w = int(w[0]["value"])
    if not 1 <= w <= 32:
        raise RuntimeError(f"internal: bit-field width {w} ({where})")
    return w, t == ("int",)


def bitfield_store(bf: tuple[int, bool] | None, code: str) -> str:
    """`code` (of the field's kind, i32 or u32) as stored in a bit-field:
    unsigned modulo 2^w (C17 6.3.1.3p2), signed wrapped to w bits in two's
    complement (implementation-defined, 6.3.1.3p3: the pinned clang
    truncates)."""
    if bf is None or bf[0] == 32:
        return code
    w, signed = bf
    k = "i32" if signed else "u32"
    masked = f"(.bin .band {code} {lit_int(2 ** w - 1, k)})"
    if not signed:
        return masked
    sign = lit_int(2 ** (w - 1), k)
    return f"(.bin .sub (.bin .bxor {masked} {sign}) {sign})"


def bitfield_value(bf: tuple[int, bool] | None, z: int) -> int:
    """`bitfield_store` on a constant."""
    if bf is None:
        return z
    w, signed = bf
    z %= 2 ** w
    return z - 2 ** w if signed and z >= 2 ** (w - 1) else z


SIDE_EFFECTS = {"CallExpr", "CompoundAssignOperator"}


def sizeof_value(prog: Program, n: dict) -> int:
    """`sizeof(T)` or `sizeof expr` (C17 6.5.3.4): the size in bytes of the
    type (`layout`, the pinned target's: x86-64 LP64), an integer constant of
    type `size_t` (`unsigned long`). The operand is not evaluated (6.5.3.4p2)
    unless its type is a variable length array, which the slice rejects
    (`parse_type`); an operand with side effects (a call, an assignment,
    `++`/`--`) is rejected all the same, as is a type holding a bit-field
    (`layout` does not pack them) and `_Alignof`."""
    where = f"sizeof, {line_of(n)}"
    if n.get("name") != "sizeof":
        reject(f"sizeof and _Alignof: {n.get('name')} ({line_of(n)})")
    if n.get("type", {}).get("qualType") != "unsigned long":
        raise RuntimeError(f"internal: sizeof of type {n.get('type')} ({where})")
    if "argType" in n:
        if n.get("inner"):
            reject(f"sizeof of a variable length array ({where})")
        t = parse_type(node_qt(n["argType"], where), prog.structs, where, allow_array=True, allow_const=True,
                       allow_multi=True)
    else:
        x = kid(n, 0)
        stack = [x]
        while stack:
            y = stack.pop()
            if y.get("kind") in SIDE_EFFECTS or (y.get("kind") == "UnaryOperator" and y.get("opcode") in ("++", "--")) \
                    or (y.get("kind") == "BinaryOperator" and y.get("opcode") == "="):
                reject(f"sizeof of an expression with side effects ({where})")
            stack.extend(c for c in y.get("inner", []) if c)
        t = parse_type(node_qt(x.get("type", {}), where), prog.structs, where, allow_array=True, allow_const=True,
                       allow_multi=True)
    if has_bitfield(prog, t):
        reject(f"sizeof of a type with a bit-field ({where})")
    return sizeof(t, prog.structs)


def has_bitfield(prog: Program, t) -> bool:
    if t[0] == "array":
        return has_bitfield(prog, t[1])
    if t[0] == "struct":
        return any((t[1], i) in prog.bitfields or has_bitfield(prog, ft)
                   for i, (_, ft) in enumerate(prog.structs[t[1]]))
    return False


def signature(prog: Program, n: dict) -> Func:
    qt = n["type"]["qualType"]
    m = re.fullmatch(r"(.*?) ?\((.*)\)", qt)
    if not m:
        reject(f"function type {qt} ({n['name']})")
    ret_ptr = None
    if "*" in m.group(1):
        # `T *f(..., T *p)` returning its out-parameter (`ret_ptr_param`):
        # translated as a void function with copy-out.
        mode, ret_ptr = ptr_param_type_text(prog, m.group(1), f"result of {n['name']}")
        if mode != "out":
            reject(f"pointer type {m.group(1)} (result of {n['name']}): only T * returning an out-parameter")
        ret = ("void",)
    else:
        ret = parse_type(m.group(1), prog.structs, f"result of {n['name']}", allow_void=True)
    params = []
    modes: dict[str, str] = {}
    for p in n.get("inner", []):
        if p.get("kind") != "ParmVarDecl":
            continue
        if not p.get("name"):
            reject(f"unnamed parameter ({n['name']})")
        check_name(p["name"], "parameter", file_scope=False)
        where = f"parameter {p['name']}"
        pqt = node_qt(p["type"], where)
        if p.get("storageClass"):
            register_ok(prog, p, pqt, where, param=True)
        if "*" in pqt:
            mode, t = ptr_param_type(prog, p, pqt, where)
            modes[p["id"]] = mode
        else:
            # `const T x` by value: `T x` (the parameter object is const, so
            # clang rejects every write to it; the caller's argument is
            # converted to the unqualified `T`, C17 6.5.2.2p7).
            t = parse_type(pqt, prog.structs, where, allow_const=True)
        params.append((p["id"], p["name"], t))
    if m.group(2) not in ("void",) and len(params) != len(split_params(m.group(2))):
        reject(f"function type {qt} ({n['name']})")
    f = Func(n, ret, params, modes)
    f.ret_ptr_type = ret_ptr
    f.ret_ptr_type_text = m.group(1)
    return f


def split_params(s: str) -> list[str]:
    """The parameter types of a function type's parameter list (commas inside
    parentheses, as in a pointer to an array, do not split)."""
    out, depth, cur = [], 0, ""
    for c in s:
        if c == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
            continue
        depth += c in "([" 
        depth -= c in ")]"
        cur += c
    return out + [cur.strip()]


def register_ok(prog: Program, d: dict, qt: str, where: str, param: bool = False) -> None:
    """`register` (C17 6.7.1p6) on a block-scope object or a parameter is a
    hint with no meaning beyond forbidding its address, which clang rejects
    (`&x`: "address of register variable requested"); it is admitted on an
    object of an integer type or `_Bool` (also through typedef names) and
    otherwise ignored. Any other storage class, and `register` on an array,
    a struct, a union or a pointer, is rejected: the value of a `register`
    array (also a struct's or union's member array) is undefined when used
    (6.3.2.1p3), which clang compiles silently.

    A pointer parameter (`param`) may be `register` too: the pointer
    object is the parameter itself, whose address the slice never takes
    (`&p` is rejected as a pointer to a pointer, and clang rejects it for
    a `register` one); the pointer keeps the mode `ptr_param_type` gives
    it. A `register` pointer local stays rejected."""
    if d.get("storageClass") != "register":
        reject(f"storage class {d.get('storageClass')} ({where})")
    if param and "*" in qt and "[" not in qt:
        return
    t = parse_type(qt, prog.structs, where, allow_const=True) if "*" not in qt and "[" not in qt else None
    if t is None or not (kind_of(t) or t == ("bool",)):
        reject(f"register on an object of type {qt} ({where}): only on integer and _Bool objects")


def ptr_param_type(prog: Program, p: dict, qt: str, where: str):
    """A pointer parameter (README, "Out-parameters"): `T *p` an
    out-parameter, `const T *p` an in-parameter, `T` an integer type, `_Bool`
    or a struct (through typedef names too). An array parameter (`T a[n]`,
    adjusted to `T *`), a pointer to a pointer, to an array, to `void`, to a
    function, and a `restrict` or `volatile` pointer are rejected. `T *const
    p` and `const T *const p` are `T *p` and `const T *p`: the parameter
    itself is const, so clang rejects every assignment to it, and the slice
    never assigns a pointer parameter anyway (C17 6.7.3p5 makes the
    qualifier a property of the parameter object, not of the pointee).
    Returns (mode, the pointee's type)."""
    if qt.count("*") > 1:
        reject(f"pointer type {qt} ({where}): a pointer to a pointer")
    m = re.fullmatch(r"(.*?) ?\*(.*)", qt)
    if not m or m.group(2) not in ("", "const"):
        reject(f"pointer type {qt} ({where}): a qualified pointer or a pointer to an array or function")
    # `T a[n]` and `T a[]` are adjusted to `T *` (C17 6.7.6.3p7): told
    # apart by the declaration's text.
    loc = p.get("range", {})
    b, e = loc.get("begin", {}), loc.get("end", {})
    b, e = b.get("expansionLoc", b), e.get("expansionLoc", e)
    if b.get("_file") != prog.src or "offset" not in b or "offset" not in e:
        reject(f"pointer type {qt} ({where}): a parameter declared through a macro")
    if "[" in prog.text[b["offset"]:e["offset"] + e.get("tokLen", 0)]:
        reject(f"pointer type {qt} ({where}): an array parameter")
    base = m.group(1)
    mode = "out"
    if base.startswith("const "):
        mode, base = "in", base[len("const "):]
    base = desugar(base, where)
    if re.search(r"\b(const|volatile|restrict|_Atomic)\b", base) or base == "void":
        reject(f"pointer type {qt} ({where}): only T * and const T * with T an integer type, _Bool or a struct")
    t = parse_type(base, prog.structs, where)
    if t[0] == "union":
        reject(f"pointer to a union ({where})")
    return mode, t


# --- expressions ---------------------------------------------------------------------
# An expression's representation: ("int",), ("bool",) a `_Bool` value (core
# `bool`), ("pbool",) an `int`-typed truth value of a comparison, `!`, `&&` or
# `||` (core `bool`, `conv .i32` where used as an int), structs and arrays.


class Ex:
    """A translated expression: Lean text, representation, whether it contains
    a call, whether it may end abruptly (a call or an operation that can be
    undefined)."""

    def __init__(self, code: str, rep, call: bool = False, risky: bool = False, const: int | None = None,
                 ubonly: bool = False):
        self.code, self.rep, self.call, self.risky, self.const = code, rep, call, risky, const
        # Every "call" in it is a hoisted step of a walked pointer
        # (`FnCtx.walk_step`), which ends abruptly only by undefined
        # behaviour: its order against operations that also may only be
        # undefined is not observable.
        self.ubonly = ubonly


def merge(code: str, rep, parts: list[Ex], risky: bool = False) -> Ex:
    e = Ex(code, rep, any(p.call for p in parts), risky or any(p.risky for p in parts))
    e.ubonly = e.call and all(p.ubonly for p in parts if p.call)
    return e


def unsequenced(parts: list[Ex], where: str, n: dict) -> None:
    """C leaves the order of these operands unspecified (C17 6.5p3,
    6.5.2.2p10, 6.7.9p23); reject when it could change the outcome: a call
    (which may abort, never return, or be undefined) next to another call or
    next to an operation that may be undefined."""
    calls = [p for p in parts if p.call and not p.ubonly]
    if len(calls) > 1:
        reject(f"unsequenced calls ({where}, {line_of(n)}): the evaluation order is unspecified")
    if calls and any(p.risky for p in parts if p is not calls[0]):
        reject(f"unsequenced call and operation that may fail ({where}, {line_of(n)}): "
               "the evaluation order is unspecified")


def as_int(e: Ex) -> str:
    # A `_Bool` operand is promoted to int (C17 6.3.1.1p2). Where clang's AST
    # carries no cast for it, as for an array index (`a[b]` is `*(a + b)`,
    # 6.5.2.1p2, whose `+` promotes `b`), the promotion is made here.
    if e.rep in (("pbool",), ("bool",)):
        return f"(.conv .i32 {e.code})"
    if e.rep == ("int",):
        return e.code
    raise RuntimeError(f"internal: {e.rep} used as int")


def as_kind(e: Ex, k: str) -> str:
    """`e` as a value of integer kind `k`. clang's AST makes every promotion
    and usual arithmetic conversion an explicit cast, so `e` is of kind `k`
    already, except a `_Bool` or truth value promoted to int (`as_int`)."""
    if k == "i32":
        return as_int(e)
    if kind_of(e.rep) == k:
        return e.code
    raise RuntimeError(f"internal: {e.rep} used as {k}")


def as_any_int(e: Ex) -> str:
    """`e` as an integer of its own kind (a shift count, an index: the core
    reads any kind there)."""
    k = kind_of(e.rep)
    return e.code if k else as_int(e)


def as_cond(e: Ex) -> str:
    if e.rep in (("pbool",), ("bool",)):
        return e.code
    if kind_of(e.rep):
        return f"(.toBool {e.code})"
    if e.rep == ("double",):
        reject("a double used as a condition (floating-point to boolean conversion)")
    raise RuntimeError(f"internal: {e.rep} used as a condition")


def lit_int(z: int, k: str = "i32") -> str:
    return f"(.lit (.int .{k} {z}))" if z >= 0 else f"(.lit (.int .{k} ({z})))"


def literal_value(x: dict, mod: int) -> int | None:
    """The value of an integer literal under parentheses and unary `-`/`+`,
    computed modulo `mod` (an unsigned literal's type), else None."""
    if x.get("kind") == "ParenExpr":
        return literal_value(kid(x, 0), mod)
    if x.get("kind") == "UnaryOperator" and x.get("opcode") in ("-", "+"):
        z = literal_value(kid(x, 0), mod)
        return None if z is None else (-z if x["opcode"] == "-" else z) % mod
    if x.get("kind") == "IntegerLiteral":
        return int(x["value"]) % mod
    return None


def literal_narrowing(n: dict, to_kind: str, unsigned_ok: bool = False, fits_bits: int | None = None) -> None:
    """Reject the implicit conversion (`n`, an ImplicitCastExpr) of an integer
    literal, possibly negated or parenthesised, whose type is not `int` to a
    signed type that cannot represent every value of the literal's type:
    `return 0x80000000;`, `f(1u)`, `return 2147483648;`, `int m =
    -2147483648;`. A literal too large for `int` silently has another type
    (C17 6.4.4.1p5), and the conversion back is implementation-defined; such a
    program says what it means with an explicit cast (or `INT_MIN`).

    With `unsigned_ok` (a constant initializer, `const_int`, or the whole
    initializer or assigned value of an object, `FnCtx.init`, there with
    `fits_bits` the target's width: the value must fit in it), a literal of an
    unsigned type is admitted: `static const int32_t m = 0x80000000;` is
    INT32_MIN, the conversion implementation-defined (C17 6.3.1.3p3) and
    fixed by the pin to wrap modulo 2^N, as the folder computes it (the
    pinned clang does not warn); a literal of a wider signed type stays
    rejected (`static const int m = 2147483648;`: clang warns that the value
    changes, -Wconstant-conversion)."""
    if n.get("kind") != "ImplicitCastExpr" or to_kind[0] != "i":
        return
    x = kid(n, 0)
    while x.get("kind") == "ParenExpr" or (x.get("kind") == "UnaryOperator" and x.get("opcode") in ("-", "+")):
        x = kid(x, 0)
    if x.get("kind") != "IntegerLiteral":
        return
    qt = x.get("type", {}).get("qualType")
    if qt == "int" or qt not in INT_KINDS:
        return
    if unsigned_ok and INT_KINDS[qt][0] == "u":
        if fits_bits is None:
            return
        # The value, its unary operators applied in the literal's type (C17
        # 6.3.1.3p2), must fit in N bits: then the conversion only
        # reinterprets the bit pattern, and the pinned clang does not warn
        # (`int x = 0x100000000u;` and `int16_t s = 0x18000u;` change the
        # value: -Wconstant-conversion).
        lo, hi = kind_range(INT_KINDS[qt])
        z = literal_value(kid(n, 0), hi + 1)
        if z is not None and z < 2 ** fits_bits:
            return
    lo, hi = kind_range(INT_KINDS[qt])
    tlo, thi = kind_range(to_kind)
    if lo < tlo or hi > thi:
        reject(f"integer literal of type {qt} converted to {n['type']['qualType']} ({line_of(n)}): "
               "write an explicit cast")


def binop_code(op: str, a: str, b: str) -> str:
    """`a op b` in the core. `<<` is C's (C17 6.5.7p4: undefined for a count
    outside 0..N-1, and for a signed left operand that is negative or whose
    result is not representable), not the core's `shl` (C++20's, defined on
    negative values): the C library entry `c::shl` (`Lib/Std.lean`)."""
    if op == "shl":
        return f'(.lib "c::shl" [{a}, {b}])'
    return f"(.bin .{op} {a} {b})"


def conv_to(k: str, from_k: str, code: str) -> str:
    return code if k == from_k else f"(.conv .{k} {code})"


# The compiler builtins of the slice: name -> (C library entry, the core kind
# of its parameter, `unsigned int`, `unsigned long` or `unsigned long long`).
BUILTINS = {"__builtin_clz": ("c::clz", "u32"), "__builtin_clzl": ("c::clz", "u64"),
            "__builtin_clzll": ("c::clz", "u64"), "__builtin_ctz": ("c::ctz", "u32"),
            "__builtin_ctzl": ("c::ctz", "u64"), "__builtin_ctzll": ("c::ctz", "u64")}

# The checked-arithmetic builtins (`builtin_overflow`): the C library entry.
OVERFLOW_BUILTINS = {"__builtin_add_overflow": "c::add_overflow", "__builtin_sub_overflow": "c::sub_overflow",
                     "__builtin_mul_overflow": "c::mul_overflow"}

ARITH = {"*": "mul", "/": "div", "%": "rem", "+": "add", "-": "sub", ">>": "shr", "<<": "shl",
         "&": "band", "^": "bxor", "|": "bor"}
RISKY_ARITH = {"*", "/", "%", "+", "-", ">>", "<<"}
SHIFTS = {"<<", ">>"}
CMP = {"<": "lt", ">": "gt", "<=": "le", ">=": "ge", "==": "eq", "!=": "ne"}


class FnCtx:
    def __init__(self, prog: Program, fn: Func):
        self.prog, self.fn = prog, fn
        self.slots: dict[str, int] = {}
        for i, (pid, _, _) in enumerate(fn.params):
            self.slots[pid] = i
        self.next = len(fn.params)
        self.decl_types: dict[str, tuple] = {pid: t for pid, _, t in fn.params}
        # The mutable globals: slots after the parameters (`global_uses`).
        for g in fn.gparams:
            self.slots[g] = self.next
            self.decl_types[g] = prog.mglobals[g][1]
            self.next += 1
            fn.frame += sizeof(prog.mglobals[g][1], prog.structs)
        # The presence flags of the test-and-write parameters (`Func.tw`).
        for pid in fn.tw:
            self.slots["present:" + pid] = self.next
            self.next += 1
            fn.frame += 1
        # Out-parameter calls of the statement being translated (`out_call`):
        # the statements run before it, and whether a call may be hoisted
        # there (it is not in a loop condition or a conditional operand).
        self.hoisted: list[str] = []
        self.hoist_ok = False
        # Translating the controlling expression of an `if`, `switch`,
        # `while` or `for` (`Stmts.cond_parts`): an assignment `x = e` may
        # be hoisted there (`e_assign`); in a loop's (`loop_cond`) calls with
        # out-parameters and compound assignments may not.
        self.cond_assign = False
        self.loop_cond = False
        # Translating the right operand of `&&`/`||` in a controlling
        # expression (`e_logical`): it runs in its own branch, so an
        # assignment may be hoisted into it, but nothing else may (calls
        # with out-parameters, compound assignments, steps of walked
        # pointers and overflow builtins stay rejected there).
        self.cond_rhs = False
        # (root decl id, the argument node that may mention it) per
        # out-argument of the hoisted calls (`check_out_roots`).
        self.out_roots: list[tuple[str, int]] = []
        # The conversions that are a whole initializer or assigned value
        # (`init`): there an unsigned literal may convert to a signed type.
        self.assigned_literals: set[int] = set()
        # `*p++` admitted as an assigned place (`place`): only the target
        # of a statement `E = e;` (`Stmts.s_binary`), whose place is
        # translated once.
        self.step_place = False

    def ptr_param(self, n: dict) -> str | None:
        """The decl id of the pointer parameter `n` reads (`p`, through
        parentheses, the lvalue-to-rvalue conversion and an admitted cast
        `(T *)p`, `cast_away`), else None."""
        n = strip_cast_away(self.fn, n)
        if n.get("kind") == "ImplicitCastExpr" and n.get("castKind") == "LValueToRValue":
            n = strip_paren(kid(n, 0))
        if n.get("kind") == "DeclRefExpr":
            d = n.get("referencedDecl", {}).get("id")
            if d in self.fn.modes:
                return d
        return None

    def walk_index(self, i: Ex, n: dict) -> str:
        """An index or offset `i` added to a walked pointer's `i128`
        offset: of any integer kind but `unsigned __int128`, whose values
        above the `i128` range would wrap in the conversion (an index that
        large is outside every object, undefined in C)."""
        if kind_of(i.rep) == "u128":
            reject(f"unsigned __int128 index of a walked pointer ({line_of(n)})")
        return as_any_int(i)

    def walk_step(self, d: str, step: dict) -> str:
        """`*p++`, `*++p`, `*p--`, `*--p` of the walked pointer parameter `d`
        (`step` the `++`/`--` node): the new offset (checked to lie in
        `0..len`, `c::ptr_off`) is stored before the rest of the statement
        and the element at the old (postfix) or new (prefix) offset is
        returned, a Lean Expr and Place. Sound as `e_compound` is: not
        conditional (`hoist_ok`, not in a loop condition), `p` named
        nowhere else in the statement (`out_roots`: modifying `p` and
        reading it unsequenced is undefined, C17 6.5p2), and the caller
        treats it as a call for `unsequenced`."""
        if not self.hoist_ok or self.loop_cond or self.cond_rhs:
            reject(f"*p++ of a walked pointer in a loop condition, a conditional operand or a comma operand "
                   f"({line_of(step)})")
        s = self.slots[d]
        tmp = self.next
        self.next += 1
        if self.next > MAX_LOCALS:
            reject(f"more than {MAX_LOCALS} locals in {self.fn.name}")
        self.fn.nlocals += 1
        self.fn.frame += 16
        delta = 1 if step["opcode"] == "++" else -1
        new = ptr_off(f"(.field (.var {s}) 0)", f'(.bin .add (.field (.var {s}) 1) {lit_int(delta, "i128")})')
        if step.get("isPostfix"):
            self.hoisted.append(f"(.decl {tmp} (.field (.var {s}) 1))")
            self.hoisted.append(f"(.assign (.field (.var {s}) 1) {new})")
        else:
            self.hoisted.append(f"(.decl {tmp} {new})")
            self.hoisted.append(f"(.assign (.field (.var {s}) 1) (.var {tmp}))")
        self.out_roots.append((d, id(step)))
        return f"(.index (.field (.var {s}) 0) (.var {tmp}))"

    def walk_move(self, d: str, op: str, k: Ex | None, n: dict) -> str:
        """`p++;`, `p--;` (also prefix), `p += k;`, `p -= k;` as a statement
        of the walked pointer parameter `d`: the new offset, checked to lie
        in `0..len` (`c::ptr_off`, C17 6.5.6p8)."""
        s = self.slots[d]
        delta = lit_int(1 if op in ("++", "+=") else -1, "i128") if k is None else \
            f"(.conv .i128 {self.walk_index(k, n)})"
        if k is not None and op == "-=":
            delta = f"(.neg {delta})"
        return f"(.assign (.field (.var {s}) 1) {ptr_off(f'(.field (.var {s}) 0)', f'(.bin .add (.field (.var {s}) 1) {delta})')})"

    def walked_elem(self, d: str, idx: str | None = None) -> str:
        """The element of the walked pointer parameter `d` at its offset
        (plus the index `idx`, any integer kind): a Lean Expr and Place
        alike; the core's `seq` indexing makes it `ub` outside the array."""
        s = self.slots[d]
        off = f"(.field (.var {s}) 1)"
        if idx is not None:
            off = f"(.bin .add {off} (.conv .i128 {idx}))"
        return f"(.index (.field (.var {s}) 0) {off})"

    def sub_scope(self, ok: bool, f):
        """Run `f` with hoisting allowed only if `ok` and it was."""
        saved = self.hoist_ok
        self.hoist_ok = saved and ok
        try:
            return f()
        finally:
            self.hoist_ok = saved

    def new_slot(self, decl_id: str, t) -> int:
        s = self.next
        self.next += 1
        if self.next > MAX_LOCALS:
            reject(f"more than {MAX_LOCALS} locals in {self.fn.name}")
        self.slots[decl_id] = s
        self.decl_types[decl_id] = t
        self.fn.frame += sizeof(t, self.prog.structs)
        self.fn.nlocals += 1
        return s

    def ty(self, n: dict, allow_void: bool = False):
        where = f"{n.get('kind')}, {line_of(n)}"
        # An expression's type is `const` where it designates a const object;
        # clang rejects every write to one.
        return parse_type(node_qt(n.get("type", {}), where), self.prog.structs, where, allow_array=True,
                          allow_void=allow_void, allow_const=True, allow_multi=True)

    # -- rvalues --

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

    def e_int(self, n):
        qt = n.get("type", {}).get("qualType")
        if qt not in INT_KINDS:
            reject(f"integer literal of type {qt} ({line_of(n)})")
        k = INT_KINDS[qt]
        z = int(n["value"])
        lo, hi = kind_range(k)
        if not lo <= z <= hi:
            raise RuntimeError(f"internal: literal {z} outside {qt}")
        check_literal_token(self.prog, n, z)
        return Ex(lit_int(z, k), int_type(k), const=z)

    def e_float(self, n):
        """A `double` literal: clang's value, as the binary64 bit pattern (Python's
        float is binary64, round to nearest even, as clang's parse)."""
        qt = n.get("type", {}).get("qualType")
        if qt != "double":
            reject(f"floating literal of type {qt} ({line_of(n)})")
        import struct
        bits = struct.unpack("<Q", struct.pack("<d", float(n["value"])))[0]
        return Ex(f"(.lit (.f64 {bits}))", ("double",))

    def e_char(self, n):
        """A character constant: an `int` (C17 6.4.4.4p10), its value the
        character's code (the raw gate admits one plain ASCII character or a
        simple escape); the token is checked to denote that value."""
        z = char_const(self.prog, n)
        return Ex(lit_int(z, "i32"), int_type("i32"), const=z)

    def e_ref(self, n):
        d = n.get("referencedDecl", {})
        if d.get("kind") == "EnumConstantDecl":
            # An enumeration constant: an `int` constant (`enum_decl`).
            z = enum_const(d, n)
            return Ex(lit_int(z), ("int",), const=z)
        if d.get("kind") not in ("VarDecl", "ParmVarDecl"):
            if d.get("kind") == "FunctionDecl":
                reject(f"function designator outside a call ({d.get('name')}, {line_of(n)})")
            reject(f"reference to a {d.get('kind')} ({line_of(n)})")
        if d["id"] in self.prog.globals:
            _, t, gname, _ = self.prog.globals[d["id"]]
            return Ex(f"(.lit {gname})", t)
        if d["id"] not in self.slots:
            reject(f"reference to {d.get('name')} outside the function's locals ({line_of(n)})")
        if d["id"] in self.fn.modes:
            raise RuntimeError(f"internal: pointer parameter {d.get('name')} read as a value ({line_of(n)})")
        t = self.decl_types[d["id"]]
        return Ex(f"(.var {self.slots[d['id']]})", t)

    def e_cast(self, n):
        ck = n["castKind"]
        inner = kid(n, 0)
        if self.ptr_param(n) is not None:
            raise RuntimeError(f"internal: a pointer parameter read outside *p, p->f or an argument ({line_of(n)})")
        if ck == "ArrayToPointerDecay":
            reject(f"array decaying to a pointer outside indexing ({line_of(n)})")
        if ck == "FunctionToPointerDecay":
            reject(f"function designator outside a call ({line_of(n)})")
        if ck == "BuiltinFnToFnPtr":
            raise RuntimeError(f"internal: a builtin outside a call ({line_of(n)})")
        if ck == "ToVoid":
            reject(f"cast to void inside an expression ({line_of(n)}): only as a statement, (void)e;")
        if ck == "PointerToBoolean" and id(strip_paren(inner)) in RET_PTR_CALLS:
            return self.expr(inner)   # a null test of `g(...)` (`ret_ptr_calls`): its presence bit
        to = self.ty(n)
        e = self.expr(inner)
        if ck in ("LValueToRValue", "NoOp"):
            return e
        if ck == "IntegralCast":
            # C17 6.3.1.3: to an unsigned type modulo 2^N; to a signed type
            # that cannot represent the value, implementation-defined: the
            # pinned clang wraps modulo 2^N, as the core's `conv` does.
            k = kind_of(to)
            if k is None:
                reject(f"integer conversion to {n['type']['qualType']} ({line_of(n)})")
            if id(n) in self.assigned_literals:
                literal_narrowing(n, k, unsigned_ok=True, fits_bits=int(k[1:]))
            else:
                literal_narrowing(n, k)
            if e.rep in (("bool",), ("pbool",)):
                if e.rep == ("pbool",) and k == "i32":
                    return e
                return merge(f"(.conv .{k} {e.code})", to, [e])
            j = kind_of(e.rep)
            if j is None:
                raise RuntimeError(f"internal: integer conversion of {e.rep}")
            return merge(conv_to(k, j, e.code), to, [e])
        if ck == "IntegralToFloating":
            # C17 6.3.1.4p2: the nearest double (round to nearest even; every
            # integer kind of the slice is exact or rounds, never undefined).
            if to != ("double",):
                reject(f"conversion to {n['type']['qualType']} ({line_of(n)})")
            if e.rep in (("bool",), ("pbool",)):
                e = merge(f"(.conv .i32 {e.code})", ("int",), [e])
            if kind_of(e.rep) is None:
                raise RuntimeError(f"internal: integer to double of {e.rep}")
            return merge(f'(.lib "c::f64::of_int" [{e.code}])', to, [e])
        if ck == "FloatingToIntegral":
            # C17 6.3.1.4p1: truncation toward zero; a value the integer type
            # cannot represent (or an infinity, a NaN) is undefined.
            k = kind_of(to)
            if k is None or e.rep != ("double",):
                reject(f"conversion to {n['type']['qualType']} ({line_of(n)})")
            return merge(f'(.lib "c::f64::to_int" [{e.code}, {lit_int(0, k)}])', to, [e], risky=True)
        if ck == "IntegralToBoolean":
            if to != ("bool",):
                reject(f"conversion to {n['type']['qualType']} ({line_of(n)})")
            return merge(f"(.toBool {e.code})" if kind_of(e.rep) else e.code, ("bool",), [e])
        raise RuntimeError(f"internal: unhandled cast {ck}")

    def e_unary(self, n):
        op = n["opcode"]
        if op in ("++", "--"):
            return self.e_incdec(n)
        if op == "*" and walk_step_of(self.fn, kid(n, 0)) is not None:
            step = strip_paren(kid(n, 0))
            return Ex(self.walk_step(walk_step_of(self.fn, step), step), self.decl_types[walk_step_of(self.fn, step)],
                      call=True, risky=True, ubonly=True)
        if op == "*":
            d = self.ptr_param(kid(n, 0))
            if d is None:
                raise RuntimeError(f"internal: * of other than a pointer parameter ({line_of(n)})")
            if d in self.fn.walked:
                return Ex(self.walked_elem(d), self.decl_types[d], risky=True)
            return Ex(f"(.var {self.slots[d]})", self.decl_types[d])
        e = self.expr(kid(n, 0))
        if op == "!":
            return merge(f"(.lnot {as_cond(e)})", ("pbool",), [e])
        # - + ~ on the promoted operand (clang's AST carries the promotion):
        # negation overflows only on a signed kind, unsigned negation wraps.
        t = self.ty(n)
        k = kind_of(t)
        if k is None:
            reject(f"operator {op} at type {n['type']['qualType']} ({line_of(n)})")
        if op == "-":
            if e.const is not None and not e.call and not e.risky and kind_of(e.rep) == k:
                # The negation of a constant (`-1`): it fails only if `-z`
                # is outside `k` (`-INT_MIN`); otherwise it is a constant
                # that cannot fail, so `-1 - f(x)` has one operand that may
                # end abruptly, the call (`unsequenced`).
                lo, hi = kind_range(k)
                z = -e.const if k[0] == "i" else (-e.const) % (hi + 1)
                if lo <= z <= hi:
                    return Ex(f"(.neg {e.code})", t, const=z)
            return merge(f"(.neg {as_kind(e, k)})", t, [e], risky=True)
        if op == "+":
            return Ex(as_kind(e, k), t, e.call, e.risky, ubonly=e.ubonly)
        if op == "~":
            return merge(f"(.bnot {as_kind(e, k)})", t, [e])
        raise RuntimeError(f"internal: unary {op}")

    def e_comma(self, n) -> Ex:
        """`a, b` inside an expression (C17 6.5.17): `a` is evaluated and
        discarded (a `(void)` cast on it is dropped), then `b`, whose value is
        the result; a sequence point lies between. The core has no sequencing
        expression; a record's fields are evaluated left to right
        (`evalList`), so `(a, b)` is field 1 of the record of the two. No call
        with out-parameters may be hoisted out of either operand (it would
        run before `a`)."""
        left = strip_paren(kid(n, 0))
        if left.get("kind") == "CStyleCastExpr" and left.get("castKind") == "ToVoid":
            left = kid(left, 0)
        a = self.sub_scope(False, lambda: self.expr(left))
        b = self.sub_scope(False, lambda: self.expr(kid(n, 1)))
        return merge(f'(.field (.mkRecord "$comma" [{a.code}, {b.code}]) 1)', b.rep, [a, b])

    def e_binary(self, n):
        op = n["opcode"]
        if op == ",":
            return self.e_comma(n)
        if op == "=":
            return self.e_assign(n)
        if id(n) in self.fn.ptr_exprs:
            return self.e_ptr_cmp(n)
        if id(n) in RET_NULL_TESTS:
            # `g(...) == NULL` / `!= NULL` (`ret_ptr_calls`): the call's
            # presence bit; the null constant is not evaluated (no effect).
            e = self.expr(kid(n, RET_NULL_TESTS[id(n)]))
            return merge(f"(.lnot {e.code})" if op == "==" else e.code, ("pbool",), [e])
        if op in ("&&", "||") and self.cond_assign and self.hoist_ok:
            return self.e_logical(n)
        a = self.expr(kid(n, 0))
        # The right operand of && and || runs conditionally: no call there
        # may be hoisted.
        b = self.sub_scope(op not in ("&&", "||"), lambda: self.expr(kid(n, 1)))
        if op in ("&&", "||"):
            # Sequenced: the right operand runs only after the left (C17 6.5.13p4).
            c = "land" if op == "&&" else "lor"
            return merge(f"(.{c} {as_cond(a)} {as_cond(b)})", ("pbool",), [a, b])
        unsequenced([a, b], f"operands of {op}", n)
        if op in CMP and self.ty(kid(n, 0)) == ("double",):
            # IEEE quiet comparisons (C17 annex F.9.3): false on a NaN, != true.
            if self.ty(kid(n, 1)) != ("double",):
                reject(f"comparison {op} of double and {kid(n, 1)['type']['qualType']} ({line_of(n)})")
            return merge(f'(.lib "c::f64::{CMP[op]}" [{a.code}, {b.code}])', ("pbool",), [a, b])
        if op in ARITH and self.ty(n) == ("double",):
            # IEEE binary64 + - * / (annex F.3): never undefined.
            if op not in ("+", "-", "*", "/"):
                raise RuntimeError(f"internal: {op} on double")
            return merge(f'(.lib "c::f64::{ARITH[op]}" [{a.code}, {b.code}])', ("double",), [a, b])
        if op in CMP:
            # The usual arithmetic conversions are explicit casts in clang's
            # AST: both operands have one type.
            k = kind_of(self.ty(kid(n, 0)))
            if k is None or kind_of(self.ty(kid(n, 1))) != k:
                reject(f"comparison {op} of {kid(n, 0)['type']['qualType']} and "
                       f"{kid(n, 1)['type']['qualType']} ({line_of(n)})")
            return merge(f"(.cmp .{CMP[op]} {as_kind(a, k)} {as_kind(b, k)})", ("pbool",), [a, b])
        if op in ARITH:
            t = self.ty(n)
            k = kind_of(t)
            if k is None:
                reject(f"operator {op} at type {n['type']['qualType']} ({line_of(n)})")
            if op in SHIFTS:
                # The operands are promoted separately (C17 6.5.7p3): the count
                # may be of any kind.
                return merge(binop_code(ARITH[op], as_kind(a, k), as_any_int(b)), t, [a, b], risky=True)
            return merge(f"(.bin .{ARITH[op]} {as_kind(a, k)} {as_kind(b, k)})", t, [a, b],
                         risky=op in RISKY_ARITH)
        raise RuntimeError(f"internal: binary {op}")

    def ptr_offset(self, n: dict) -> Ex:
        """The offset (`i128`) of a pointer expression `ptr_form` of a
        walked pointer or an end pointer: `p` its offset, `p + k` and
        `p - k` the offset formed and checked (`c::ptr_off`, C17 6.5.6p8),
        `end` its slot."""
        form = ptr_form(self.fn, n)
        if form[0] == "end":
            return Ex(f"(.var {self.slots[form[2]]})", int_type("i128"))
        s = self.slots[form[1]]
        if form[2] is None:
            return Ex(f"(.field (.var {s}) 1)", int_type("i128"))
        k = self.expr(form[2])
        delta = f"(.conv .i128 {self.walk_index(k, n)})"
        if form[4] < 0:
            delta = f"(.neg {delta})"
        return merge(ptr_off(f"(.field (.var {s}) 0)", f"(.bin .add (.field (.var {s}) 1) {delta})"),
                     int_type("i128"), [k], risky=True)

    def e_ptr_cmp(self, n):
        """A comparison or difference of pointers into one array, one of
        them an end pointer (`end_pointers`): of their offsets. A
        difference is `ptrdiff_t` (`long`); the offsets lie in `0..len`,
        so it is representable (C17 6.5.6p9)."""
        a, b = self.ptr_offset(kid(n, 0)), self.ptr_offset(kid(n, 1))
        op = n["opcode"]
        unsequenced([a, b], f"operands of {op}", n)
        if op in CMP:
            return merge(f"(.cmp .{CMP[op]} {a.code} {b.code})", ("pbool",), [a, b])
        t = self.ty(n)
        if kind_of(t) != "i64":
            raise RuntimeError(f"internal: pointer difference of type {n['type']['qualType']}")
        return merge(f"(.conv .i64 (.bin .sub {a.code} {b.code}))", t, [a, b])

    def e_logical(self, n):
        """`A && B` or `A || B` in a controlling expression where hoisting
        is allowed (`cond_assign`, not a conditional operand): C17 6.5.13p4
        and 6.5.14p4 sequence `A` before `B` and evaluate `B` only if `A`
        does not decide the result. `A`'s hoisted statements run before the
        rest of the expression, as they would without the operator. If `B`
        holds an assignment (`e_assign`, the only thing that may be hoisted
        out of it: `cond_rhs`), the operator becomes statements: `decl t
        A; if (t) { B's assignments; t = B }` (for `||`, `if (!t)`), and
        its value is `t`: the assignments run exactly when C runs `B`.
        The roots of the assignments in each operand are checked within
        that operand only (`check_roots`: a mention in the other operand is
        sequenced by the operator), then within the whole expression outside
        this operator (`out_roots` with this node allowed: outside it the
        operands are unsequenced against the rest)."""
        op = n["opcode"]
        saved_roots = self.out_roots
        self.out_roots = []
        try:
            a = self.expr(kid(n, 0))
            ra = self.out_roots
            check_roots(self.fn, kid(n, 0), ra, n)
            saved = (self.hoisted, self.cond_rhs)
            self.hoisted, self.out_roots, self.cond_rhs = [], [], True
            try:
                b = self.expr(kid(n, 1))
                pre_b, rb = self.hoisted, self.out_roots
            finally:
                self.hoisted, self.cond_rhs = saved
            check_roots(self.fn, kid(n, 1), rb, n)
        finally:
            self.out_roots = saved_roots
        self.out_roots += [(r, id(n)) for r, _ in ra + rb]
        c = "land" if op == "&&" else "lor"
        if not pre_b:
            return merge(f"(.{c} {as_cond(a)} {as_cond(b)})", ("pbool",), [a, b])
        tmp = self.next
        self.next += 1
        if self.next > MAX_LOCALS:
            reject(f"more than {MAX_LOCALS} locals in {self.fn.name}")
        self.fn.nlocals += 1
        self.fn.frame += 1
        run_b = "(.block [" + ", ".join(pre_b + [f"(.assign (.var {tmp}) {as_cond(b)})"]) + "])"
        self.hoisted.append(f"(.decl {tmp} {as_cond(a)})")
        self.hoisted.append(f"(.ite (.var {tmp}) {run_b} .skip)" if op == "&&"
                            else f"(.ite (.var {tmp}) .skip {run_b})")
        e = merge(f"(.var {tmp})", ("pbool",), [a, b])
        e.call = e.risky = True
        e.ubonly = False
        return e

    def e_assign(self, n):
        """`x = e` inside the controlling expression of an `if`, `switch`,
        `while` or `for` (`if ((x = f(y)) != 0)`, `while ((c = next()) >
        0)`), not in a conditional operand (`&&`/`||` right, `?:` branches,
        a comma operand): `e` is evaluated, converted to `x`'s type (an
        integer type or `_Bool`) and stored, into a fresh temporary and then
        `x`, before the rest of the expression, whose value is the
        temporary: the value of `x` after the assignment (C17 6.5.16p3). A
        loop's runs before each test (`Stmts.cond_parts`). Sound as
        `e_compound` is: the place's root is named nowhere else in the
        expression but in `e` (`out_roots`: modifying an object and reading
        it unsequenced is undefined, C17 6.5p2), and as an operand the
        assignment counts as a call for `unsequenced`."""
        if not (self.cond_assign and self.hoist_ok):
            reject(f"assignment inside an expression ({line_of(n)}): side effects only as statements, and "
                   "as the controlling expression of if, switch, while or for outside a conditional operand")
        lhs = kid(n, 0)
        if union_access(self, lhs) is not None or union_whole(lhs) is not None:
            reject(f"assignment to a union member inside an expression ({line_of(n)}): only as a statement")
        p, _, t, ix = place(self, lhs)
        if not (kind_of(t) or t == ("bool",)):
            reject(f"assignment of {n['type']['qualType']} inside an expression ({line_of(n)}): "
                   "only of an integer or _Bool object")
        e = self.init(kid(n, 1), t)
        if ix and e.call:
            reject(f"unsequenced call and operation that may fail (assignment to an element, {line_of(n)}): "
                   "the evaluation order is unspecified")
        code = bitfield_store(place_bitfield(self, lhs), e.code)
        tmp = self.next
        self.next += 1
        if self.next > MAX_LOCALS:
            reject(f"more than {MAX_LOCALS} locals in {self.fn.name}")
        self.fn.nlocals += 1
        self.fn.frame += sizeof(t, self.prog.structs)
        self.hoisted.append(f"(.decl {tmp} {code})")
        self.hoisted.append(f"(.assign {p} (.var {tmp}))")
        self.out_roots.append((place_root(lhs), id(n)))
        return Ex(f"(.var {tmp})", t, call=True, risky=True)

    def e_compound(self, n):
        """`E1 op= E2` inside an expression (`a += (b >>= 2)`, `x = (t[i] *= 3)`):
        the assignment runs, into a fresh temporary, before the rest of its
        statement (`Stmts.hoisting`, as a call with out-parameters does), and
        its value is the temporary: the value of `E1` after the assignment
        (C17 6.5.16p3), converted back to `E1`'s type and wrapped to a
        bit-field's width. Sound because the order is not observable: the
        hoisted assignment is not conditional (`hoist_ok`: not in a loop
        condition, a `&&`/`||` right operand, a `?:` branch or a comma
        operand), the object it modifies is named nowhere else in the
        statement (`out_roots`: modifying an object and reading or modifying
        it unsequenced is undefined, C17 6.5p2, and clang's -Wunsequenced
        misses array elements and fields), and as an operand it counts as a
        call for `unsequenced` (it may be undefined, and its effect has moved
        before every sibling)."""
        lhs = strip_paren(kid(n, 0))
        if lhs.get("kind") == "DeclRefExpr" and lhs.get("referencedDecl", {}).get("id") in self.fn.walked:
            reject(f"pointer arithmetic inside an expression ({line_of(n)}): p += k only as a statement")
        if not self.hoist_ok or self.loop_cond or self.cond_rhs:
            reject(f"compound assignment inside an expression in a loop condition, a conditional operand or a "
                   f"comma operand ({line_of(n)})")
        code, t, e, ua = compound_assign(self, n)
        if ua is not None:
            reject(f"compound assignment to a union member inside an expression ({line_of(n)}): only as a statement")
        tmp = self.next
        self.next += 1
        if self.next > MAX_LOCALS:
            reject(f"more than {MAX_LOCALS} locals in {self.fn.name}")
        self.fn.nlocals += 1
        self.fn.frame += sizeof(t, self.prog.structs)
        p = place(self, kid(n, 0))[0]
        self.hoisted.append(f"(.decl {tmp} {code})")
        self.hoisted.append(f"(.assign {p} (.var {tmp}))")
        self.out_roots.append((place_root(kid(n, 0)), id(n)))
        return Ex(f"(.var {tmp})", t, call=True, risky=True)

    def e_incdec(self, n):
        """`E++`, `E--`, `++E`, `--E` of an integer object inside an expression
        (`mask = (r & (1 << shift++)) != 0 ? ~0 : 0;`): `E += 1` (C17
        6.5.2.4p2, 6.5.3.1p2, done in the promoted type), hoisted before the
        rest of its statement exactly as a compound assignment
        (`e_compound`: the same conditions, `hoist_ok`, `out_roots`); its
        value is a fresh temporary: `E`'s value before the update (postfix)
        or after it (prefix). Pointer steps (`*p++`) are `walk_step`; a union
        member, a bit-field or a non-integer is rejected here."""
        op = n["opcode"]
        x = strip_paren(kid(n, 0))
        if x.get("kind") == "DeclRefExpr" and x.get("referencedDecl", {}).get("id") in self.fn.walked:
            reject(f"pointer arithmetic inside an expression ({line_of(n)}): p++ only as a statement or *p++")
        if not self.hoist_ok or self.loop_cond or self.cond_rhs:
            reject(f"++ or -- inside an expression in a loop condition, a conditional operand or a "
                   f"comma operand ({line_of(n)})")
        if union_access(self, kid(n, 0)) is not None:
            reject(f"++ or -- of a union member inside an expression ({line_of(n)}): only as a statement")
        if place_bitfield(self, kid(n, 0)) is not None:
            reject(f"++ or -- of a bit-field inside an expression ({line_of(n)}): only as a statement")
        p, r, t, ix = place(self, kid(n, 0))
        k = kind_of(t)
        if k is None:
            reject(f"{op} on a non-int ({line_of(n)})")
        pk = promoted(k)
        tmp = self.next
        self.next += 1
        if self.next > MAX_LOCALS:
            reject(f"more than {MAX_LOCALS} locals in {self.fn.name}")
        self.fn.nlocals += 1
        self.fn.frame += sizeof(t, self.prog.structs)
        bop = "add" if op == "++" else "sub"
        if n.get("isPostfix"):
            self.hoisted.append(f"(.decl {tmp} {r})")
            self.hoisted.append(f"(.assign {p} {conv_to(k, pk, f'(.bin .{bop} {conv_to(pk, k, f'(.var {tmp})')} {lit_int(1, pk)})')})")
        else:
            self.hoisted.append(f"(.decl {tmp} {conv_to(k, pk, f'(.bin .{bop} {conv_to(pk, k, r)} {lit_int(1, pk)})')})")
            self.hoisted.append(f"(.assign {p} (.var {tmp}))")
        self.out_roots.append((place_root(kid(n, 0)), id(n)))
        return Ex(f"(.var {tmp})", t, call=True, risky=True)

    def e_cond(self, n):
        c = self.expr(kid(n, 0))
        a, b = (self.sub_scope(False, lambda i=i: self.expr(kid(n, i))) for i in (1, 2))
        t = self.ty(n)
        if kind_of(t):
            ca, cb = as_kind(a, kind_of(t)), as_kind(b, kind_of(t))
        elif t in (("bool",), ("double",)) or t[0] == "struct":
            if a.rep != t or b.rep != t:
                raise RuntimeError(f"internal: conditional of {t} with branches {a.rep}, {b.rep}")
            ca, cb = a.code, b.code
        else:
            reject(f"conditional operator at type {n['type']['qualType']} ({line_of(n)})")
        return merge(f"(.cond {as_cond(c)} {ca} {cb})", t, [c, a, b])

    def e_member(self, n):
        ua = union_access(self, n)
        if ua is not None:
            return union_read(self, ua)
        uw = union_whole(n)
        if uw is not None:
            # `u.s` as a value: the record of its fields, each read from the
            # bytes (`c::uget`); its padding bytes are never read (C17
            # 6.2.6.1p6: their values do not matter to the struct's value).
            u = self.expr(uw[0])
            mem = uw[1]
            vals = [f'(.lib "c::uget{BE_SUFFIX}" [{lit_int(0, k)}, {u.code}, {lit_int(off, "i64")}])'
                    for k, off in mem[1].values()]
            if [kind_of(ft) for _, ft in self.prog.structs[mem[3]]] != [k for k, _ in mem[1].values()]:
                raise RuntimeError(f"internal: union struct member {n['name']} of another layout ({line_of(n)})")
            return merge(f"(.mkRecord {lean_module.lean_str(mem[3])} [{', '.join(vals)}])", ("struct", mem[3]),
                         [u], risky=True)
        if not n.get("isArrow") and union_of(strip_paren(kid(n, 0))) is None and \
                strip_paren(kid(n, 0)).get("kind") == "MemberExpr" and \
                union_of(strip_paren(kid(strip_paren(kid(n, 0)), 0))) is not None:
            raise RuntimeError(f"internal: union access missed ({line_of(n)})")
        if n.get("isArrow"):
            d = self.ptr_param(kid(n, 0))
            if d is None:
                raise RuntimeError(f"internal: -> on other than a pointer parameter ({line_of(n)})")
            base = Ex(self.walked_elem(d), self.decl_types[d], risky=True) if d in self.fn.walked \
                else Ex(f"(.var {self.slots[d]})", self.decl_types[d])
        else:
            base = self.expr(kid(n, 0))
        if base.rep[0] == "union":
            reject(f"union member {n['name']} used as a whole ({line_of(n)})")
        if base.rep[0] != "struct":
            raise RuntimeError("internal: member of a non-struct")
        names = [f for f, _ in self.prog.structs[base.rep[1]]]
        i = names.index(n["name"])
        return merge(f"(.field {base.code} {i})", self.prog.structs[base.rep[1]][i][1], [base])

    def e_subscript(self, n):
        ua = union_access(self, n)
        if ua is not None:
            return union_read(self, ua)
        base, idx = kid(n, 0), kid(n, 1)
        d = self.ptr_param(base)
        if d is not None and d in self.fn.walked:
            # `p[i]` of a walked pointer parameter: `a[o + i]`.
            i = self.expr(idx)
            return merge(self.walked_elem(d, self.walk_index(i, n)), self.decl_types[d], [i], risky=True)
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
        # A constant index inside the array's length cannot fail.
        safe = i.const is not None and 0 <= i.const < a.rep[2]
        return merge(f"(.index {a.code} {as_any_int(i)})", a.rep[1], [a, i], risky=not safe)

    def e_call(self, n):
        callee = kid(n, 0)
        if callee.get("kind") == "ImplicitCastExpr" and callee.get("castKind") == "BuiltinFnToFnPtr":
            return self.builtin_call(n, callee)
        if not (callee.get("kind") == "ImplicitCastExpr" and callee.get("castKind") == "FunctionToPointerDecay"
                and kid(callee, 0).get("kind") == "DeclRefExpr"
                and kid(callee, 0).get("referencedDecl", {}).get("kind") == "FunctionDecl"):
            reject(f"call through a function pointer ({line_of(n)})")
        name = kid(callee, 0)["referencedDecl"]["name"]
        callee_fn = self.prog.funcs.get(name)
        arg_nodes = n.get("inner", [])[1:]
        args, outs = [], []
        ins: list[tuple[int, str, str, dict]] = []   # (index, place, root, node) of `&D` in-arguments
        flags: dict[str, str] = {}   # test-and-write parameter -> its flag's value
        walk_codes: dict[int, str | None] = {}   # walked argument position -> its Lean code (None: has a call)
        for i, a in enumerate(arg_nodes):
            if callee_fn is not None and callee_fn.pointer_mode(i) and is_null_constant(a):
                # A null argument of a guarded nullable out-parameter
                # (`find_guards`): the callee's fallback local, a fresh
                # object of its initial value (an initializer's, else a
                # zero, never observed: `pointee_written`); no copy-out.
                # A test-and-write parameter's flag is false: its writes
                # are skipped, and without a fallback nothing else touches
                # the object.
                t = callee_fn.params[i][2]
                init = self.prog.guards.get((name, i))
                if callee_fn.params[i][0] in callee_fn.tw:
                    flags[callee_fn.params[i][0]] = "(.lit (.bool false))"
                args.append(Ex(f"(.lit {init or zero_val(t, self.prog.structs)})", t))
                if callee_fn.pointer_mode(i) == "out":
                    outs.append((None, None, a, i, None))
                continue
            if callee_fn is not None and callee_fn.pointer_mode(i) == "in" and id(strip_noop(a)) in TABLE_ARGS:
                # `&T[i]` of a static const table: the element's value.
                e = self.expr(kid(strip_noop(a), 0))
                if e.rep != callee_fn.params[i][2]:
                    raise RuntimeError(f"internal: table element of {e.rep} for {callee_fn.params[i][2]} ({line_of(a)})")
                args.append(e)
                continue
            if callee_fn is not None and callee_fn.params[i][0] in callee_fn.walked:
                code, pl, ext, root, risky, call = self.walk_arg(a, callee_fn.params[i][2])
                args.append(Ex(code, ("walk",), call=call, risky=risky))
                walk_codes[i] = None if call else code
                if callee_fn.pointer_mode(i) == "out":
                    outs.append((pl, root, a, i, ext))
                else:
                    ins.append((i, pl, root, a))
                continue
            if callee_fn is not None and callee_fn.pointer_mode(i):
                pl, rd, t, root = self.pointer_arg(a)
                if t != callee_fn.params[i][2]:
                    raise RuntimeError(f"internal: pointer argument of {t} for {callee_fn.params[i][2]} ({line_of(a)})")
                args.append(Ex(rd, t))
                if callee_fn.pointer_mode(i) == "out":
                    outs.append((pl, root, a, i, None))
                else:
                    ins.append((i, pl, root, a))
            else:
                args.append(self.expr(a))
        unsequenced(args, f"arguments of {name}", n)
        if callee_fn is not None and callee_fn.ret_ptr is not None:
            if id(n) not in RET_PTR_CALLS:
                raise RuntimeError(f"internal: a pointer result used ({line_of(n)})")
            rt = ("bool",) if callee_fn.ret_null else ("void",)
        else:
            rt = self.ty(n, allow_void=True)
        if name == "abort" and name not in self.prog.funcs:
            if args:
                raise RuntimeError("internal: abort with arguments")
            return Ex('(.lib "c::abort" [])', ("void",), call=True, risky=True)
        if name in MATH_FUNCS and name not in self.prog.funcs:
            # <math.h>'s fabs and floor (C17 7.12.7.2, 7.12.9.2): exact, never
            # undefined, no errno.
            if len(args) != 1 or args[0].rep != ("double",) or rt != ("double",):
                raise RuntimeError(f"internal: call of {name}")
            return merge(f'(.lib "c::f64::{name}" [{args[0].code}])', ("double",), [args[0]])
        if name in CTYPE_FNS and name not in self.prog.funcs:
            if len(args) != 1:
                raise RuntimeError(f"internal: {name} with {len(args)} arguments")
            return Ex(f'(.lib "{CTYPE_FNS[name]}" [{as_kind(args[0], "i32")}])', int_type("i32"), call=True, risky=True)
        if name not in self.prog.funcs:
            reject(f"library function {name} ({line_of(n)})")
        conv = []
        for j, ((_, _, pt), a) in enumerate(zip(callee_fn.params, args)):
            conv.append(as_kind(a, kind_of(pt)) if kind_of(pt) and not callee_fn.pointer_mode(j) else a.code)
        # The callee's mutable globals, from the caller's slots (it uses
        # every global its callees use).
        conv += [f"(.var {self.slots[g]})" for g in callee_fn.gparams]
        # The presence flags: true for an `&x` or a pointer parameter passed
        # on (never null where it may be passed on, `check_pointers`).
        conv += [flags.get(pid, "(.lit (.bool true))") for pid in callee_fn.tw]
        self.fn.calls.add(name)
        self.fn.frame += sizeof(rt, self.prog.structs) + sum(sizeof(pt, self.prog.structs)
                                                            for _, _, pt in callee_fn.params)
        lname = name + "$g" if callee_fn.gparams else name
        call = f"(.call {lean_module.lean_str(lname)} [{', '.join(conv)}])"
        if not callee_fn.copies_out():
            return Ex(call, rt, call=True, risky=True, ubonly=ub_only(self.prog, name))
        # The by-value arguments without calls (`out_call`: they may name an
        # out-argument's object).
        byval = [a for i, (a, e) in enumerate(zip(arg_nodes, args))
                 if not callee_fn.pointer_mode(i) and not e.call]
        # The in-arguments that are the same object as an out-argument of a
        # callee that reads each part of `*in` before writing it through
        # `out` (`reads_before_write`): copy-in/copy-out is C's meaning.
        # Walked pointers (`walk_in_place`): the same array at the same
        # offset (equal argument code without calls), read in lockstep.
        same = {j: [id(x) for i, ipl, iroot, x in ins
                    if iroot == root and ipl == pl and
                    (walk_in_place(self.prog, callee_fn, i, j) and walk_codes.get(i) is not None and
                     walk_codes.get(i) == walk_codes.get(j)
                     if i in walk_codes or j in walk_codes else reads_before_write(self.prog, callee_fn, i, j))]
                for pl, root, _, j, _ in outs if pl is not None}
        # Out-arguments that designate disjoint fields of one object (`f(&t->a,
        # &t->b)`, `f(&v.x, &v.y)`): neither field path a prefix of the other,
        # so in C the two pointers designate non-overlapping objects; the
        # callee's copies are separate objects too, and the copy-out assigns
        # two different places (the order is not observable). Each may name
        # the other's node (`field_path`); every other use stays rejected.
        for pl, root, a, j, _ in outs:
            pa = field_path(a) if pl is not None else None
            if pa is None:
                continue
            for pl2, root2, a2, j2, _ in outs:
                pb = field_path(a2) if pl2 is not None and j2 != j and root2 == root else None
                if pb is not None and pa[:len(pb)] != pb and pb[:len(pa)] != pa:
                    same.setdefault(j, []).append(id(a2))
        return self.out_call(n, name, call, rt, outs, byval, same)

    def builtin_call(self, n: dict, callee: dict) -> Ex:
        """A call of a compiler builtin of `BUILTINS` (clang admits a builtin
        only as a direct callee): `__builtin_clz*` and `__builtin_ctz*`, the
        C library entries `c::clz` and `c::ctz` (`Lib/Std.lean`) on the
        argument clang has converted to the builtin's unsigned parameter type,
        an `int`; an argument of zero is undefined (clang's documentation).
        Any other builtin is rejected."""
        ref = kid(callee, 0)
        name = ref.get("referencedDecl", {}).get("name", "") if ref.get("kind") == "DeclRefExpr" else ""
        if name in OVERFLOW_BUILTINS:
            return self.builtin_overflow(n, name)
        if name == "__builtin_expect":
            return self.builtin_expect(n)
        if name not in BUILTINS:
            reject(f"compiler builtin {name or '?'} ({line_of(n)})")
        entry, pk = BUILTINS[name]
        args = n.get("inner", [])[1:]
        if len(args) != 1 or kind_of(self.ty(args[0])) != pk or self.ty(n) != ("int",):
            raise RuntimeError(f"internal: call of {name} ({line_of(n)})")
        a = self.expr(args[0])
        return merge(f'(.lib "{entry}" [{as_kind(a, pk)}])', ("int",), [a], risky=True)

    def builtin_expect(self, n: dict) -> Ex:
        """`__builtin_expect(e, c)` (clang's documentation: `long
        __builtin_expect(long, long)`), a branch-prediction hint
        (`unlikely(x)` is `__builtin_expect((x) != 0, 0)`): its value is
        `e`, converted to `long` (clang's AST carries the conversion), and
        `c` has no effect; `c` must be an integer literal (also negated,
        through clang's conversions), so ignoring it drops nothing."""
        args = n.get("inner", [])[1:]
        if len(args) != 2 or self.ty(n) != int_type("i64"):
            raise RuntimeError(f"internal: call of __builtin_expect ({line_of(n)})")
        c = strip_paren(args[1])
        while (c.get("kind") == "ImplicitCastExpr" and c.get("castKind") == "IntegralCast") or \
                (c.get("kind") == "UnaryOperator" and c.get("opcode") == "-"):
            c = strip_paren(kid(c, 0))
        if c.get("kind") != "IntegerLiteral":
            reject(f"__builtin_expect with an expected value other than an integer literal ({line_of(n)})")
        return self.expr(args[0])

    def builtin_overflow(self, n: dict, name: str) -> Ex:
        """`__builtin_add_overflow(a, b, r)` (also `_sub_`, `_mul_`; clang's
        documentation): `a op b` on the mathematical integers, stored in `*r`
        wrapped to its type; the result (`_Bool`) is whether the exact value
        does not fit. Never undefined. `a`, `b` of integer types (not
        `_Bool`; an enum constant is an `int`), `r` an `&D` of an integer
        object (a variable, `.` fields of one, `*q` / `q->m` of a pointer
        parameter: `overflow_result`) or an out-parameter `q` itself. The
        call runs, into a fresh temporary, before the rest of its statement
        and `D` is assigned, as a call with out-parameters (`out_call`):
        not in a loop condition or a conditional operand, `D` named nowhere
        else in the statement but in `a` and `b` (C evaluates the arguments
        first, 6.5.2.2p10; the builtin then writes `*r`), and as an operand
        it counts as a call for `unsequenced`."""
        args = n.get("inner", [])[1:]
        if len(args) != 3:
            raise RuntimeError(f"internal: call of {name} ({line_of(n)})")
        ops, codes = [], []
        for x in args[:2]:
            xk = kind_of(self.ty(x))
            if xk is None:
                reject(f"operand of {name} of type {x.get('type', {}).get('qualType')} ({line_of(n)}): "
                       "only integer types")
            e = self.expr(x)
            ops.append(e)
            codes.append(as_kind(e, xk))
        unsequenced(ops, f"arguments of {name}", n)
        r = strip_noop(args[2])
        d = self.ptr_param(r)
        if d is not None:
            pl, t, root = f"(.var {self.slots[d]})", self.decl_types[d], d
        else:
            pl, _, t, ix = place(self, kid(r, 0))
            if ix:
                raise RuntimeError(f"internal: an indexed overflow result ({line_of(n)})")
            root = pointer_root(kid(r, 0))
        k = kind_of(t)
        if k is None:
            raise RuntimeError(f"internal: overflow result of {t} ({line_of(n)})")
        if not self.hoist_ok or self.loop_cond or self.cond_rhs:
            reject(f"{name} in a loop condition or a conditional operand (or a comma operand inside an "
                   f"expression) ({line_of(n)}): it writes its result")
        tmp = self.next
        self.next += 1
        if self.next > MAX_LOCALS:
            reject(f"more than {MAX_LOCALS} locals in {self.fn.name}")
        self.fn.nlocals += 1
        self.fn.frame += 2 * sizeof(t, self.prog.structs)
        call = f'(.lib "{OVERFLOW_BUILTINS[name]}" [{codes[0]}, {codes[1]}, {lit_int(0, k)}])'
        self.hoisted.append(f"(.decl {tmp} {call})")
        self.hoisted.append(f"(.assign {pl} (.field (.var {tmp}) 1))")
        self.out_roots.append((root, {id(args[2]), id(args[0]), id(args[1])}))
        return Ex(f"(.field (.var {tmp}) 0)", ("bool",), call=True, risky=True)

    def walk_arg(self, a: dict, t) -> tuple:
        """An argument for a walked pointer parameter of pointee type `t`
        (`walk_arg_ok` admitted its shape): (the record `$ptr` passed, the
        Lean place of the caller's object, the copy-out of the array from
        the callee's final `$ptr` value, the root decl id, risky, has a
        call). A walked pointer is passed on whole (its array copied back,
        its own offset kept); `a` passes the array at offset 0; `&a[k]` at
        offset `k`, which must lie in `0..len` (`c::ptr_off`, C17 6.5.6p8);
        `&x` passes the array `[x]` and copies `x` back."""
        x = strip_noop(a)
        d = self.ptr_param(x)
        if d is not None:
            s = self.slots[d]
            if self.decl_types[d] != t:
                raise RuntimeError(f"internal: walked argument of {self.decl_types[d]} for {t} ({line_of(a)})")
            return f"(.var {s})", f"(.field (.var {s}) 0)", lambda v: f"(.field {v} 0)", d, False, False
        zero = lit_int(0, "i128")
        if x.get("kind") == "ImplicitCastExpr" and x.get("castKind") == "ArrayToPointerDecay":
            arr = kid(x, 0)
            pl, rd, at, _ = place(self, arr)
            if at != ("array", t, at[2]):
                raise RuntimeError(f"internal: walked argument of {at} for {t} ({line_of(a)})")
            return (f'(.mkRecord "$ptr" [{rd}, {zero}])', pl, lambda v: f"(.field {v} 0)",
                    pointer_root(arr), False, False)
        y = strip_paren(kid(x, 0))
        if y.get("kind") == "ArraySubscriptExpr":
            arr = kid(kid(y, 0), 0)
            pl, rd, at, _ = place(self, arr)
            if at != ("array", t, at[2]):
                raise RuntimeError(f"internal: walked argument of {at} for {t} ({line_of(a)})")
            i = self.expr(kid(y, 1))
            off = ptr_off(rd, f"(.conv .i128 {self.walk_index(i, a)})")
            return (f'(.mkRecord "$ptr" [{rd}, {off}])', pl, lambda v: f"(.field {v} 0)",
                    pointer_root(arr), True, i.call)
        pl, rd, vt, _ = place(self, y)
        if vt != t:
            raise RuntimeError(f"internal: walked argument of {vt} for {t} ({line_of(a)})")
        return (f'(.mkRecord "$ptr" [(.mkSeq {lean_ty(t)} [{rd}]), {zero}])', pl,
                lambda v: f'(.index (.field {v} 0) {lit_int(0, "i128")})', pointer_root(y), False, False)

    def pointer_arg(self, a: dict) -> tuple[str, str, object, str]:
        """An argument for a pointer parameter (`check_pointers` admitted
        its shape): `&D`, `D` a variable, or a field of one, or `*q` / `q->f`
        of a pointer parameter `q`; or a pointer parameter `q` itself. Returns
        (Lean place, Lean read, the pointee's type, the decl id of the root
        variable)."""
        x = strip_noop(a)
        d = self.ptr_param(x)
        if d is not None:
            s = self.slots[d]
            return f"(.var {s})", f"(.var {s})", self.decl_types[d], d
        if x.get("kind") != "UnaryOperator" or x.get("opcode") != "&":
            raise RuntimeError(f"internal: pointer argument {x.get('kind')} ({line_of(a)})")
        pl, rd, t, ix = place(self, kid(x, 0))
        if ix:
            raise RuntimeError(f"internal: an indexed pointer argument ({line_of(a)})")
        if id(strip_paren(kid(x, 0))) in WRITTEN_ARGS:
            # An unassigned local whose callee writes it before reading
            # (`written_out_args`): its indeterminate value is never observed
            # and the core cannot read it; a zero is copied in.
            rd = f"(.lit {zero_val(t, self.prog.structs)})"
        return pl, rd, t, pointer_root(kid(x, 0))

    def out_call(self, n: dict, name: str, call: str, rt, outs: list, byval: list = (),
                 same: dict | None = None) -> Ex:
        """A call of a function with out-parameters (copy-in/copy-out): it
        returns the record `$out` of its result and its out-parameters' final
        values. The call runs, into a fresh temporary, before the rest of its
        statement, and each out-argument's place is assigned its value; the
        call's value is the temporary's field 0. Sound because the call is
        not conditional (hoist_ok), every other operand evaluated with it is
        free of calls and of undefined behaviour (`unsequenced`), and no
        out-argument's object is named anywhere else in the statement
        (`check_out_roots`): the order is not observable. Except in the
        call's own by-value arguments without calls (`byval`, `add(v, &v.k,
        v)`): C evaluates every argument before the call (C17 6.5.2.2p10)
        and a by-value parameter is a fresh object, so they read the object
        before the callee writes it through the pointer, exactly when the
        model evaluates them; a `const T *` in-argument naming it stays
        rejected (in C it aliases the object the callee writes; the model
        copies it in), unless it designates exactly the out-argument's
        object and the callee reads every part of `*in` before writing it
        through `out` (`same`, `reads_before_write`: `abs_block(&x, &x)`)."""
        what = "an out-parameter" if self.prog.funcs[name].outs() else "a write to a global variable"
        if not self.hoist_ok or self.loop_cond or self.cond_rhs:
            reject(f"a call with {what} in a loop condition or a conditional operand (or a comma operand "
                   f"inside an expression) ({line_of(n)})")
        t = self.next
        self.next += 1
        if self.next > MAX_LOCALS:
            reject(f"more than {MAX_LOCALS} locals in {self.fn.name}")
        self.fn.nlocals += 1
        # The temporary: the result and the out-parameters' values.
        g = self.prog.funcs[name]
        self.fn.frame += sizeof(rt, self.prog.structs) + sum(sizeof(g.params[i][2], self.prog.structs)
                                                            for i in g.outs()) + \
            sum(sizeof(self.prog.mglobals[x][1], self.prog.structs) for x in g.gparams + g.gw)
        self.hoisted.append(f"(.decl {t} {call})")
        for i, (pl, root, a, j, ext) in enumerate(outs):
            if pl is None:
                continue   # a null argument: the callee's object is discarded
            v = f"(.field (.var {t}) {i + 1})"
            self.hoisted.append(f"(.assign {pl} {ext(v) if ext else v})")
            self.out_roots.append((root, {id(a)} | {id(b) for b in byval} | set((same or {}).get(j, []))))
        # The globals the callee wrote (copy-out); none may be named
        # elsewhere in the statement (C leaves the order of that access and
        # the call's indeterminate).
        for j, gid in enumerate(g.gw):
            self.hoisted.append(f"(.assign (.var {self.slots[gid]}) (.field (.var {t}) {len(outs) + 1 + j}))")
            self.out_roots.append((gid, id(n)))
        return Ex(f"(.field (.var {t}) 0)", rt, call=True, risky=True)

    def e_init_list(self, n):
        t = self.ty(n)
        parts: list[Ex] = []
        if t[0] == "union":
            return self.union_init(n, t)
        if t[0] == "struct":
            fields = self.prog.structs[t[1]]
            elems = [c for c in n.get("inner", [])]
            if n.get("array_filler") or len(elems) != len(fields):
                reject(f"initializer shape of struct {t[1]} ({line_of(n)})")
            codes = []
            for i, ((fname, ft), c) in enumerate(zip(fields, elems)):
                if ft[0] == "ptrfield":
                    ptr_field_init(c, fname)
                    parts.append(Ex("(.lit .unit)", ft))
                    codes.append("(.lit .unit)")
                    continue
                e = self.init(c, ft)
                parts.append(e)
                codes.append(bitfield_store(self.prog.bitfields.get((t[1], i)), e.code))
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
        reject(f"scalar initializer in braces ({line_of(n)})")

    def union_init(self, n: dict, t) -> Ex:
        """`{e}` or `{.m = e}` of a union (C17 6.7.9p17): the named member
        (clang's `field`, the first by default) initialised, the elements of
        an array member without an initializer zero (6.7.9p21); the bytes
        outside the member are unspecified (6.2.6.1p6-7) and modelled as
        never written (a read of them is `ub`, stricter than C)."""
        u = UNIONS[t[1]]
        fname = n.get("field", {}).get("name")
        inner = n.get("inner", [])
        z = f"(.lit {union_bytes(t, 'none')})"
        if fname not in u["members"] or len(inner) != 1:
            raise RuntimeError(f"internal: union initializer ({line_of(n)})")
        mem = u["members"][fname]
        stores: list[tuple[str, str, int, int]] = []   # (kind, value, offset, member size)
        parts: list[Ex] = []
        x = inner[0]
        if mem[0] == "int":
            e = self.init(x, int_type(mem[1]))
            parts.append(e)
            stores.append((mem[1], e.code, 0, KIND_BITS[mem[1]] // 8))
        elif mem[0] == "struct" and x.get("kind") != "InitListExpr":
            # `{ v }` with `v` a struct value: its fields stored, `v` read
            # once per field (an expression cannot bind it), so a call in it
            # is rejected (it would run more than once).
            if mem[3] is None:
                raise RuntimeError(f"internal: anonymous struct member initialised by a value ({line_of(n)})")
            e = self.init(x, ("struct", mem[3]))
            if e.call:
                reject(f"call in the struct value initialising a union ({line_of(n)}): assign it to a local first")
            return merge(union_struct_store(z, mem, e.code), t, [e])
        else:
            if x.get("kind") != "InitListExpr":
                raise RuntimeError(f"internal: union member initializer {x.get('kind')} ({line_of(n)})")
            filler, elems = x.get("array_filler", []), x.get("inner", [])
            if mem[0] == "array":
                esz = KIND_BITS[mem[1]] // 8
                elems = filler[1:] if filler else elems
                for i, c in enumerate(elems):
                    e = self.init(c, int_type(mem[1]))
                    parts.append(e)
                    stores.append((mem[1], e.code, i * esz, esz * mem[2]))
                for i in range(len(elems), mem[2]):
                    stores.append((mem[1], lit_int(0, mem[1]), i * esz, esz * mem[2]))
            else:
                if filler or len(elems) != len(mem[1]):
                    reject(f"initializer shape of a union's struct member ({line_of(n)})")
                for (fk, off), c in zip(mem[1].values(), elems):
                    e = self.init(c, int_type(fk))
                    parts.append(e)
                    stores.append((fk, e.code, off, mem[2]))
        unsequenced(parts, "initializer list", n)
        code = z
        for k, v, off, hi in stores:
            code = (f'(.lib "c::uset{BE_SUFFIX}" [{code}, {v}, {lit_int(off, "i64")}, {lit_int(0, "i64")}, '
                    f'{lit_int(hi, "i64")}])')
        return merge(code, t, parts)

    def e_sizeof(self, n):
        z = sizeof_value(self.prog, n)
        return Ex(lit_int(z, "u64"), int_type("u64"), const=z)

    def e_value_init(self, n):
        t = self.ty(n)
        return Ex(f"(.lit {zero_val(t, self.prog.structs)})", t)

    def init(self, n: dict, t) -> Ex:
        """An initializer of an object of type `t`, or the value of an
        assignment `=` to it. The conversion of an unsigned literal to a
        signed `t` is admitted here (`literal_narrowing` `unsigned_ok`,
        `assigned_literals`): `*q = 0x80000000;` stores INT32_MIN."""
        if n.get("kind") == "ImplicitCastExpr" and n.get("castKind") == "IntegralCast":
            self.assigned_literals.add(id(n))
        e = self.expr(n)
        if kind_of(t):
            return Ex(as_kind(e, kind_of(t)), t, e.call, e.risky, ubonly=e.ubonly)
        if e.rep != t:
            raise RuntimeError(f"internal: initializer of {t} has {e.rep}")
        return e


def kid(n: dict, i: int) -> dict:
    inner = [c for c in n.get("inner", [])]
    if i >= len(inner) or not inner[i]:
        raise RuntimeError(f"internal: {n.get('kind')} without operand {i}")
    return inner[i]


def chained_inner(n: dict) -> dict | None:
    """The assignment `b = e` an assignment's right operand is (through
    parentheses and clang's implicit conversions), for `a = b = e`; else None."""
    while n.get("kind") in ("ParenExpr", "ImplicitCastExpr"):
        if n.get("kind") == "ImplicitCastExpr" and n.get("castKind") not in ("IntegralCast", "NoOp"):
            return None
        n = kid(n, 0)
    return n if n.get("kind") == "BinaryOperator" and n.get("opcode") == "=" else None


def replace_node(n: dict, old: dict, new: dict) -> dict:
    """A copy of the tree `n` with the node `old` (by identity) replaced by `new`."""
    if n is old:
        return new
    if not n.get("inner"):
        return n
    return {**n, "inner": [replace_node(c, old, new) if isinstance(c, dict) else c for c in n["inner"]]}


def strip_paren(n: dict) -> dict:
    while n.get("kind") == "ParenExpr":
        n = kid(n, 0)
    return n


def strip_cast_away(f: "Func", n: dict) -> dict:
    """`n` without parentheses and an admitted cast `(T *)p` of a const
    pointer parameter (`cast_away`)."""
    n = strip_paren(n)
    if id(n) in f.casts:
        n = strip_paren(kid(n, 0))
    return n


def cast_away(prog: Program, f: "Func") -> None:
    """`const T *p` cast to `T *` and written through (C17 6.7.3p6 makes a
    write undefined only when the object itself is const): the cast
    `(T *)p` is admitted as the initializer of a local `T *d = (T *)p;`
    (an alias of `p`, its slot `p`'s, used as `p` is: `*d`, `d->m`, passed
    on; never assigned) and as the base of `->` and `*`. Such a `p` becomes
    an out-parameter (copy-in/copy-out, README "Out-parameters"); every
    caller must pass a non-const object (`check_pointers`). A cast of `p`
    anywhere else is left to the other checks, which reject it."""
    body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
    stack = [(body, None)]
    while stack:
        n, parent = stack.pop()
        if not isinstance(n, dict):
            continue
        for c in n.get("inner", []):
            stack.append((c, n))
        if n.get("kind") != "CStyleCastExpr" or n.get("castKind") != "NoOp":
            continue
        y = strip_paren(kid(n, 0))
        if y.get("kind") == "ImplicitCastExpr" and y.get("castKind") == "LValueToRValue":
            y = strip_paren(kid(y, 0))
        pid = y.get("referencedDecl", {}).get("id") if y.get("kind") == "DeclRefExpr" else None
        pid = f.aliases.get(pid, pid)
        if f.modes.get(pid) not in ("in", "out") or pid in f.aliases:
            continue
        pt = next(t for d, _, t in f.params if d == pid)
        where = f"cast of {y['referencedDecl'].get('name')}, {line_of(n)}"
        qt = node_qt(n.get("type", {}), where)
        if "*" not in qt:
            continue
        mode, t = ptr_param_type_text(prog, qt, where)
        if mode != "out" or t != pt:
            reject(f"cast of a pointer parameter to {qt} ({where}): only const T * to T *")
        # Where the cast is: under parentheses, a VarDecl's initializer or
        # the base of `->` / `*`.
        up, q = parent, n
        while up is not None and up.get("kind") == "ParenExpr":
            q = up
            up = parents_of(body).get(id(up))
        if up is None:
            continue
        if up.get("kind") == "VarDecl" and up.get("inner", [None])[-1] is q:
            dq = node_qt(up.get("type", {}), f"variable {up.get('name')}")
            if up.get("storageClass") or ptr_param_type_text(prog, dq, f"variable {up.get('name')}") != ("out", pt):
                reject(f"local {up.get('name')} of type {dq} initialised by a cast of a const pointer parameter "
                       f"({line_of(up)}): only T *d = (T *)p")
            check_name(up.get("name", ""), "variable", file_scope=False)
            f.aliases[up["id"]] = pid
        elif not ((up.get("kind") == "MemberExpr" and up.get("isArrow")) or
                  (up.get("kind") == "UnaryOperator" and up.get("opcode") == "*")):
            continue
        f.casts.add(id(n))
        if f.modes[pid] == "in":
            f.cast_away.add(pid)
            f.modes[pid] = "out"
    for a, pid in f.aliases.items():
        f.modes[a] = "alias"


def const_callers(prog: Program) -> None:
    """A `const T *p` parameter written through a cast (`cast_away`) must
    point to a non-const object (C17 6.7.3p6: writing a const object is
    undefined). A caller passing `&D` of a const local (or a field of one)
    is rejected; a caller passing on its own `const T *q` (or `&q->m`)
    makes `q` such a parameter too, so its callers are checked in turn
    (to a fixed point)."""
    changed = True
    while changed:
        changed = False
        for f in prog.funcs.values():
            body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
            st = [body]
            while st:
                n = st.pop()
                if not isinstance(n, dict):
                    continue
                st.extend(n.get("inner", []))
                if n.get("kind") != "CallExpr":
                    continue
                callee = n["inner"][0]
                while callee.get("kind") in ("ImplicitCastExpr", "ParenExpr"):
                    callee = kid(callee, 0)
                g = prog.funcs.get(callee.get("referencedDecl", {}).get("name"))
                if g is None:
                    continue
                for i, a in enumerate(n.get("inner", [])[1:]):
                    if i >= len(g.params) or g.params[i][0] not in g.cast_away:
                        continue
                    x = strip_noop(a)
                    if x.get("kind") == "UnaryOperator" and x.get("opcode") == "&":
                        x = kid(x, 0)
                        d = x
                        while True:
                            d = strip_paren(d)
                            if d.get("kind") == "MemberExpr" and not d.get("isArrow"):
                                d = kid(d, 0)
                                continue
                            break
                        if d.get("kind") == "DeclRefExpr" and \
                                re.match(r"const\b", desugar(d.get("type", {}).get("qualType", ""), "argument")):
                            reject(f"const object {d['referencedDecl'].get('name')} passed to {g.name}, which writes "
                                   f"through its const pointer parameter ({line_of(n)}): undefined")
                    try:
                        root = pointer_root(x)
                    except RuntimeError:
                        continue
                    root = f.aliases.get(root, root)
                    if f.modes.get(root) == "in":
                        f.modes[root] = "out"
                        f.cast_away.add(root)
                        changed = True


_PARENTS: dict[int, dict] = {}


def parents_of(body: dict) -> dict[int, dict]:
    """id() of each node under `body` -> its parent (memoised per body)."""
    if id(body) not in _PARENTS:
        m: dict[int, dict] = {}
        st = [body]
        while st:
            x = st.pop()
            for c in x.get("inner", []):
                if isinstance(c, dict):
                    m[id(c)] = x
                    st.append(c)
        _PARENTS.clear()
        _PARENTS[id(body)] = m
    return _PARENTS[id(body)]


def ptr_param_type_text(prog: Program, qt: str, where: str):
    """(mode, pointee type) of a pointer type string `T *` or `const T *`."""
    if qt.count("*") != 1:
        reject(f"pointer type {qt} ({where}): a pointer to a pointer")
    m = re.fullmatch(r"(.*?) ?\*", qt)
    if not m:
        reject(f"pointer type {qt} ({where}): a qualified pointer or a pointer to an array or function")
    base, mode = m.group(1), "out"
    if base.startswith("const "):
        mode, base = "in", base[len("const "):]
    base = desugar(base, where)
    if re.search(r"\b(const|volatile|restrict|_Atomic)\b", base) or base == "void":
        reject(f"pointer type {qt} ({where}): only T * and const T * with T an integer type, _Bool or a struct")
    return mode, parse_type(base, prog.structs, where)


def strip_noop(n: dict) -> dict:
    """`n` without parentheses and `NoOp` casts (to `const T *`)."""
    while n.get("kind") == "ParenExpr" or (n.get("kind") == "ImplicitCastExpr" and n.get("castKind") == "NoOp"):
        n = kid(n, 0)
    return n


def field_path(a: dict) -> list | None:
    """The field names, outermost last, of an out-argument `&D.f.g` or
    `&p->f.g` (`D` a variable, `p` a pointer parameter); None for any other
    form (`&D`, `p`, `*p`, an array element), which is never disjoint."""
    n = strip_noop(a)
    if not (n.get("kind") == "UnaryOperator" and n.get("opcode") == "&"):
        return None
    n = strip_noop(kid(n, 0))
    path = []
    while n.get("kind") == "MemberExpr":
        path.append(n.get("name"))
        if n.get("isArrow"):
            b = strip_noop(kid(n, 0))
            while b.get("kind") == "ImplicitCastExpr" and b.get("castKind") == "LValueToRValue":
                b = strip_noop(kid(b, 0))
            if b.get("kind") != "DeclRefExpr":
                return None
            break
        n = strip_noop(kid(n, 0))
    else:
        if n.get("kind") != "DeclRefExpr":
            return None
    if not path:
        return None
    return path[::-1]


def pointer_root(n: dict) -> str:
    """The decl id of the variable (or pointer parameter) a designator of
    fields `D`, `p->f` or `*p` names."""
    while True:
        k = n.get("kind")
        if k == "DeclRefExpr":
            return n["referencedDecl"]["id"]
        if k in ("ParenExpr", "MemberExpr", "UnaryOperator", "ImplicitCastExpr", "CStyleCastExpr"):
            n = kid(n, 0)
        else:
            raise RuntimeError(f"internal: pointer root through {k}")


def check_roots(fn: Func, top: dict, roots: list, n: dict) -> None:
    """Each hoisted out-argument's or inner assignment's root object
    `(root, allowed)` is named nowhere in `top` outside the nodes `allowed`
    (modifying an object and accessing it unsequenced is undefined, C17
    6.5p2). An alias `T *d = (T *)p;` (`cast_away`) names `p`'s object: each
    root is checked with every alias of it."""
    roots = [(r, arg) for root, arg in roots
             for r in {fn.aliases.get(root, root)} |
             {a for a, q in fn.aliases.items() if q == fn.aliases.get(root, root)}]
    for root, arg in roots:
        if mentions_outside(top, root, arg):
            reject(f"an out-argument's object named elsewhere in the statement, or an inner assignment's "
                   f"({line_of(n)}): the same object passed twice or read beside the call or assignment")


def mentions_outside(n, decl_id: str, allowed) -> bool:
    """`n` names `decl_id` outside the node whose `id()` is `allowed` (or
    the nodes whose `id()`s are in the set `allowed`)."""
    allowed = allowed if isinstance(allowed, (set, frozenset)) else {allowed}
    stack = [n]
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            if id(x) in allowed:
                continue
            if x.get("kind") == "DeclRefExpr" and x.get("referencedDecl", {}).get("id") == decl_id:
                return True
            stack.extend(v for v in x.values() if isinstance(v, (dict, list)))
        elif isinstance(x, list):
            stack.extend(x)
    return False


def designator(n: dict) -> bool:
    """A variable, a field of a designator, or an element of one: an lvalue
    naming a declared object (never a call's temporary)."""
    while True:
        k = n.get("kind")
        if k == "DeclRefExpr":
            return n.get("referencedDecl", {}).get("kind") in ("VarDecl", "ParmVarDecl")
        if k == "ParenExpr":
            n = kid(n, 0)
        elif k == "MemberExpr" and not n.get("isArrow"):
            n = kid(n, 0)
        elif (k == "MemberExpr" and n.get("isArrow")) or (k == "UnaryOperator" and n.get("opcode") == "*"):
            # `p->f`, `*p` of a pointer parameter (`check_pointers`).
            return True
        elif k == "ArraySubscriptExpr":
            b = kid(n, 0)
            if b.get("castKind") != "ArrayToPointerDecay":
                # `p[i]` of a walked pointer parameter (`check_pointers`
                # rejects indexing any other pointer).
                return strip_lvalue(b).get("kind") == "DeclRefExpr"
            n = kid(b, 0)
        else:
            return False


def char_const(prog: Program, n: dict) -> int:
    """The value of a CharacterLiteral node: `int`, the raw token one plain
    character or a simple escape denoting exactly clang's value."""
    if n.get("type", {}).get("qualType") != "int" or n.get("kind") != "CharacterLiteral":
        reject(f"character constant of type {n.get('type', {}).get('qualType')} ({line_of(n)})")
    z = int(n["value"])
    loc = n.get("range", {}).get("begin", {})
    loc = loc.get("spellingLoc", loc)
    if loc.get("_file") == prog.src and "offset" in loc:
        tok = prog.text[loc["offset"]:loc["offset"] + loc.get("tokLen", 0)]
        m = re.fullmatch(r"'([^'\\]|\\(.))'", tok)
        if not m:
            reject(f"character constant {tok!r} ({line_of(n)})")
        v = ord(m.group(1)) if len(m.group(1)) == 1 else CHAR_ESCAPES.get(m.group(2), -1)
        if v != z:
            reject(f"character constant {tok!r} read as {z} ({line_of(n)})")
    return z


def check_literal_token(prog: Program, n: dict, z: int) -> None:
    """The raw token of a literal written in the program denotes exactly `z`
    (decimal, octal or hex digits, an optional `u`/`l`/`ll` suffix)."""
    loc = n.get("range", {}).get("begin", {})
    loc = loc.get("spellingLoc", loc)
    if loc.get("_file") != prog.src or "offset" not in loc:
        return   # spelled in a header (limits.h, stdbool.h) or a builtin macro
    tok = prog.text[loc["offset"]:loc["offset"] + loc.get("tokLen", 0)]
    # A suffix (C17 6.4.4.1) chooses the type, which clang's AST carries.
    tok = re.sub(r"([uU](ll|LL|l|L)?|(ll|LL|l|L)[uU]?)$", "", tok)
    if re.fullmatch(r"0[xX][0-9a-fA-F]+", tok):
        v = int(tok, 16)
    elif re.fullmatch(r"0[0-7]*", tok):
        v = int(tok, 8)
    elif re.fullmatch(r"[1-9][0-9]*", tok):
        v = int(tok)
    else:
        reject(f"integer literal {tok!r} ({line_of(n)})")
    if v != z:
        reject(f"integer literal {tok!r} read as {z} ({line_of(n)})")


# --- statements ----------------------------------------------------------------------

COMPOUND_OPS = {"*=": "mul", "/=": "div", "%=": "rem", "+=": "add", "-=": "sub", ">>=": "shr", "<<=": "shl",
                "&=": "band", "^=": "bxor", "|=": "bor"}


def place(ctx: FnCtx, n: dict) -> tuple[str, str, object, bool]:
    """An assignable place: (Lean Place, Lean Expr reading it, type, has an
    index). Index expressions call no function (so reading the place twice,
    for a compound assignment, is the same as once)."""
    k = n.get("kind")
    if k == "ParenExpr":
        return place(ctx, kid(n, 0))
    if k == "DeclRefExpr":
        e = ctx.e_ref(n)
        if not e.code.startswith("(.var "):
            raise RuntimeError(f"internal: assignment to a static const object ({line_of(n)})")
        slot = e.code[len("(.var "):-1]
        return f"(.var {slot})", e.code, e.rep, False
    if k == "MemberExpr" and not n.get("isArrow"):
        p, r, t, ix = place(ctx, kid(n, 0))
        if t[0] == "union" or "(unnamed" in n.get("type", {}).get("qualType", ""):
            reject(f"union member {n['name']} used as a whole ({line_of(n)})")
        names = [f for f, _ in ctx.prog.structs[t[1]]]  # ix: some index of the place may fail
        i = names.index(n["name"])
        return f"(.field {p} {i})", f"(.field {r} {i})", ctx.prog.structs[t[1]][i][1], ix
    if k == "ArraySubscriptExpr":
        b = kid(n, 0)
        d = ctx.ptr_param(b)
        if d is not None and d in ctx.fn.walked:
            # `p[i]` of a walked pointer parameter (`FnCtx.walked_elem`).
            i = ctx.expr(kid(n, 1))
            if i.call:
                reject(f"call in the index of an assigned element ({line_of(n)})")
            e = ctx.walked_elem(d, ctx.walk_index(i, n))
            return e, e, ctx.decl_types[d], True
        if b.get("castKind") != "ArrayToPointerDecay":
            reject(f"indexing through a pointer ({line_of(n)}): only a declared array may be indexed")
        p, r, t, ix = place(ctx, kid(b, 0))
        i = ctx.expr(kid(n, 1))
        if i.call:
            reject(f"call in the index of an assigned element ({line_of(n)})")
        safe = i.const is not None and 0 <= i.const < t[2]
        return f"(.index {p} {as_any_int(i)})", f"(.index {r} {as_any_int(i)})", t[1], ix or not safe
    if k == "UnaryOperator" and n.get("opcode") == "*" and walk_step_of(ctx.fn, kid(n, 0)) is not None:
        if not ctx.step_place:
            reject(f"*p++ of a walked pointer assigned other than by = ({line_of(n)})")
        step = strip_paren(kid(n, 0))
        d = walk_step_of(ctx.fn, step)
        e = ctx.walk_step(d, step)
        return e, e, ctx.decl_types[d], True
    if (k == "MemberExpr" and n.get("isArrow")) or (k == "UnaryOperator" and n.get("opcode") == "*"):
        # `p->f` and `*p` of a pointer parameter: its slot holds the pointee.
        d = ctx.ptr_param(kid(n, 0))
        if d is None:
            raise RuntimeError(f"internal: dereference of other than a pointer parameter ({line_of(n)})")
        s, t = ctx.slots[d], ctx.decl_types[d]
        base, ix = (ctx.walked_elem(d), True) if d in ctx.fn.walked else (f"(.var {s})", False)
        if k == "UnaryOperator":
            return base, base, t, ix
        names = [f for f, _ in ctx.prog.structs[t[1]]]
        i = names.index(n["name"])
        return f"(.field {base} {i})", f"(.field {base} {i})", ctx.prog.structs[t[1]][i][1], ix
    reject(f"assignment to a {k} ({line_of(n)})")


def union_of(n: dict) -> str | None:
    """The union key of the type of expression `n`, else None."""
    qt = anon_union_spelling(n.get("type", {}).get("qualType", ""))
    if re.search(r"\((unnamed|anonymous)", qt):
        return None
    try:
        qt = re.sub(r"^(const )+", "", desugar(qt, "union"))
    except Reject:
        return None
    m = re.fullmatch(r"union ([A-Za-z_][A-Za-z0-9_]*)", qt)
    return m.group(1) if m and m.group(1) in UNIONS else None


def union_access(ctx: FnCtx, n: dict) -> dict | None:
    """An access to an integer object inside a union (Lib/Std.lean
    "Unions"): `u.m` (an integer member), `u.m[i]` (an element of an
    integer array member) or `u.s.f` (a field of a struct member), `u` a
    designator of union type. Returns {"u": the union expression node,
    "k": the object's kind, "off": Lean offset (i64), "lo", "hi": the bytes
    of the union's member, "risky": the offset may be undefined (an index),
    "idx": the index's Ex or None}; None if `n` is no such access."""
    n = strip_paren(n)
    k = n.get("kind")
    if k == "ArraySubscriptExpr":
        b = kid(n, 0)
        if b.get("kind") != "ImplicitCastExpr" or b.get("castKind") != "ArrayToPointerDecay":
            return None
        m = strip_paren(kid(b, 0))
        if m.get("kind") != "MemberExpr" or m.get("isArrow"):
            return None
        u = strip_paren(kid(m, 0))
        key = union_of(u)
        if key is None:
            return None
        mem = UNIONS[key]["members"][m["name"]]
        if mem[0] != "array":
            raise RuntimeError(f"internal: index of union member {m['name']} ({line_of(n)})")
        i = ctx.expr(kid(n, 1))
        esz = KIND_BITS[mem[1]] // 8
        if i.const is not None and 0 <= i.const < mem[2]:
            off, risky = lit_int(i.const * esz, "i64"), False
        else:
            off = f'(.lib "c::uidx" [{as_any_int(i)}, {lit_int(mem[2], "i64")}, {lit_int(esz, "i64")}])'
            risky = True
        return {"u": u, "k": mem[1], "off": off, "lo": 0, "hi": esz * mem[2], "risky": risky, "idx": i}
    if k != "MemberExpr" or n.get("isArrow"):
        return None
    b = strip_paren(kid(n, 0))
    key = union_of(b)
    if key is not None:
        mem = UNIONS[key]["members"][n["name"]]
        if mem[0] == "struct" and mem[3] is not None:
            return None   # a struct member used as a whole (`union_whole`)
        if mem[0] != "int":
            what = "an anonymous struct member" if mem[0] == "struct" else "an array member"
            reject(f"union member {n['name']} used as a whole ({line_of(n)}): {what}; only integer members, "
                   "elements of array members, fields of struct members and struct members of a named type")
        return {"u": b, "k": mem[1], "off": lit_int(0, "i64"), "lo": 0, "hi": KIND_BITS[mem[1]] // 8,
                "risky": False, "idx": None}
    if b.get("kind") == "MemberExpr" and not b.get("isArrow"):
        u = strip_paren(kid(b, 0))
        key = union_of(u)
        if key is None:
            return None
        mem = UNIONS[key]["members"][b["name"]]
        if mem[0] != "struct":
            raise RuntimeError(f"internal: field of union member {b['name']} ({line_of(n)})")
        fk, off = mem[1][n["name"]]
        return {"u": u, "k": fk, "off": lit_int(off, "i64"), "lo": 0, "hi": mem[2], "risky": False, "idx": None,
                "pads": mem[4]}
    return None


def union_whole(n: dict) -> tuple[dict, tuple] | None:
    """`u.s` with `s` a struct member of the union `u` used as a whole (a
    named struct type: an anonymous one has no type an expression could
    name): (the union expression node, the member), else None."""
    n = strip_paren(n)
    if n.get("kind") != "MemberExpr" or n.get("isArrow"):
        return None
    b = strip_paren(kid(n, 0))
    key = union_of(b)
    if key is None:
        return None
    mem = UNIONS[key]["members"][n["name"]]
    return (b, mem) if mem[0] == "struct" and mem[3] is not None else None


def clear_pads(code: str, pads: list) -> str:
    """The union bytes `code` with a struct member's padding bytes never
    written (C17 6.2.6.1p6: a store into a struct object, or into a member
    of one, leaves its padding bytes unspecified; `c::uclear`)."""
    for off, ln in pads:
        code = f'(.lib "c::uclear" [{code}, {lit_int(off, "i64")}, {lit_int(ln, "i64")}])'
    return code


def union_struct_store(code: str, mem: tuple, val: str) -> str:
    """The union bytes `code` with the struct member `mem` set to the record
    `val` (a Lean expression read once per field: a variable or a value
    without calls): each field stored at its offset, the bytes outside the
    member never written (6.2.6.1p7), its padding never written (6.2.6.1p6)."""
    for i, (k, off) in enumerate(mem[1].values()):
        code = (f'(.lib "c::uset{BE_SUFFIX}" [{code}, (.field {val} {i}), {lit_int(off, "i64")}, {lit_int(0, "i64")}, '
                f'{lit_int(mem[2], "i64")}])')
    return clear_pads(code, mem[4])


def union_read(ctx: FnCtx, ua: dict) -> Ex:
    """The value of the union access `ua`."""
    u = ctx.expr(ua["u"])
    parts = [u] + ([ua["idx"]] if ua["idx"] else [])
    if ua["idx"]:
        unsequenced(parts, "union and index", ua["u"])
    code = f'(.lib "c::uget{BE_SUFFIX}" [{lit_int(0, ua["k"])}, {u.code}, {ua["off"]}])'
    return merge(code, int_type(ua["k"]), parts, risky=True)


def union_store(ctx: FnCtx, ua: dict, value: str) -> str:
    """The statement storing `value` (of the access's kind) in `ua`; a store
    into a field of a struct member leaves that struct's padding bytes
    never written (C17 6.2.6.1p6)."""
    pl, rd, t, _ = place(ctx, ua["u"])
    code = (f'(.lib "c::uset{BE_SUFFIX}" [{rd}, {value}, {ua["off"]}, '
            f'{lit_int(ua["lo"], "i64")}, {lit_int(ua["hi"], "i64")}])')
    return f'(.assign {pl} {clear_pads(code, ua.get("pads", []))})'


def compound_assign(ctx: FnCtx, n: dict) -> tuple[str, object, Ex, dict | None]:
    """`E1 op= E2` is `E1 = (T)((L)E1 op E2)` (C17 6.5.16.2p3): `L` is
    clang's `computeLHSType` (the promoted, usually converted, type of
    `E1`), the operation is done there, and the result converted back to
    `E1`'s type `T` (and wrapped to a bit-field's width); `E2` already has
    type `L` (a shift's count, any promoted type). Returns (the Lean value
    stored, `T`, `E2`, the union access or None); the place's index and
    `E2` are unsequenced (`Stmts.order`). A union member's place is the
    C library's bytes (`union_access`): its value is read with
    `union_read` and stored with `union_store`."""
    op = n["opcode"]
    ua = union_access(ctx, kid(n, 0))
    if ua is not None:
        p, r, t, ix = None, union_read(ctx, ua).code, int_type(ua["k"]), ua["risky"]
    else:
        p, r, t, ix = place(ctx, kid(n, 0))
    k = kind_of(t)
    if k is None:
        reject(f"compound assignment {op} to a non-int ({line_of(n)})")
    where = f"compound assignment, {line_of(n)}"
    lk = kind_of(parse_type(node_qt(n.get("computeLHSType", {}), where), ctx.prog.structs, where))
    rk = kind_of(parse_type(node_qt(n.get("computeResultType", {}), where), ctx.prog.structs, where))
    if lk is None or lk != rk:
        raise RuntimeError(f"internal: compound assignment computed at {lk}, result {rk} ({line_of(n)})")
    e = ctx.expr(kid(n, 1))
    if ix and e.call:
        reject(f"unsequenced call and operation that may fail (assignment to an element, {line_of(n)}): "
               "the evaluation order is unspecified")
    rhs = as_any_int(e) if op[:-1] in SHIFTS else as_kind(e, lk)
    code = conv_to(k, lk, binop_code(COMPOUND_OPS[op], conv_to(lk, k, r), rhs))
    if ua is not None:
        return code, t, e, ua
    return bitfield_store(place_bitfield(ctx, kid(n, 0)), code), t, e, None


def place_root(n: dict) -> str:
    """The decl id of the variable (or pointer parameter) whose object the
    place `n` (a variable, `.` field, element, `*p`, `p->f`) is part of."""
    while True:
        k = n.get("kind")
        if k == "DeclRefExpr":
            return n["referencedDecl"]["id"]
        if k == "ArraySubscriptExpr":
            n = kid(kid(n, 0), 0)
        elif k in ("ParenExpr", "MemberExpr", "UnaryOperator", "ImplicitCastExpr"):
            n = kid(n, 0)
        else:
            raise RuntimeError(f"internal: place root through {k}")


def place_bitfield(ctx: FnCtx, n: dict) -> tuple[int, bool] | None:
    """The bit-field (width, signed) the place `n` designates, else None."""
    n = strip_paren(n)
    if n.get("kind") == "MemberExpr":
        return ctx.prog.bitfield_ids.get(n.get("referencedMemberDecl"))
    return None


class Stmts:
    def __init__(self, ctx: FnCtx):
        self.ctx = ctx
        # The enclosing jump targets, innermost last: "loop", the slot of
        # a switch's continue flag (`s_switch`), or "goto" (a block holding
        # labels, `goto_block`).
        self.targets: list = []
        # The slot of the pending jump (`goto_block`), allocated at the first
        # goto: -1 none, a label's code, `PENDING_BREAK` or `PENDING_CONTINUE`.
        self.gj: int | None = None

    def stmt(self, n: dict) -> str:
        k = n.get("kind")
        rule = STMT_RULES.get(k)
        if rule is None:
            if k in EXPR_RULES:
                reject(f"expression statement without effect or outside the slice ({k}, {line_of(n)})")
            v, r = kinds.classify("stmt", k) if k in KINDS_INV["stmt"] else (kinds.REJECTED, "")
            reject(f"{r or 'statement'} ({k}, {line_of(n)})")
        if k in HOISTING:
            return self.hoisting(n, lambda: rule(self, n))
        return rule(self, n)

    def hoisting(self, n: dict, f) -> str:
        """Translate a statement (or an `if`'s condition, `cond`) whose
        expressions may contain calls with out-parameters (`out_call`): they
        run first, then the statement."""
        pre, code = self.hoist_parts(n, f)
        return code if not pre else "(.block [" + ", ".join(pre + [code]) + "])"

    def cond_parts(self, stmt: dict, cond: dict, loop: bool, f) -> tuple[list[str], str]:
        """The hoisted statements and the code of `f()`, the controlling
        expression `cond` of `stmt` (`if`, `switch`, `while`, `for`), where
        an assignment may be hoisted (`FnCtx.e_assign`); in a loop's
        (`loop`) nothing else may be."""
        c = self.ctx
        saved = (c.cond_assign, c.loop_cond)
        c.cond_assign, c.loop_cond = True, loop
        try:
            return self.hoist_parts(cond, f, top=cond)
        finally:
            c.cond_assign, c.loop_cond = saved

    def loop_code(self, pre: list[str], c: str, body: str, step: str) -> str:
        """`while (c) body` with `step` (a `for`'s): with hoisted statements
        `pre` of the condition (`cond_parts`), they run before every test:
        `loop true { pre; if (!c) break; body } step` (a `continue` in
        `body` runs `step` and then `pre` and the test, as in C)."""
        if not pre:
            return f"(.loop {c} {body} {step})"
        test = f"(.ite {c} .skip .brk)"
        return f"(.loop (.lit (.bool true)) (.block [{', '.join(pre + [test, body])}]) {step})"

    def hoist_parts(self, n: dict, f, top: dict | None = None) -> tuple[list[str], str]:
        c = self.ctx
        saved = (c.hoisted, c.hoist_ok, c.out_roots)
        c.hoisted, c.hoist_ok, c.out_roots = [], True, []
        try:
            code = f()
            pre, roots = c.hoisted, c.out_roots
        finally:
            c.hoisted, c.hoist_ok, c.out_roots = saved
        if not pre:
            return [], code
        if top is None:
            top = n if n.get("kind") not in ("IfStmt", "SwitchStmt") else n.get("inner", [])[0]
        if n.get("kind") == "VarDecl":
            top = n["inner"][-1]
        check_roots(self.ctx.fn, top, roots, n)
        return pre, code

    def s_block(self, n):
        if id(n) in self.ctx.prog.label_blocks:
            return self.goto_block(n)
        return "(.block [" + ", ".join(self.stmt(c) for c in n.get("inner", []) if id(c) not in SKIP_IDS) + "])"

    def pending(self) -> int:
        if self.gj is None:
            self.gj = self.ctx.new_slot(f"$goto{id(self)}", ("int",))
        return self.gj

    def goto_block(self, n):
        """A block holding labels that gotos target (`check_gotos`), C17
        6.8.6.1: its statements split at each targeted label chain into
        segments 0..m; a fresh local `e` holds the entry segment (0 at
        first). An inner loop that runs once executes each segment `i` with
        `e <= i` in order; a `goto L` (`s_goto`) sets the pending jump
        `gj` to `L`'s code and breaks out of every construct up to this
        block (each loop, switch and goto block whose body holds a goto
        checks `gj` after it, `after_jump`). Then an outer loop dispatches:
        if `gj` is the code of one of this block's labels, `e` becomes its
        segment, `gj` none, and the inner loop runs again (a jump forward
        or backward); otherwise the block is done (`gj` none: it ended
        normally; else a jump further out, `after_jump`). A `break` or
        `continue` inside it for an enclosing loop or switch sets `gj` to
        `PENDING_BREAK` / `PENDING_CONTINUE` and breaks out the same way."""
        segs = self.ctx.prog.label_blocks[id(n)]
        gj = self.pending()
        codes = self.ctx.prog.label_codes[self.ctx.fn.name]
        e = self.ctx.new_slot(f"$gotoseg{id(n)}", ("int",))
        parts: list[list[str]] = [[]]
        self.targets.append("goto")
        try:
            for c in n.get("inner", []):
                if id(c) in SKIP_IDS:
                    continue
                if c.get("kind") == "LabelStmt":
                    x, chain = c, []
                    while x.get("kind") == "LabelStmt":
                        chain.append(x.get("declId"))
                        x = kid(x, 0)
                    if any(t in segs for t in chain):
                        parts.append([])
                parts[-1].append(self.stmt(c))
        finally:
            self.targets.pop()
        run = [f"(.ite (.cmp .le (.var {e}) {lit_int(i)}) (.block [{', '.join(p)}]) .skip)"
               for i, p in enumerate(parts)]
        dispatch = ".brk"
        for t, si in sorted(segs.items(), key=lambda kv: -codes[kv[0]]):
            dispatch = (f"(.ite (.cmp .eq (.var {gj}) {lit_int(codes[t])}) (.block [(.assign (.var {e}) "
                        f"{lit_int(si)}), (.assign (.var {gj}) {lit_int(-1)})]) {dispatch})")
        inner = f"(.loop (.lit (.bool true)) (.block [{', '.join(run + ['.brk'])}]) .skip)"
        out = [f"(.decl {e} {lit_int(0)})", f"(.loop (.lit (.bool true)) (.block [{inner}, {dispatch}]) .skip)"]
        return "(.block [" + ", ".join(out + self.after_jump()) + "])"

    def after_jump(self) -> list[str]:
        """After a construct a pending jump may leave (`goto_block`): carry
        it on. A goto further out breaks the enclosing loop, switch or goto
        block; a pending `break` / `continue` is done here if the innermost
        enclosing target is its loop or switch, else carried on. Nothing
        outside every target: no jump can be pending there."""
        if not self.targets or self.gj is None:
            return []
        gj = self.gj
        t = self.targets[-1]
        if t == "goto":
            brk = cont = ".brk"
        else:
            clear = f"(.assign (.var {gj}) {lit_int(-1)})"
            brk = f"(.block [{clear}, .brk])"
            cont = f"(.block [{clear}, {self.s_continue({})}])"
        return [f"(.ite (.cmp .eq (.var {gj}) {lit_int(-1)}) .skip (.ite (.cmp .eq (.var {gj}) "
                f"{lit_int(PENDING_BREAK)}) {brk} (.ite (.cmp .eq (.var {gj}) {lit_int(PENDING_CONTINUE)}) {cont} "
                f".brk)))"]

    def jumps(self, n: dict, code: str) -> str:
        """`code` of a loop or switch `n`, then `after_jump` if a goto inside
        it may leave it."""
        if self.gj is None or not contains_kind(n, "GotoStmt"):
            return code
        rest = self.after_jump()
        return code if not rest else "(.block [" + ", ".join([code] + rest) + "])"

    def s_goto(self, n):
        """`goto L;` (`goto_block`): the pending jump is `L`'s code, then out."""
        code = self.ctx.prog.label_codes[self.ctx.fn.name][n["targetLabelDeclId"]]
        return f"(.block [(.assign (.var {self.pending()}) {lit_int(code)}), .brk])"

    def s_labelled(self, n):
        """`L: s` (`check_gotos` admitted where it is): `s`; `goto_block`
        splits the block at it."""
        return self.stmt(kid(n, 0))

    def s_null(self, n):
        return ".skip"

    def s_decl(self, n):
        out = []
        for d in n.get("inner", []):
            if d.get("kind") == "EnumDecl":
                reject(f"enum in a block ({line_of(d)}): enums at file scope only")
            if d.get("kind") == "TypedefDecl":
                reject(f"typedef in a block ({d.get('name')}, {line_of(d)}): typedefs at file scope only")
            if id(d) in ANON_UNION_DECLS:
                continue   # `union { ... } u;` (`block_anon_unions`)
            if d.get("kind") != "VarDecl":
                v, r = kinds.classify("decl", d.get("kind", "")) if d.get("kind") in KINDS_INV["decl"] \
                    else (kinds.REJECTED, "")
                reject(f"{r or 'declaration'} in a block ({d.get('kind')}, {line_of(d)})")
            check_name(d.get("name", ""), "variable", file_scope=False)
            if id(d) in SKIP_IDS:
                continue   # a guard's fallback local (`find_guards`)
            if d.get("id") in self.ctx.fn.aliases:
                # `T *d = (T *)p;` (`cast_away`): `d` is `p`.
                pid = self.ctx.fn.aliases[d["id"]]
                self.ctx.slots[d["id"]] = self.ctx.slots[pid]
                self.ctx.decl_types[d["id"]] = self.ctx.decl_types[pid]
                out.append(".skip")
                continue
            if d["id"] in self.ctx.prog.globals:
                continue   # a block-scope static const object (`block_static_consts`)
            if d["id"] in self.ctx.fn.table_ptrs:
                # `const T *ip = t[i];` (`table_pointers`): the row's value
                # and the offset (`&t[i][k]`: k, checked by `c::ptr_off`).
                init = self.ctx.fn.table_ptrs[d["id"]]
                def tp(d=d, init=init):
                    ctx = self.ctx
                    if init.get("kind") == "UnaryOperator":
                        e = strip_paren(kid(init, 0))
                        arr = ctx.expr(kid(kid(e, 0), 0))
                        k = ctx.expr(kid(e, 1))
                        unsequenced([arr, k], "array and index", e)
                        off = ptr_off(arr.code, f"(.conv .i128 {ctx.walk_index(k, e)})")
                    else:
                        arr = ctx.expr(kid(init, 0))
                        off = lit_int(0, "i128")
                    slot = ctx.new_slot(d["id"], arr.rep[1])
                    return f'(.decl {slot} (.mkRecord "$ptr" [{arr.code}, {off}]))'
                out.append(self.hoisting(d, tp))
                continue
            if d["id"] in self.ctx.fn.ends:
                # `const T *end = p + n;` (`end_pointers`): its offset;
                # `const T *end;`: none until its one `end = p + n;`.
                t = int_type("i128")
                if not d.get("inner"):
                    out.append(f"(.declUninit {self.ctx.new_slot(d['id'], t)})")
                    continue
                code = self.hoisting(d, lambda: f"(.decl {self.ctx.new_slot(d['id'], t)} "
                                                f"{self.ctx.ptr_offset(d['inner'][-1]).code})")
                out.append(code)
                continue
            if d.get("storageClass"):
                register_ok(self.ctx.prog, d, node_qt(d["type"], f"variable {d['name']}"),
                            f"variable {d['name']}, {line_of(d)}")
            t = parse_type(node_qt(d["type"], f"variable {d['name']}"), self.ctx.prog.structs, f"variable {d['name']}",
                           allow_array=True, allow_const=True)
            if t[0] == "union" and "init" not in d and not d.get("inner"):
                # A union without an initializer: no byte written; reading
                # one is `ub` (Lib/Std.lean "Unions").
                out.append(f"(.decl {self.ctx.new_slot(d['id'], t)} (.lit {union_bytes(t, 'none')}))")
                continue
            if "init" not in d and not d.get("inner"):
                # `T x;` (README, "Uninitialised locals"): a scalar only;
                # `check_assigned` proved every read follows an assignment.
                # The core's `declUninit` makes a missed read `ub`, never a value.
                if t[0] == "array":
                    reject(f"declaration without an initializer of an array or struct (an array, no per-element tracking: {d['name']}, {line_of(d)})")
                if t[0] == "struct":
                    # A struct: `check_assigned` proved each scalar leaf is
                    # assigned before any read of it, so its initial value
                    # is never observed; it is the zero value (the core's
                    # field write reads the record first).
                    out.append(f"(.decl {self.ctx.new_slot(d['id'], t)} (.lit {zero_val(t, self.ctx.prog.structs)}))")
                    continue
                out.append(f"(.declUninit {self.ctx.new_slot(d['id'], t)})")
                continue
            if "init" not in d or not d.get("inner"):
                reject(f"declaration without an initializer ({d['name']}, {line_of(d)})")
            if d.get("init") != "c":
                reject(f"initialization style {d.get('init')} ({d['name']}, {line_of(d)})")
            init = d["inner"][-1]
            if mentions(init, d["id"]):
                reject(f"variable {d['name']} used in its own initializer ({line_of(d)})")
            code = self.hoisting(d, lambda: f"(.decl {self.ctx.new_slot(d['id'], t)} {self.ctx.init(init, t).code})")
            out.append(code)
        if not out:
            return ".skip"
        return out[0] if len(out) == 1 else "(.block [" + ", ".join(out) + "])"

    def s_if(self, n):
        inner = n.get("inner", [])
        if n.get("hasInit") or n.get("hasVar"):
            reject(f"if with a declaration ({line_of(n)})")
        if id(n) in TW_GUARDS:
            # `if (p) *p = e;` (`find_guards`), possibly with an else not
            # naming `p`, or `if (!p) E else *p = e;`: the test is p's
            # presence flag.
            w, o = TW_BRANCH[id(n)]
            t = self.stmt(inner[w])
            e = self.stmt(inner[o]) if o is not None else ".skip"
            return f"(.ite (.var {self.ctx.slots['present:' + TW_GUARDS[id(n)]]}) {t} {e})"
        t = self.stmt(inner[1])
        e = self.stmt(inner[2]) if n.get("hasElse") else ".skip"
        pre, c = self.cond_parts(n, inner[0], False, lambda: as_cond(self.ctx.expr(inner[0])))
        code = f"(.ite {c} {t} {e})"
        return code if not pre else "(.block [" + ", ".join(pre + [code]) + "])"

    def loop_body(self, n: dict) -> str:
        self.targets.append("loop")
        try:
            return self.stmt(n)
        finally:
            self.targets.pop()

    def s_while(self, n):
        if n.get("hasVar"):
            reject(f"while with a declaration ({line_of(n)})")
        pre, c = self.cond_parts(n, kid(n, 0), True, lambda: as_cond(self.ctx.expr(kid(n, 0))))
        return self.jumps(n, self.loop_code(pre, c, self.loop_body(kid(n, 1)), ".skip"))

    def s_do(self, n):
        body = self.loop_body(kid(n, 0))
        c = self.ctx.expr(kid(n, 1))
        return self.jumps(n, f"(.doWhile {body} {as_cond(c)})")

    def s_switch(self, n):
        """`switch (e) body` (C17 6.8.4.2), the labels `case c:` and
        `default:` directly in the body's top-level statement list
        (`switch_items`). The controlling expression is evaluated once into
        a fresh local `t` (clang's AST carries its promotion); the entry
        index `k` is the position of the first item labelled by a case equal
        to `t` (each case constant converted to `t`'s type, 6.8.4.2p5), else
        the `default:` item's, else past the last item. Then a loop that
        runs once executes each item `i` with `k <= i` in order (falling
        through) and leaves by `break`, which C's `break` in the body also
        does. A `continue` in the body (not in a nested loop) belongs to the
        enclosing loop: it sets the switch's flag and breaks out, and the
        flag continues the enclosing loop after the switch."""
        if n.get("hasInit") or n.get("hasVar"):
            reject(f"switch with a declaration ({line_of(n)})")
        ctx = self.ctx
        cond = kid(n, 0)
        ct = ctx.ty(cond)
        k = kind_of(ct)
        if k is None:
            raise RuntimeError(f"internal: switch on {ct} ({line_of(n)})")
        items = switch_items(ctx.prog, n, k, ctx.fn.ret)
        # Fresh locals: the value, the entry index, the continue flag.
        tv = ctx.new_slot(f"$switch{id(n)}t", ct)
        ki = ctx.new_slot(f"$switch{id(n)}k", ("int",))
        fl = ctx.new_slot(f"$switch{id(n)}c", ("bool",))
        self.targets.append(fl)
        try:
            codes = [self.stmt(s) for s, _, _ in items]
        finally:
            self.targets.pop()
        uses_flag = any(f"(.var {fl})" in c for c in codes)
        default = next((i for i, (_, _, d) in enumerate(items) if d), len(items))
        entry = lit_int(default)
        for i in reversed(range(len(items))):
            for v in reversed(items[i][1]):
                entry = f"(.cond (.cmp .eq (.var {tv}) {lit_int(v, k)}) {lit_int(i)} {entry})"
        run = [f"(.ite (.cmp .le (.var {ki}) {lit_int(i)}) {c} .skip)" for i, c in enumerate(codes)]
        pre, hc = self.cond_parts(n, cond, False, lambda: f"(.decl {tv} {as_kind(ctx.expr(cond), k)})")
        head = hc if not pre else "(.block [" + ", ".join(pre + [hc]) + "])"
        out = [head, f"(.decl {ki} {entry})"]
        if uses_flag:
            out.append(f"(.decl {fl} (.lit (.bool false)))")
        out.append(f"(.loop (.lit (.bool true)) (.block [{', '.join(run + ['.brk'])}]) .skip)")
        if uses_flag:
            out.append(f"(.ite (.var {fl}) {self.s_continue(n)} .skip)")
        return self.jumps(n, "(.block [" + ", ".join(out) + "])")

    def s_label(self, n):
        reject(f"case or default label not directly in a switch body's statement list ({line_of(n)})")

    def s_for(self, n):
        init, var, cond, inc, body = (n.get("inner", []) + [{}] * 5)[:5]
        if var:
            reject(f"for with a condition declaration ({line_of(n)})")
        i = self.stmt(init) if init else ".skip"
        pre, c = self.cond_parts(n, cond, True, lambda: as_cond(self.ctx.expr(cond))) if cond \
            else ([], "(.lit (.bool true))")
        st = self.stmt(inc) if inc else ".skip"
        return self.jumps(n, f"(.block [{i}, {self.loop_code(pre, c, self.loop_body(body), st)}])")

    def s_return(self, n):
        inner = [c for c in n.get("inner", []) if c]
        if not inner:
            return out_return(self.ctx, None)
        if self.ctx.fn.ret_ptr is not None:
            # `return p;` / `return g(..., p, ...);` of the returned
            # out-parameter (`ret_ptr_param`): the call runs, `p` is the
            # caller's own object, copied out.
            # With `ret_null` the result is its presence bit: false for
            # `return NULL;`, the callee's for `return g(...)` of a callee
            # that may return null.
            if is_null_constant(inner[0]):
                return out_return(self.ctx, "(.lit (.bool false))") if self.ctx.fn.ret_null else \
                    out_return(self.ctx, None)
            y = strip_lvalue(strip_noop(inner[0]))
            flag = "(.lit (.bool true))" if self.ctx.fn.ret_null else None
            if y.get("kind") != "CallExpr":
                return out_return(self.ctx, flag)
            e = self.ctx.expr(y)
            if not self.ctx.fn.ret_null:
                return f"(.block [(.eval {e.code}), {out_return(self.ctx, None)}])"
            if e.rep == ("bool",):
                return out_return(self.ctx, e.code)
            return f"(.block [(.eval {e.code}), {out_return(self.ctx, flag)}])"
        e = self.ctx.expr(inner[0])
        if self.ctx.fn.ret == ("void",):
            reject(f"return with a value in a void function ({line_of(n)})")
        k = kind_of(self.ctx.fn.ret)
        code = as_kind(e, k) if k else e.code
        return out_return(self.ctx, code)

    def s_break(self, n):
        # In a goto block (`goto_block`) inside its loop or switch: pending.
        if self.targets and self.targets[-1] == "goto":
            return f"(.block [(.assign (.var {self.pending()}) {lit_int(PENDING_BREAK)}), .brk])"
        return ".brk"

    def s_continue(self, n):
        # In a switch body: the enclosing loop's continue, through the
        # switch's flag (`s_switch`); in a goto block, pending (`goto_block`).
        t = self.targets[-1] if self.targets else "loop"
        if t == "loop":
            return ".cont"
        if t == "goto":
            return f"(.block [(.assign (.var {self.pending()}) {lit_int(PENDING_CONTINUE)}), .brk])"
        return f"(.block [(.assign (.var {t}) (.lit (.bool true))), .brk])"

    def s_call(self, n):
        return f"(.eval {self.ctx.expr(n).code})"

    def s_binary(self, n):
        if n.get("opcode") == ",":
            # `a, b;` (also a `for` header's init and step): `a` then `b`,
            # each a statement, or an expression evaluated and discarded.
            return f"(.block [{self.comma_operand(kid(n, 0))}, {self.comma_operand(kid(n, 1))}])"
        if n.get("opcode") != "=":
            reject(f"expression statement without effect ({n.get('opcode')}, {line_of(n)})")
        lhs = strip_paren(kid(n, 0))
        if id(lhs) in self.ctx.fn.end_assigns:
            # `end = p + n;` of an end pointer (`end_pointers`): its offset.
            d = lhs["referencedDecl"]["id"]
            return f"(.assign (.var {self.ctx.slots[d]}) {self.ctx.ptr_offset(kid(n, 1)).code})"
        ua = union_access(self.ctx, kid(n, 0))
        if ua is not None:
            e = self.ctx.init(kid(n, 1), int_type(ua["k"]))
            self.order(ua["risky"], e, n)
            return union_store(self.ctx, ua, e.code)
        uw = union_whole(kid(n, 0))
        if uw is not None:
            # `u.s = v;`: `v` into a fresh local, then each field stored.
            mem = uw[1]
            e = self.ctx.init(kid(n, 1), ("struct", mem[3]))
            pl, rd, _, _ = place(self.ctx, uw[0])
            tmp = self.ctx.new_slot(f"$uwhole{id(n)}", ("struct", mem[3]))
            return f"(.block [(.decl {tmp} {e.code}), (.assign {pl} {union_struct_store(rd, mem, f'(.var {tmp})')})])"
        inner = chained_inner(kid(n, 1))
        if inner is not None:
            return self.chained_assign(n, inner)
        self.ctx.step_place = True
        try:
            p, _, t, ix = place(self.ctx, kid(n, 0))
        finally:
            self.ctx.step_place = False
        e = self.ctx.init(kid(n, 1), t)
        self.order(ix, e, n)
        return f"(.assign {p} {bitfield_store(place_bitfield(self.ctx, kid(n, 0)), e.code)})"

    def chained_assign(self, n: dict, inner: dict) -> str:
        """`a = b = e;` as a statement (also longer chains, `a = b = c = e;`):
        the inner assignment `b = e` as its own statement, then `a` gets the
        value of `b` after it (C17 6.5.16p3: the value of an assignment
        expression is that of its left operand after the assignment),
        converted to `a`'s type by clang's casts around the inner assignment.
        Reading `b` back is that value: nothing runs between the store and
        the read. Only for places without an index, a bit-field, a union
        member or `volatile`, and only when the two places are distinct
        objects (neither contains the other: different variables, different
        fields of one struct); `x = x = e` updates `x` twice unsequenced
        (C17 6.5.16p3, 6.5p2) and is rejected."""
        outer = kid(n, 0)
        for q in (outer, kid(inner, 0)):
            qt = q.get("type", {}).get("qualType", "")
            if union_access(self.ctx, q) is not None or union_whole(q) is not None:
                reject(f"chained assignment to a union member ({line_of(n)}): only a single assignment")
            if place_bitfield(self.ctx, q) is not None:
                reject(f"chained assignment to a bit-field ({line_of(n)}): only a single assignment")
            if "volatile" in qt:
                reject(f"chained assignment to a volatile object ({line_of(n)})")
        first = self.s_binary(inner)
        p, _, t, ix = place(self.ctx, outer)
        pi, _, _, ixi = place(self.ctx, kid(inner, 0))
        if ix or ixi:
            reject(f"chained assignment through an index ({line_of(n)}): only to variables and fields")
        if pi in p or p in pi:
            reject(f"chained assignment to overlapping objects ({line_of(n)}): the object is updated twice, "
                   "unsequenced (C17 6.5.16p3, 6.5p2)")
        read = {"kind": "ImplicitCastExpr", "castKind": "LValueToRValue", "type": inner.get("type"),
                "valueCategory": "prvalue", "range": inner.get("range"), "inner": [kid(inner, 0)]}
        e = self.ctx.init(replace_node(kid(n, 1), inner, read), t)
        return f"(.block [{first}, (.assign {p} {e.code})])"

    def comma_operand(self, n: dict) -> str:
        """An operand of a comma operator at statement level: an assignment,
        a call, `++`/`--`, a `(void)` cast or another comma as the statement
        it would be alone; any other expression is evaluated and its value
        discarded (C17 6.5.17p2), keeping the abrupt ends of its evaluation."""
        x = strip_paren(n)
        effect = x.get("kind") in ("CallExpr", "CompoundAssignOperator", "CStyleCastExpr") or \
            (x.get("kind") == "BinaryOperator" and x.get("opcode") in ("=", ",")) or \
            (x.get("kind") == "UnaryOperator" and x.get("opcode") in ("++", "--"))
        if effect:
            return self.stmt(x)
        return self.hoisting(x, lambda: f"(.eval {self.ctx.expr(x).code})")

    def s_compound(self, n):
        """`E1 op= E2;` (`compound_assign`); `p += k;` and `p -= k;` of a
        walked pointer parameter (`FnCtx.walk_move`)."""
        lhs = strip_paren(kid(n, 0))
        if lhs.get("kind") == "DeclRefExpr" and lhs.get("referencedDecl", {}).get("id") in self.ctx.fn.walked:
            if n["opcode"] not in ("+=", "-="):
                raise RuntimeError(f"internal: {n['opcode']} of a pointer ({line_of(n)})")
            return self.ctx.walk_move(lhs["referencedDecl"]["id"], n["opcode"], self.ctx.expr(kid(n, 1)), n)
        code, _, _, ua = compound_assign(self.ctx, n)
        if ua is not None:
            return union_store(self.ctx, ua, code)
        return f"(.assign {place(self.ctx, kid(n, 0))[0]} {code})"

    def s_unary(self, n):
        op = n.get("opcode")
        if op not in ("++", "--"):
            reject(f"expression statement without effect ({op}, {line_of(n)})")
        d = walk_step_of(self.ctx.fn, n)
        if d is not None:
            return self.ctx.walk_move(d, op, None, n)
        ua = union_access(self.ctx, kid(n, 0))
        if ua is not None:
            p, r, t = None, union_read(self.ctx, ua).code, int_type(ua["k"])
        else:
            p, r, t, _ = place(self.ctx, kid(n, 0))
        k = kind_of(t)
        if k is None:
            reject(f"{op} on a non-int ({line_of(n)})")
        # `E++` is `E += 1` (C17 6.5.2.4p2, 6.5.3.1p2): done in the promoted type.
        pk = promoted(k)
        step = f"(.bin .{'add' if op == '++' else 'sub'} {conv_to(pk, k, r)} {lit_int(1, pk)})"
        if ua is not None:
            return union_store(self.ctx, ua, conv_to(k, pk, step))
        return f"(.assign {p} {bitfield_store(place_bitfield(self.ctx, kid(n, 0)), conv_to(k, pk, step))})"

    def s_paren(self, n):
        return self.stmt(kid(n, 0))

    def s_void_cast(self, n):
        """`(void)e;` (C17 6.3.2.2): `e` is evaluated for its side effects and
        its value discarded: `(void)0` (an empty assertion macro),
        `(void)x` (an unused value), `(void)f(x)` (a discarded result).
        Any other cast as a statement has no effect."""
        if n.get("castKind") != "ToVoid":
            reject(f"expression statement without effect (cast, {line_of(n)})")
        x = kid(n, 0)
        e = self.ctx.expr(x)
        return f"(.eval {e.code})"

    def order(self, indexed: bool, e: Ex, n: dict) -> None:
        """`p = e`: the place's index and `e` are unsequenced (C17 6.5.16p3)."""
        if indexed and e.call and not e.ubonly:
            reject(f"unsequenced call and operation that may fail (assignment to an element, {line_of(n)}): "
                   "the evaluation order is unspecified")


def switch_items(prog: Program, n: dict, k: str, fn_ret) -> list[tuple[dict, list[int], bool]]:
    """The statements of a switch body (C17 6.8.4.2) as (statement, its case
    values, whether it is labelled `default:`): the body's top-level
    statements, each with the chain of labels directly before it. A label
    anywhere else (inside a nested block, `if` or loop: a jump into it) is
    rejected, as is a declaration at the top level of the body followed by a
    label (a jump past it into its scope; C17 6.8.4.2p2 forbids it only for
    variably modified types, but its object would be indeterminate). Case
    constants (`const_int`, checked against clang's evaluation) are converted
    to the promoted controlling type `k` (6.8.4.2p5, modulo 2^N); a literal
    whose type is not `int` converted to a signed type that cannot hold it is
    rejected (`literal_narrowing`); duplicates do not compile."""
    body = kid(n, 1)
    stmts = body.get("inner", []) if body.get("kind") == "CompoundStmt" else [body]
    items = []
    for s0 in stmts:
        vals, dflt, s = [], False, s0
        while s.get("kind") in ("CaseStmt", "DefaultStmt"):
            if s["kind"] == "DefaultStmt":
                dflt = True
                s = kid(s, 0)
                continue
            if n.get("caseStmtIsGNURange") or s.get("caseStmtIsGNURange") or len(s.get("inner", [])) != 2:
                reject(f"case range ({line_of(s)})")
            vals.append(case_value(prog, kid(s, 0), k))
            s = kid(s, 1)
        items.append((s, vals, dflt))
    seen = [v for _, vs, _ in items for v in vs]
    if len(set(seen)) != len(seen) or sum(d for _, _, d in items) > 1:
        raise RuntimeError(f"internal: duplicate case labels ({line_of(n)})")
    # A switch on an enum type covering every constant, without `default`:
    # clang's -Wreturn-type takes it as exhaustive, but the value may be
    # any of the compatible type's, so the end of a non-void function after
    # it could be reached unseen (undefined if the caller uses the value).
    e = kid(n, 0)
    while e.get("kind") in ("ImplicitCastExpr", "ParenExpr"):
        e = kid(e, 0)
    sps = [re.sub(r"^((const|volatile) )+", "", e.get("type", {}).get(f, "")) for f in ("qualType", "desugaredQualType")]
    if is_enum_type(e.get("type", {})) and not any(d for _, _, d in items) and fn_ret != ("void",):
        vals = next((ENUM_VALS[sp] for sp in sps if sp in ENUM_VALS), None)
        if vals is None:
            reject(f"switch on an enum type without default in a non-void function ({line_of(n)}): add a default")
        lo, hi = kind_range(k)
        if {(v - lo) % (hi - lo + 1) + lo for v in vals} <= set(seen):
            reject(f"switch on an enum covering every constant without default in a non-void function "
                   f"({line_of(n)}): clang assumes it exhaustive; add a default")
    labelled = [i for i, (_, vs, d) in enumerate(items) if vs or d]
    for i, (s, _, _) in enumerate(items):
        if s.get("kind") == "DeclStmt" and labelled and i < labelled[-1]:
            reject(f"declaration jumped over by a case label ({line_of(s)}): declare it in a block")
    # Labels elsewhere in the body (outside nested switches).
    stack = [s for s, _, _ in items]
    while stack:
        x = stack.pop()
        if not isinstance(x, dict) or x.get("kind") == "SwitchStmt":
            continue
        if x.get("kind") in ("CaseStmt", "DefaultStmt"):
            reject(f"case or default label not directly in a switch body's statement list ({line_of(x)})")
        stack.extend(c for c in x.get("inner", []) if c)
    return items


def switch_kind(prog: Program, n: dict) -> str:
    """The kind of a switch's promoted controlling expression."""
    where = f"switch, {line_of(n)}"
    k = kind_of(parse_type(node_qt(kid(n, 0).get("type", {}), where), prog.structs, where, allow_const=True))
    if k is None:
        raise RuntimeError(f"internal: switch on a non-integer ({where})")
    return k


def case_value(prog: Program, x: dict, k: str) -> int:
    """A case constant converted to the controlling type of kind `k`."""
    cast = None
    if x.get("kind") == "ImplicitCastExpr":
        if x.get("castKind") != "IntegralCast":
            raise RuntimeError(f"internal: case constant {x.get('castKind')} ({line_of(x)})")
        cast, x = x, kid(x, 0)
    if x.get("kind") != "ConstantExpr":
        raise RuntimeError(f"internal: case constant {x.get('kind')} ({line_of(x)})")
    if cast is not None:
        literal_narrowing({**cast, "inner": [kid(x, 0)]}, k)
    jk, z = const_int(prog, kid(x, 0))
    if "value" in x and int(x["value"]) != z:
        raise RuntimeError(f"internal: case constant folded to {z}, clang says {x['value']} ({line_of(x)})")
    if cast is None and jk != k:
        raise RuntimeError(f"internal: case constant of {jk} in a switch on {k} ({line_of(x)})")
    lo, hi = kind_range(k)
    return (z - lo) % (hi - lo + 1) + lo


def out_return(ctx: FnCtx, code: str | None) -> str:
    """`return e;` (`code`, None for `return;`): in a function with
    out-parameters, the record `$out` of the result (`unit` for none) and the
    out-parameters' values (copy-out, `FnCtx.out_call`)."""
    outs = ctx.fn.outs()
    if not ctx.fn.copies_out():
        return f"(.ret (some {code}))" if code is not None else "(.ret none)"
    vals = [code or "(.lit .unit)"] + [f"(.var {i})" for i in outs] + \
        [f"(.var {ctx.slots[g]})" for g in ctx.fn.gw]
    return f'(.ret (some (.mkRecord "$out" [{", ".join(vals)}])))'


def contains_kind(n, kind: str) -> bool:
    """`n` has a node of `kind`."""
    stack = [n]
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            if x.get("kind") == kind:
                return True
            stack.extend(v for k, v in x.items() if isinstance(v, (dict, list)) and k != "referencedDecl")
        elif isinstance(x, list):
            stack.extend(x)
    return False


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
    "ParenExpr": FnCtx.e_paren, "IntegerLiteral": FnCtx.e_int, "FloatingLiteral": FnCtx.e_float,
    "CharacterLiteral": FnCtx.e_char, "DeclRefExpr": FnCtx.e_ref,
    "ImplicitCastExpr": FnCtx.e_cast, "CStyleCastExpr": FnCtx.e_cast, "UnaryOperator": FnCtx.e_unary,
    "BinaryOperator": FnCtx.e_binary, "CompoundAssignOperator": FnCtx.e_compound,
    "ConditionalOperator": FnCtx.e_cond, "MemberExpr": FnCtx.e_member,
    "ArraySubscriptExpr": FnCtx.e_subscript, "CallExpr": FnCtx.e_call, "InitListExpr": FnCtx.e_init_list,
    "ImplicitValueInitExpr": FnCtx.e_value_init, "UnaryExprOrTypeTraitExpr": FnCtx.e_sizeof,
}
STMT_RULES = {
    "CompoundStmt": Stmts.s_block, "NullStmt": Stmts.s_null, "DeclStmt": Stmts.s_decl, "IfStmt": Stmts.s_if,
    "WhileStmt": Stmts.s_while, "DoStmt": Stmts.s_do, "ForStmt": Stmts.s_for, "ReturnStmt": Stmts.s_return,
    "BreakStmt": Stmts.s_break, "ContinueStmt": Stmts.s_continue, "CallExpr": Stmts.s_call,
    "BinaryOperator": Stmts.s_binary, "CompoundAssignOperator": Stmts.s_compound,
    "UnaryOperator": Stmts.s_unary, "ParenExpr": Stmts.s_paren, "SwitchStmt": Stmts.s_switch,
    "CaseStmt": Stmts.s_label, "DefaultStmt": Stmts.s_label, "CStyleCastExpr": Stmts.s_void_cast,
    "GotoStmt": Stmts.s_goto, "LabelStmt": Stmts.s_labelled,
}
# Statements whose expressions may hoist calls with out-parameters
# (`Stmts.hoisting`; a declaration each declarator's initializer, before
# that declarator, not before the whole declaration; an `if` hoists its
# condition only, a `for`'s init and
# step are statements). A loop condition does not: such a call there is
# rejected (`FnCtx.out_call`).
HOISTING = {"ReturnStmt", "CallExpr", "BinaryOperator", "CompoundAssignOperator", "UnaryOperator",
            "CStyleCastExpr"}
# The node kinds the translator dispatches on: exactly kinds.STMT_HANDLED
# (features_test.py checks it).
DISPATCHED = set(EXPR_RULES) | set(STMT_RULES)


# --- pointers ----------------------------------------------------------------------------


# The `id()`s of the `&T[i]` arguments admitted for in-parameters
# (`table_element`, `check_pointers`): `FnCtx.e_call` passes the element's
# value.
TABLE_ARGS: set[int] = set()


def table_element(prog: Program, n: dict) -> str | None:
    """`n` designates an element of a `static const` table, or a field of
    one: indices and `.` fields (at least one index) rooted at a static const
    object (`prog.globals`, file or block scope). Returns the table's decl
    id, else None. `&` of it for a `const T *` in-parameter is the element's
    value (README "Out-parameters"): the object is const (C17 6.7.3p6: no
    write through any pointer to it is defined), so the callee only reads
    it, and reading it at the call is reading it later; the index is checked
    (outside the table: undefined, C17 6.5.6p8)."""
    indexed = False
    while True:
        n = strip_paren(n)
        k = n.get("kind")
        if k == "MemberExpr" and not n.get("isArrow"):
            n = kid(n, 0)
        elif k == "ArraySubscriptExpr":
            b = kid(n, 0)
            if b.get("kind") != "ImplicitCastExpr" or b.get("castKind") != "ArrayToPointerDecay":
                return None
            indexed = True
            n = kid(b, 0)
        elif k == "DeclRefExpr":
            d = n.get("referencedDecl", {}).get("id")
            return d if indexed and d in prog.globals else None
        else:
            return None


def reads_before_write(prog: Program, g: Func, i: int, j: int) -> bool:
    """Whether a call of `g` may pass one object both to its in-parameter
    `i` (`const T *in`, not cast away) and to its out-parameter `j` (`T
    *out`), `f(&x, &x)`. Copy-in/copy-out is then C's meaning if no read of
    `*in` can follow a write of `*out` to an overlapping part of the object:
    every read of `*in` sees the value from before the call (the model's
    by-value copy), the callee's reads of `*out` see its own writes (the
    out slot, as in C) and the copy-out is the final value. A part is a
    field path (`in->a.b`; an index makes it the whole array, `*p` the
    whole object; paths overlap when one is a prefix of the other). The
    order is judged conservatively on the body's statement-level
    expressions (`units`, in textual order, a condition or `for` header
    part its own unit): a read conflicts with a write of an earlier unit,
    with a write in a loop enclosing both (a later iteration), and with a
    write of its own unit unless that write is the unit's own top-level
    assignment (`*out = e`, `out->m op= e`, `++out->m`: the store follows
    every read of its operands, C17 6.5.16p3). A write is an assignment,
    compound assignment or `++`/`--` of a place through `out`, `&` of one,
    or `out` passed on to an out-parameter; passing `in` on reads the whole
    object. A body with `goto` or with a local alias of either parameter
    is rejected whole. Within a loop enclosing both, a read and a write are
    admitted only if both index the same array step by the loop's counter
    (`loop_counter`: then different iterations touch different elements):
    `for (k = 0; k < n; k++) out->a[k] = f(in->a[k]);`. Memoized."""
    key = ("rbw", g.name, i, j)
    if key in prog.written:
        return prog.written[key]
    prog.written[key] = False
    if g.pointer_mode(i) != "in" or g.params[i][0] in g.cast_away or g.pointer_mode(j) != "out" or \
            {g.params[i][0], g.params[j][0]} & g.walked:
        return False
    pin, pout = g.params[i][0], g.params[j][0]
    body = [c for c in g.node["inner"] if c.get("kind") == "CompoundStmt"][0]
    if contains_kind(body, "GotoStmt") or {pin, pout} & set(g.aliases.values()):
        return False   # a goto; a local alias `T *d = (T *)p;` (`cast_away`)
    up = parents_of(body)

    def skip_up(q: dict) -> tuple[dict, dict | None]:
        par = up.get(id(q))
        while par is not None and (par.get("kind") == "ParenExpr" or
                                   par.get("castKind") in ("LValueToRValue", "NoOp")):
            q, par = par, up.get(id(par))
        return q, par

    def use(ref: dict) -> tuple[tuple, dict, dict | None, bool]:
        """(path, the outermost designator, its parent, dereferenced) of a
        use of a pointer parameter: the path's steps are field names and
        `("idx", v)` for an index, `v` the decl id of an index that is a
        variable, else None."""
        q, par = skip_up(ref)
        if par is None or not ((par.get("kind") == "MemberExpr" and par.get("isArrow")) or
                               (par.get("kind") == "UnaryOperator" and par.get("opcode") == "*")):
            return (), q, par, False
        path = (par.get("name"),) if par.get("kind") == "MemberExpr" else ()
        q = par
        while True:
            par = up.get(id(q))
            while par is not None and par.get("kind") == "ParenExpr":
                q, par = par, up.get(id(par))
            if par is not None and par.get("kind") == "MemberExpr" and not par.get("isArrow"):
                path += (par.get("name"),)
                q = par
                continue
            if par is not None and par.get("castKind") == "ArrayToPointerDecay":
                sub = up.get(id(par))
                if sub is not None and sub.get("kind") == "ArraySubscriptExpr" and kid(sub, 0) is par:
                    ix = strip_lvalue(kid(sub, 1))
                    var = ix.get("referencedDecl", {}).get("id") if ix.get("kind") == "DeclRefExpr" else None
                    path += (("idx", var),)
                    q = sub
                    continue
            return path, q, par, True

    units: list[tuple[dict, frozenset]] = []   # (node, enclosing loops)

    def collect(n, loops: frozenset):
        if not isinstance(n, dict) or not n or id(n) in SKIP_IDS:
            return
        k = n.get("kind")
        inner = [c for c in n.get("inner", []) if isinstance(c, dict)]
        if k in ("CompoundStmt", "LabelStmt", "DefaultStmt", "IfStmt", "SwitchStmt"):
            for c in inner:
                collect(c, loops)
        elif k == "CaseStmt":
            collect(inner[-1], loops)   # not the constant
        elif k in ("WhileStmt", "DoStmt"):
            for c in inner:
                collect(c, loops | {id(n)})
        elif k == "ForStmt":
            init, _, cond, inc, fbody = (n.get("inner", []) + [{}] * 5)[:5]
            collect(init, loops)
            for c in (cond, fbody, inc):   # the order they run in
                collect(c, loops | {id(n)})
        elif k == "BinaryOperator" and n.get("opcode") == ",":
            collect(inner[0], loops)
            collect(inner[1], loops)
        elif k not in ("BreakStmt", "ContinueStmt", "NullStmt"):
            units.append((n, loops))

    collect(body, frozenset())
    reads, writes = [], []
    for u, (n, loops) in enumerate(units):
        x = strip_paren(n)
        top = None
        if (x.get("kind") == "BinaryOperator" and x.get("opcode") == "=") or \
                x.get("kind") == "CompoundAssignOperator" or \
                (x.get("kind") == "UnaryOperator" and x.get("opcode") in ("++", "--")):
            top = strip_paren(kid(x, 0))
        st = [n]
        while st:
            y = st.pop()
            if isinstance(y, list):
                st.extend(y)
                continue
            if not isinstance(y, dict) or id(y) in SKIP_IDS:
                continue
            st.extend(v for kk, v in y.items() if isinstance(v, (dict, list)) and kk != "referencedDecl")
            if y.get("kind") != "DeclRefExpr" or y.get("nonOdrUseReason") == "unevaluated":
                continue
            d = y.get("referencedDecl", {}).get("id")
            if d == pin:
                reads.append((u, loops, use(y)[0]))
                continue
            if d != pout:
                continue
            path, q, par, deref = use(y)
            pk, op = (par or {}).get("kind"), (par or {}).get("opcode")
            if not deref:
                if pk == "CallExpr":
                    h = prog.funcs.get(strip_callee(par))
                    args = [id(strip_paren(a)) for a in par.get("inner", [])[1:]]
                    k2 = args.index(id(strip_paren(q))) if id(strip_paren(q)) in args else None
                    if h is not None and k2 is not None and h.pointer_mode(k2) == "in":
                        continue
                writes.append((u, loops, (), False))
            elif (pk == "BinaryOperator" and op == "=" or pk == "CompoundAssignOperator") and kid(par, 0) is q \
                    or pk == "UnaryOperator" and op in ("++", "--"):
                writes.append((u, loops, path, q is top))
            elif pk == "UnaryOperator" and op == "&":
                writes.append((u, loops, path, False))

    def overlap(a: tuple, b: tuple) -> bool:
        """The parts may overlap: a prefix agrees, any two indices may be
        equal."""
        return all(x == y or (isinstance(x, tuple) and isinstance(y, tuple)) for x, y in zip(a, b))

    def iteration_distinct(a: tuple, b: tuple, loop: int) -> bool:
        """In different iterations of the loop `loop`, the parts are
        disjoint: at some step both are indexed by its counter."""
        k = counters.get(loop)
        return k is not None and any(x == y == ("idx", k) for x, y in zip(a, b))

    counters = {id(n): loop_counter(n, body) for n in walk_kind(body, "ForStmt")}
    for ru, rl, rp in reads:
        for wu, wl, wp, wtop in writes:
            if not overlap(rp, wp):
                continue
            if wu < ru or (wu == ru and not wtop):
                return False
            shared = rl & wl
            if shared and not (len(shared) == 1 and iteration_distinct(rp, wp, next(iter(shared)))):
                return False
    prog.written[key] = True
    return True


def ub_only(prog: "Program", name: str, seen: frozenset = frozenset()) -> bool:
    """A call of `name` can end only by returning a value or by undefined
    behaviour: no loop, `goto`, `abort`, recursion, mutable global,
    pointer parameter or out-record anywhere in it or in a function it
    calls, and every call in it is of such a function or of a builtin of
    `BUILTINS` (undefined only for zero). Such calls are pure and total up
    to undefined behaviour, so the order of two of them, unspecified in C
    (C17 6.5p3, 6.5.2.2p10: indeterminately sequenced), cannot change the
    outcome: the run is undefined if either is, else both values are the
    same in any order. `unsequenced` admits them side by side (`Ex.ubonly`,
    as for pointer steps); README "Pure calls"."""
    f = prog.funcs.get(name)
    if f is None or name in seen or f.copies_out() or f.gparams or f.tw or f.modes or f.walked:
        return False
    body = f.node
    for k in ("WhileStmt", "ForStmt", "DoStmt", "GotoStmt", "IndirectGotoStmt", "SwitchStmt"):
        if walk_kind(body, k):
            return False
    for c in walk_kind(body, "CallExpr"):
        ref = strip_paren(kid(c, 0))
        while ref.get("kind") == "ImplicitCastExpr":
            ref = kid(ref, 0)
        cn = ref.get("referencedDecl", {}).get("name", "") if ref.get("kind") == "DeclRefExpr" else ""
        if cn in BUILTINS:
            continue
        if not ub_only(prog, cn, seen | {name}):
            return False
    return True


def walk_kind(n, kind: str) -> list[dict]:
    """The nodes of `kind` under `n`."""
    out, st = [], [n]
    while st:
        x = st.pop()
        if isinstance(x, dict):
            if x.get("kind") == kind:
                out.append(x)
            st.extend(v for k, v in x.items() if isinstance(v, (dict, list)) and k != "referencedDecl")
        elif isinstance(x, list):
            st.extend(x)
    return out


def loop_counter(n: dict, body: dict) -> str | None:
    """The decl id of the counter of the `for` loop `n` if it is strictly
    monotone over the loop's iterations, else None: a local of type `int`,
    `long` or `long long` (overflow undefined, so it never wraps), stepped
    by `k++`, `++k`, `k--` or `--k` alone, and in the loop's condition and
    body only read (an rvalue, never assigned, incremented or passed by
    `&`). Its value then differs in every iteration (`reads_before_write`).
    The counter is a block-scope automatic object of the function (no
    storage class): a file-scope or `static` one could be changed by a
    callee in the body, replaying an index already written."""
    init, _, cond, inc, fbody = (n.get("inner", []) + [{}] * 5)[:5]
    inc = strip_paren(inc) if inc else {}
    if inc.get("kind") != "UnaryOperator" or inc.get("opcode") not in ("++", "--"):
        return None
    v = strip_paren(kid(inc, 0))
    if v.get("kind") != "DeclRefExpr" or v.get("referencedDecl", {}).get("kind") != "VarDecl":
        return None
    if v.get("type", {}).get("qualType") not in ("int", "long", "long long"):
        return None
    k = v["referencedDecl"]["id"]
    if not any(d.get("id") == k and not d.get("storageClass") for d in walk_kind(body, "VarDecl")):
        return None
    up = parents_of(body)
    for part in (cond, fbody):
        for r in walk_kind(part, "DeclRefExpr") if part else []:
            if r.get("referencedDecl", {}).get("id") != k:
                continue
            par = up.get(id(r))
            while par is not None and par.get("kind") == "ParenExpr":
                par = up.get(id(par))
            if par is None or par.get("castKind") != "LValueToRValue":
                return None
    return k


def reads_first(g: Func, j: int) -> bool:
    """Whether `g` reads the object its in-parameter `j` points to before
    anything that could end otherwise than normally or by undefined
    behaviour: its top-level statements before the first one naming the
    parameter are declarations and expression statements without calls,
    and that one (a declaration, an expression statement or a `return`,
    without calls) reads `*p` or `p->m` in an operand it always evaluates
    (not a `&&`/`||` right operand or a `?:` branch). Then passing the
    element's value (`table_element`) is C's meaning: reading it at the call
    instead of in the callee changes nothing observable, and where C reads
    an element one past the end (undefined) the model is undefined at the
    call. Conservative: any other callee is rejected."""
    pid = g.params[j][0]
    body = [c for c in g.node["inner"] if c.get("kind") == "CompoundStmt"][0]

    def named(n) -> bool:
        st = [n]
        while st:
            x = st.pop()
            if isinstance(x, dict):
                if x.get("kind") == "DeclRefExpr" and x.get("referencedDecl", {}).get("id") == pid and \
                        x.get("nonOdrUseReason") != "unevaluated":
                    return True
                st.extend(v for k, v in x.items() if isinstance(v, (dict, list)) and k != "referencedDecl")
            elif isinstance(x, list):
                st.extend(x)
        return False

    def read_always(x) -> bool:
        x = strip_paren(x)
        k = x.get("kind")
        if (k == "MemberExpr" and x.get("isArrow")) or (k == "UnaryOperator" and x.get("opcode") == "*"):
            y = strip_lvalue(kid(x, 0))
            if y.get("kind") == "DeclRefExpr" and y.get("referencedDecl", {}).get("id") == pid:
                return True
        if k == "BinaryOperator" and x.get("opcode") in ("&&", "||"):
            return read_always(kid(x, 0))
        if k == "ConditionalOperator":
            return read_always(kid(x, 0))
        return any(read_always(c) for c in x.get("inner", []) if isinstance(c, dict))

    for stmt in body.get("inner", []):
        if contains_kind(stmt, "CallExpr"):
            return False
        k = stmt.get("kind")
        simple = k in ("DeclStmt", "ReturnStmt", "CompoundAssignOperator", "NullStmt") or \
            (k == "BinaryOperator" and stmt.get("opcode") in ("=", ",")) or \
            (k == "UnaryOperator" and stmt.get("opcode") in ("++", "--"))
        if not simple:
            return False
        if named(stmt):
            return read_always(stmt)
        if k == "ReturnStmt":
            return False
    return False


# The `id()`s of the admitted calls of functions returning an out-parameter
# (`ret_ptr_calls`).
RET_PTR_CALLS: set[int] = set()
# The null tests `g(...) == NULL`, `g(...) != NULL` of a result that may be
# null (`ret_ptr_calls`): `id()` of the comparison -> the call's operand
# index.
RET_NULL_TESTS: dict[int, int] = {}
# `id()`s of the casts `check_tree` admits though their kind is rejected:
# `PointerToBoolean` of a null-tested result (`ret_ptr_calls`).
ADMITTED_CASTS: set[int] = set()


def ret_ptr_param(prog: Program) -> None:
    """`T *f(..., T *p, ...)` (`Func.ret_ptr_type`): every `return` is
    `return p;` for one out-parameter `p` of pointee type `T` (a C library
    style "fill and return the buffer", `struct tm *conv(t, struct tm
    *buf)`), or `return g(..., p, ...);` of a function `g` returning its
    own out-parameter at the position where `p` is passed on (to a fixed
    point over the call graph; recursion is rejected later). The result is
    then always the caller's own object, which it already has: the function
    is translated as a void function with copy-out (`Func.ret_ptr`), and a
    call is admitted only where its result is discarded or returned on this
    way (`ret_ptr_calls`). Rejected: a pointer result that is not such a
    parameter (another pointer, null, one of two parameters, an
    in-parameter, a parameter with a null guard)."""
    todo = [f for f in prog.funcs.values() if f.ret_ptr_type is not None]
    changed = True
    while changed:
        changed = False
        for f in todo:
            if f.ret_ptr is not None:
                continue
            j = ret_ptr_position(prog, f)
            if j is not None:
                f.ret_ptr = j
                changed = True
    for f in todo:
        if f.ret_ptr is None:
            ret_ptr_position(prog, f, final=True)
            reject(f"pointer type {f.ret_ptr_type_text} (result of {f.name}): other than its out-parameter")
    ret_ptr_null(prog, todo)


def ret_ptr_null(prog: Program, todo: list) -> None:
    """A function returning its out-parameter `p` (`ret_ptr_param`) that
    returns a null pointer constant on some path (`return NULL;`, `return
    0;`), or `return g(..., p, ...);` of such a `g` (to a fixed point), is
    `ret_null`: its result is either null or the caller's own object, so it
    carries one bit, whether it is non-null, as its `$out` field 0
    (`Stmts.s_return`), and the copy-out happens on every return as for
    any out-parameter (C's writes through `p` stay done whatever it
    returns). A caller may test it against null (`ret_ptr_calls`)."""
    def null_paths(f: Func) -> bool:
        body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
        for r in walk_kind(body, "ReturnStmt"):
            v = [c for c in r.get("inner", []) if c]
            if v and is_null_constant(v[0]):
                return True
            y = strip_lvalue(strip_noop(v[0])) if v else {}
            if y.get("kind") == "CallExpr":
                g = prog.funcs.get(strip_callee(y))
                if g is not None and g.ret_null:
                    return True
        return False
    changed = True
    while changed:
        changed = False
        for f in todo:
            if not f.ret_null and null_paths(f):
                f.ret_null = True
                changed = True
    for f in todo:
        body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
        for r in walk_kind(body, "ReturnStmt"):
            v = [c for c in r.get("inner", []) if c]
            if v and is_null_constant(v[0]):
                SKIP_IDS.add(id(v[0]))   # `return NULL;`: not translated (`Stmts.s_return`)


def ret_ptr_position(prog: Program, f: Func, final: bool = False) -> int | None:
    """The position of the out-parameter every `return` of `f` gives
    (`ret_ptr_param`), None if not known yet; with `final`, the rejection."""
    body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
    ids = [q for q, _, _ in f.params]
    found = set()
    for r in walk_kind(body, "ReturnStmt"):
        v = [c for c in r.get("inner", []) if c]
        if v and is_null_constant(v[0]):
            continue   # `return NULL;` (`ret_ptr_null`)
        y = strip_lvalue(strip_noop(v[0])) if v else {}
        if y.get("kind") == "CallExpr":
            g = prog.funcs.get(strip_callee(y))
            if g is None or g.ret_ptr_type is None:
                reject(f"pointer type {f.ret_ptr_type_text} (result of {f.name}): other than its out-parameter ({line_of(r)})")
            if g.ret_ptr is None:
                if final:
                    reject(f"pointer type {f.ret_ptr_type_text} (result of {f.name}): returned from {g.name}, which does not return one of its "
                           f"out-parameters ({line_of(r)})")
                return None
            y = strip_lvalue(strip_noop(y["inner"][1 + g.ret_ptr]))
        pid = y.get("referencedDecl", {}).get("id") if y.get("kind") == "DeclRefExpr" else None
        if pid not in ids:
            reject(f"pointer type {f.ret_ptr_type_text} (result of {f.name}): other than its out-parameter ({line_of(r)})")
        found.add(ids.index(pid))
    if len(found) != 1:
        reject(f"pointer type {f.ret_ptr_type_text} (result of {f.name}): other than one out-parameter (returns {len(found)} of them)")
    j = found.pop()
    pid, _, t = f.params[j]
    if f.modes.get(pid) != "out" or t != f.ret_ptr_type or (f.name, j) in prog.guards or pid in f.tw:
        reject(f"pointer type {f.ret_ptr_type_text} (result of {f.name}): other than its out-parameter of the result's type, without a null "
               f"guard ({f.params[j][1]})")
    return j


def ret_ptr_calls(prog: Program, f: Func) -> None:
    """The calls in `f` of functions returning an out-parameter
    (`ret_ptr_param`): admitted (`RET_PTR_CALLS`) only as an expression
    statement directly in a block (or under a label), as `(void)g(...);`,
    and as `return g(..., p, ...);` in an `f` that returns its own
    out-parameter `p` passed on at the position `g` returns. Any other use
    of the result (a null test, `->`, `*`, storing it) is rejected."""
    body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
    up = parents_of(body)
    for n in walk_kind(body, "CallExpr"):
        g = prog.funcs.get(strip_callee(n))
        if g is None or g.ret_ptr_type is None:
            continue
        q, par = n, up.get(id(n))
        while par is not None and par.get("kind") == "ParenExpr":
            q, par = par, up.get(id(par))
        pk = (par or {}).get("kind")
        if pk == "CStyleCastExpr" and par.get("castKind") == "ToVoid":
            q, par = par, up.get(id(par))
            pk = (par or {}).get("kind")
        ok = pk in ("CompoundStmt", "LabelStmt", "DefaultStmt") or (pk == "CaseStmt" and kid(par, -1) is q)
        if pk == "ReturnStmt" and f.ret_ptr is not None and q is n and g.ret_ptr is not None:
            a = strip_lvalue(strip_noop(n["inner"][1 + g.ret_ptr]))
            ok = a.get("kind") == "DeclRefExpr" and a.get("referencedDecl", {}).get("id") == f.params[f.ret_ptr][0]
        if not ok and g.ret_null:
            # A null test of a result that may be null (`ret_ptr_null`):
            # the scalar used as a condition (an `if`, loop or `?:`
            # condition, an operand of `!`, `&&`, `||`; C17 6.8.4.1p2,
            # 6.5.3.3p5, 6.5.13p2: compared with 0, i.e. a null test), a
            # conversion to `_Bool`, or `==` / `!=` with a null pointer
            # constant. The value is the call's presence bit.
            k = pk
            if k in ("IfStmt", "WhileStmt", "DoStmt", "ForStmt", "ConditionalOperator"):
                cond = {"IfStmt": 0, "WhileStmt": 0, "DoStmt": 1, "ConditionalOperator": 0}.get(k)
                ok = (kid(par, cond) is q) if cond is not None else \
                    ((par.get("inner", []) + [{}] * 5)[2] is q)
            elif k == "UnaryOperator" and par.get("opcode") == "!":
                ok = True
            elif k == "BinaryOperator" and par.get("opcode") in ("&&", "||"):
                ok = True
            elif k == "ImplicitCastExpr" and par.get("castKind") == "PointerToBoolean":
                ADMITTED_CASTS.add(id(par))
                ok = True
            elif k == "BinaryOperator" and par.get("opcode") in ("==", "!=") and \
                    is_null_constant(kid(par, 1 if kid(par, 0) is q else 0)):
                RET_NULL_TESTS[id(par)] = 0 if kid(par, 0) is q else 1
                SKIP_IDS.add(id(kid(par, 1 if kid(par, 0) is q else 0)))   # the null constant
                ok = True
        if not ok:
            why = "only discarded, tested against null, or" if g.ret_null else "only discarded, or"
            reject(f"pointer type {g.ret_ptr_type_text} (result of {g.name}) used ({line_of(n)}): {why} "
                   "returned by a function returning the same out-parameter")
        RET_PTR_CALLS.add(id(n))


def overflow_result(prog: Program, f: Func, n: dict, ok_args: set) -> None:
    """The result argument of an overflow builtin (`FnCtx.builtin_overflow`):
    `&D`, `D` a variable or parameter of an integer type, `.` fields of one,
    or `*q` / `q->m` of a pointer parameter; or an out-parameter `q` itself.
    Not an array element, a global, a `_Bool` (clang admits one; the
    builtins' result is defined for integer types) or a null pointer."""
    name = strip_callee(n)
    a = n["inner"][3]
    x = strip_noop(a)
    y = strip_lvalue(x)
    if y.get("kind") == "DeclRefExpr" and y.get("referencedDecl", {}).get("id") in f.walked:
        reject(f"result of {name} through a walked pointer ({line_of(n)}): only &x or an out-parameter")
    if y.get("kind") == "DeclRefExpr" and y.get("referencedDecl", {}).get("id") in f.modes:
        ok_args.add(id(y))
        t = dict((q, ty) for q, _, ty in f.params)[y["referencedDecl"]["id"]]
    elif x.get("kind") == "UnaryOperator" and x.get("opcode") == "&":
        d = kid(x, 0)
        while True:
            d = strip_paren(d)
            k = d.get("kind")
            if k == "MemberExpr" and not d.get("isArrow"):
                d = kid(d, 0)
                continue
            if k == "DeclRefExpr":
                ref = d.get("referencedDecl", {})
                if ref.get("id") in prog.mglobals:
                    reject(f"address of a global variable ({ref.get('name')}, {line_of(n)})")
                if ref.get("kind") not in ("VarDecl", "ParmVarDecl") or ref.get("id") in prog.globals:
                    reject(f"result of {name} other than a local integer object ({line_of(n)})")
                break
            if (k == "MemberExpr" and d.get("isArrow")) or (k == "UnaryOperator" and d.get("opcode") == "*"):
                if pointer_root(d) in f.walked:
                    reject(f"result of {name} of an element of a walked pointer ({line_of(n)}): only variables, "
                           "their fields and *p")
                break   # checked as a use of the pointer parameter
            reject(f"result of {name} of a {k} ({line_of(n)}): only variables, their fields and *p")
        ok_args.add(id(x))
        where = f"result of {name}, {line_of(n)}"
        t = parse_type(node_qt(kid(x, 0).get("type", {}), where), prog.structs, where)
    else:
        reject(f"result of {name} other than &x or a pointer parameter ({line_of(n)})")
    if not kind_of(t):
        reject(f"result of {name} of type {t[0]} ({line_of(n)}): only integer types")
    if place_bitfield_node(prog, kid(x, 0) if x.get("kind") == "UnaryOperator" else x):
        raise RuntimeError(f"internal: address of a bit-field ({line_of(n)})")


def place_bitfield_node(prog: Program, n: dict) -> bool:
    n = strip_paren(n)
    return n.get("kind") == "MemberExpr" and prog.bitfield_ids.get(n.get("referencedMemberDecl")) is not None


def ptr_off(arr: str, off: str) -> str:
    """The offset `off` (`i128`) of a pointer into the array `arr`, checked
    to lie in `0..len` (`c::ptr_off`, C17 6.5.6p8): every pointer a walk
    forms, by `&a[k]`, `p++` or `p += k`, goes through it."""
    return f'(.lib "c::ptr_off" [{arr}, {off}])'


def walk_step_of(f: "Func", n: dict) -> str | None:
    """The decl id of the walked pointer parameter `n` steps (`p++`, `++p`,
    `p--`, `--p`, through parentheses), else None."""
    n = strip_paren(n)
    if n.get("kind") != "UnaryOperator" or n.get("opcode") not in ("++", "--"):
        return None
    y = strip_paren(kid(n, 0))
    d = y.get("referencedDecl", {}).get("id") if y.get("kind") == "DeclRefExpr" else None
    return d if d in f.walked else None


def walk_in_place(prog: Program, g: Func, i: int, j: int) -> bool:
    """Whether a call of `g` may pass one array, at one offset, both to its
    walked in-parameter `i` (`const T *in`) and its walked out-parameter
    `j` (`T *out`): `abs_block(a, a, n)`, elementwise in place. The model
    copies the array in twice, so a read of `*in` sees the value from
    before the call; C sees the current element, which is the same as long
    as that element has not yet been written through `out`. Sufficient
    (lockstep): `in` is used only as `*in++` (`*++in` too) and `out` only
    as the target of `*out++ = e;` (postfix: `*++out` would write ahead), all of them in top-level statements of
    one block (no `goto`, `case` or label among them, so the block is
    entered only at its start), and in that block's textual order every
    statement writing `*out++` reads `*in++` at least as often, counting
    its own read (C reads the value before the store, C17 6.5.16p3), as
    there are writes up to and including it. Then the read offset is never
    behind the write offset, at any point and across executions of the
    block, so every element read has not been written yet. Memoized."""
    key = ("wip", g.name, i, j)
    if key in prog.written:
        return prog.written[key]
    prog.written[key] = False
    pin, pout = g.params[i][0], g.params[j][0]
    if g.pointer_mode(i) != "in" or g.pointer_mode(j) != "out" or not {pin, pout} <= g.walked:
        return False
    body = [c for c in g.node["inner"] if c.get("kind") == "CompoundStmt"][0]
    if contains_kind(body, "GotoStmt"):
        return False
    up = parents_of(body)
    blocks = set()
    reads: dict[int, int] = {}    # id() of a top-level statement -> its `*in++` reads
    writes: set[int] = set()      # id() of the `*out++ = e;` statements
    for r in walk_kind(body, "DeclRefExpr"):
        d = r.get("referencedDecl", {}).get("id")
        if d not in (pin, pout):
            continue
        step = up.get(id(r))
        while step is not None and step.get("kind") == "ParenExpr":
            step = up.get(id(step))
        if step is None or step.get("kind") != "UnaryOperator" or step.get("opcode") != "++":
            return False
        star = up.get(id(step))
        while star is not None and star.get("kind") == "ParenExpr":
            star = up.get(id(star))
        if star is None or star.get("kind") != "UnaryOperator" or star.get("opcode") != "*":
            return False
        # Every read counted runs whenever its statement does: its
        # top-level statement is an expression or a declaration, not a
        # nested statement (an `if` without braces), and `*p++` is never
        # in a conditional operand (`FnCtx.walk_step` rejects it there).
        q = star
        while up.get(id(q)) is not None and up[id(q)].get("kind") != "CompoundStmt":
            q = up[id(q)]
        top, blk = q, up.get(id(q))
        if blk is None or top.get("kind") not in ("DeclStmt", "BinaryOperator"):
            return False
        if d == pout:
            if not step.get("isPostfix"):
                return False   # `*++out` writes ahead of the elements read
            asg = up.get(id(star))
            while asg is not None and asg.get("kind") == "ParenExpr":
                asg = up.get(id(asg))
            if asg is not top or asg.get("kind") != "BinaryOperator" or asg.get("opcode") != "=" or \
                    strip_paren(kid(asg, 0)) is not star:
                return False
            writes.add(id(top))
        else:
            reads[id(top)] = reads.get(id(top), 0) + 1
        blocks.add(id(blk))
        blk_node = blk
    if len(blocks) != 1 or not writes:
        return False
    nr = nw = 0
    for st in blk_node.get("inner", []):
        if st.get("kind") in ("CaseStmt", "DefaultStmt", "LabelStmt"):
            return False
        nr += reads.get(id(st), 0)
        if id(st) in writes:
            nw += 1
            if nr < nw:
                return False
    prog.written[key] = True
    return True


def walk_params(prog: Program) -> None:
    """Walked pointer parameters (README, "Pointer walks"): a pointer
    parameter `p` (`T *p` or `const T *p`) indexed as `p[i]`, or passed to
    or from a walked parameter of a callee (to a fixed point: a callee
    reached by a walked pointer walks it too, a caller passing its own
    pointer parameter on to a walked one walks that). Such a `p` is a
    record `$ptr` of a copy of the whole object it points into (an array)
    and an offset, so every access is checked against the object, not the
    length argument: C17 6.5.6p8 makes an access outside the object
    undefined. A walked parameter that is also cast away, aliased, null
    tested or returned is rejected."""
    calls: list[tuple[Func, Func, int, str]] = []   # (caller, callee, position, caller's parameter)
    for f in prog.funcs.values():
        body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
        for n in walk_kind(body, "ArraySubscriptExpr"):
            y = strip_lvalue(kid(n, 0))
            d = y.get("referencedDecl", {}).get("id") if y.get("kind") == "DeclRefExpr" else None
            if f.modes.get(d) in ("in", "out"):
                f.walked.add(d)
        # `T *end = p + n;` (`end_pointers`): `p` is walked.
        for v in walk_kind(body, "VarDecl"):
            if v.get("inner") and "*" in v.get("type", {}).get("qualType", ""):
                form = ptr_form(f, v["inner"][-1], params=True)
                if form is not None and form[0] == "p" and form[2] is not None:
                    f.walked.add(form[1])
        # `end = p + n;` of a pointer local declared without an initializer
        # (`end_pointers`): `p` is walked too.
        for n in walk_kind(body, "BinaryOperator"):
            lhs = strip_paren(kid(n, 0)) if n.get("opcode") == "=" else {}
            if lhs.get("kind") == "DeclRefExpr" and lhs.get("referencedDecl", {}).get("kind") == "VarDecl" and \
                    "*" in lhs.get("type", {}).get("qualType", ""):
                form = ptr_form(f, kid(n, 1), params=True)
                if form is not None and form[0] == "p" and form[2] is not None:
                    f.walked.add(form[1])
        # `p++`, `--p`, `p += k`, `p -= k`: a stepped pointer is walked.
        for n in walk_kind(body, "UnaryOperator") + walk_kind(body, "CompoundAssignOperator"):
            if n.get("kind") == "UnaryOperator" and n.get("opcode") not in ("++", "--"):
                continue
            if n.get("kind") == "CompoundAssignOperator" and n.get("opcode") not in ("+=", "-="):
                continue
            y = strip_paren(kid(n, 0))
            d = y.get("referencedDecl", {}).get("id") if y.get("kind") == "DeclRefExpr" else None
            if f.modes.get(d) in ("in", "out"):
                f.walked.add(d)
        for n in walk_kind(body, "CallExpr"):
            g = prog.funcs.get(strip_callee(n))
            if g is None:
                continue
            for i, a in enumerate(n.get("inner", [])[1:]):
                y = strip_lvalue(strip_noop(a))
                d = y.get("referencedDecl", {}).get("id") if y.get("kind") == "DeclRefExpr" else None
                if g.pointer_mode(i) and f.modes.get(d) in ("in", "out"):
                    calls.append((f, g, i, d))
    changed = True
    while changed:
        changed = False
        for f, g, i, d in calls:
            gp = g.params[i][0]
            if (gp in g.walked) != (d in f.walked):
                f.walked.add(d)
                g.walked.add(gp)
                changed = True
    for f in prog.funcs.values():
        for j, (pid, name, t) in enumerate(f.params):
            if pid not in f.walked:
                continue
            if has_union(t, prog.structs) or has_bitfield(prog, t):
                reject(f"walked pointer parameter {name} ({f.name}) to a type holding a union or a bit-field")
            what = None
            if pid in f.cast_away or pid in f.aliases.values():
                what = "cast to another pointer type"
            elif pid in f.tw or (f.name, j) in prog.guards:
                what = "tested for null"
            elif f.ret_ptr == j:
                what = "returned"
            if what:
                reject(f"walked pointer parameter {name} ({f.name}) {what}: a walked pointer is only indexed, "
                       "dereferenced or passed on")


def table_row(prog: Program, n: dict):
    """`n` (through parentheses) a static const table `t` or an element
    of one `t[i]...` whose type is a one-dimensional array: its type, else
    None."""
    x = strip_paren(n)
    while x.get("kind") == "ArraySubscriptExpr":
        b = kid(x, 0)
        if b.get("kind") != "ImplicitCastExpr" or b.get("castKind") != "ArrayToPointerDecay":
            return None
        x = strip_paren(kid(b, 0))
    if x.get("kind") != "DeclRefExpr" or x.get("referencedDecl", {}).get("id") not in prog.globals:
        return None
    where = f"table row, {line_of(n)}"
    t = parse_type(node_qt(n.get("type", {}), where), prog.structs, where, allow_array=True, allow_const=True,
                   allow_multi=True)
    return t if t[0] == "array" and t[1][0] != "array" else None


def table_pointers(prog: Program, f: Func) -> None:
    """Pointers into static const tables (README, "Pointer walks"): a
    block-scope local `const T *ip = t[i];` (a row of a multidimensional
    `static const` table, decayed; also a whole one-dimensional table `t`,
    or `&t[k]` / `&t[i][k]`), no storage class, `T` the element type. It is
    a walked pointer (`$ptr`: the row's value and an offset) used like a
    walked `const T *` parameter: `ip[k]`, `*ip`, `ip->m`, steps, an end
    pointer, passed on to a walked in-parameter. The row is the array
    object the pointer points into (C17 6.5.2.1p3-4, 6.3.2.1p3), so an
    access outside the row is undefined (6.5.6p8), as the model's indexing
    of the row makes it. The table is const: nothing writes through `ip`
    (clang rejects it; a cast to `T *` is rejected here). Assigning,
    comparing, storing, returning `ip` or taking `&ip` is rejected
    (`check_pointers`, as for a walked parameter)."""
    body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
    for v in walk_kind(body, "VarDecl"):
        qt = v.get("type", {}).get("qualType", "")
        if "*" not in qt or not v.get("inner") or v.get("init") != "c":
            continue
        init = strip_noop(v["inner"][-1])
        row = None
        if init.get("kind") == "ImplicitCastExpr" and init.get("castKind") == "ArrayToPointerDecay":
            row = table_row(prog, kid(init, 0))
        elif init.get("kind") == "UnaryOperator" and init.get("opcode") == "&":
            e = strip_paren(kid(init, 0))
            if e.get("kind") == "ArraySubscriptExpr" and kid(e, 0).get("castKind") == "ArrayToPointerDecay":
                row = table_row(prog, kid(kid(e, 0), 0))
        if row is None:
            continue
        where = f"pointer {v.get('name')} into a static const table, {line_of(v)}"
        if v.get("storageClass"):
            reject(f"{where}: a storage class")
        m = re.fullmatch(r"(.*?) ?\*( ?const)?", qt)
        if not m:
            reject(f"pointer type {qt} ({where}): a pointer to a pointer")
        mode, t = ptr_param_type_text(prog, m.group(1) + " *", where)
        if mode != "in" or t != row[1]:
            reject(f"{where}: only const T * to the table's element type T")
        if has_union(t, prog.structs) or has_bitfield(prog, t):
            reject(f"{where}: to a type holding a union or a bit-field")
        f.table_ptrs[v["id"]] = init
        f.table_ptr_types[v["id"]] = t
        f.modes[v["id"]] = "in"
        f.walked.add(v["id"])


def ptr_form(f: Func, n: dict, params: bool = False) -> tuple | None:
    """A pointer expression of a walked pointer parameter (`params`: of any
    pointer parameter, before `walk_params` knows which are walked) or an
    end pointer (`end_pointers`), through parentheses, the lvalue-to-rvalue
    conversion and `NoOp` casts: ("p", p's decl id, None, the reference)
    for `p`; ("p", p's decl id, the integer operand, the reference, sign)
    for `p + k`, `k + p` (sign 1) and `p - k` (-1); ("end", p's decl id,
    end's decl id) for `end`; else None."""
    n = strip_lvalue(strip_noop(n))
    if n.get("kind") == "DeclRefExpr":
        d = n.get("referencedDecl", {}).get("id")
        if d in f.walked or (params and d in f.modes):
            return ("p", d, None, n)
        if d in f.ends:
            return ("end", f.ends[d], d)
        return None
    if n.get("kind") == "BinaryOperator" and n.get("opcode") in ("+", "-") and \
            "*" in n.get("type", {}).get("qualType", ""):
        a, b = kid(n, 0), kid(n, 1)
        pa = "*" in a.get("type", {}).get("qualType", "")
        pb = "*" in b.get("type", {}).get("qualType", "")
        if pa and not pb:
            ptr, k = a, b
        elif pb and not pa and n["opcode"] == "+":
            ptr, k = b, a
        else:
            return None
        q = ptr_form(f, ptr, params)
        if q is None or q[0] != "p" or q[2] is not None:
            return None
        return ("p", q[1], k, q[3], -1 if n["opcode"] == "-" else 1)
    return None


def end_pointers(prog: Program, f: Func) -> None:
    """End pointers of walked pointer parameters (README, "Pointer walks"):
    a block-scope local `const T *end = p + n;` (also `p - n`, `n + p`,
    `T *` or `*const`, no storage class), `p` a walked pointer parameter of
    `f` and `T` its pointee type, used only as an operand of a comparison
    (`<`, `>`, `<=`, `>=`, `==`, `!=`) or a difference (`-`) whose other
    operand is `p`, `p + k`, `p - k` or `end` of the same `p`
    (`f.ptr_exprs`). Its slot holds an offset into `p`'s array, formed
    and checked like any walked pointer's (`c::ptr_off`: `0..len`, C17
    6.5.6p8); the array is the one `p` points into whatever `p`'s own
    steps, so a comparison or difference of two such pointers is one of
    their offsets (C17 6.5.8p5, 6.5.6p9: both point into, or one past,
    the same array). A comparison or difference with a pointer into
    another array (another parameter, its end pointer) is rejected, as is
    any other use of `end` (dereferenced, indexed, stepped, assigned,
    passed, stored).

    `const T *end;` declared without an initializer (no storage class) is
    an end pointer too if it is assigned `end = p + n;` (the same forms):
    exactly once, as a statement directly in the function's outermost
    block (so never conditionally or in a loop), with no label before
    it there (a backward goto would run it again), every use after it on
    every path (`check_assigned`). A second assignment, one elsewhere (in
    a nested block, an `if` or loop, inside an expression) or after such
    a label is rejected."""
    body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
    assigned: dict[str, list[dict]] = {}   # decl id -> its assignments `x = e`
    for n in walk_kind(body, "BinaryOperator"):
        lhs = strip_paren(kid(n, 0)) if n.get("opcode") == "=" else {}
        if lhs.get("kind") == "DeclRefExpr":
            assigned.setdefault(lhs.get("referencedDecl", {}).get("id"), []).append(n)
    for v in walk_kind(body, "VarDecl"):
        qt = v.get("type", {}).get("qualType", "")
        if "*" not in qt or v.get("storageClass"):
            continue
        name = v.get("name")
        if not v.get("inner") and "init" not in v:
            # `const T *end;`, then `end = p + n;`.
            forms = [ptr_form(f, kid(a, 1)) for a in assigned.get(v["id"], [])]
            if not any(fm is not None and fm[0] == "p" and fm[2] is not None for fm in forms):
                continue
            if len(forms) > 1:
                reject(f"end pointer {name} assigned more than once ({line_of(assigned[v['id']][1])}): "
                       "exactly one assignment end = p + n;")
            a, form = assigned[v["id"]][0], forms[0]
            top = body.get("inner", [])
            at = next((i for i, c in enumerate(top) if c is a), None)
            if at is None:
                reject(f"end pointer {name} assigned other than as a statement of the function's outermost "
                       f"block ({line_of(a)}): a conditional, repeated or nested assignment")
            if any(c.get("kind") == "LabelStmt" for c in top[:at]):
                # Only a label of the outermost block before it can be the
                # target of a goto after it (`check_gotos`).
                reject(f"end pointer {name} assigned after a label ({line_of(a)}): a backward goto would "
                       "assign it again")
            f.end_assigns.add(id(strip_paren(kid(a, 0))))
        elif v.get("inner") and v.get("init") == "c":
            form = ptr_form(f, v["inner"][-1])
            if form is None or form[0] != "p" or form[2] is None:
                continue
        else:
            continue
        where = f"end pointer {name}, {line_of(v)}"
        m = re.fullmatch(r"(.*?) ?\*( ?const)?", qt)
        if not m:
            reject(f"pointer type {qt} ({where}): a pointer to a pointer")
        mode, t = ptr_param_type_text(prog, m.group(1) + " *", where)
        if t != {**dict((q, ty) for q, _, ty in f.params), **f.table_ptr_types}[form[1]]:
            reject(f"{where}: not of the walked pointer's type")
        f.ends[v["id"]] = form[1]
        f.ptr_ok.add(id(form[3]))
    if not f.ends:
        return
    up = parents_of(body)
    for r in walk_kind(body, "DeclRefExpr"):
        e = r.get("referencedDecl", {}).get("id")
        if e not in f.ends or id(r) in f.end_assigns:
            continue
        name = r["referencedDecl"].get("name")
        q, par = r, up.get(id(r))
        while par is not None and (par.get("kind") == "ParenExpr" or
                                   par.get("castKind") in ("LValueToRValue", "NoOp")):
            q, par = par, up.get(id(par))
        if par is None or par.get("kind") != "BinaryOperator" or \
                not (par.get("opcode") in CMP or par.get("opcode") == "-" and
                     "*" not in par.get("type", {}).get("qualType", "")):
            reject(f"end pointer {name} used other than in a comparison or difference with its walked pointer "
                   f"({line_of(r)})")
        forms = [ptr_form(f, kid(par, 0)), ptr_form(f, kid(par, 1))]
        if None in forms:
            reject(f"end pointer {name} compared with or subtracted from other than its walked pointer "
                   f"({line_of(r)}): p, p + k, p - k or the end pointer")
        if forms[0][1] != forms[1][1]:
            reject(f"comparison or difference of pointers into different arrays ({name}, {line_of(r)})")
        f.ptr_exprs.add(id(par))
        for fm in forms:
            if fm[0] == "p":
                f.ptr_ok.add(id(fm[3]))


def walk_arg_ok(prog: Program, f: Func, g: Func, i: int, a: dict, n: dict, ok_args: set) -> None:
    """An argument for the walked pointer parameter `i` of `g` (`walk_params`,
    `FnCtx.walk_arg`): a walked pointer parameter of `f` passed on; a whole
    local array `a` (decayed) or `&a[k]`; or `&x` of a whole local variable
    or parameter (an array of one element, C17 6.5.6p7). Each is a whole
    object of automatic storage: the sanitized build sees every access
    outside it (AddressSanitizer's stack redzones), and none outside a
    subobject, so a field, an element of a struct's array member, a global
    and a static table are rejected."""
    x = strip_noop(a)
    y = strip_lvalue(x)
    if y.get("kind") == "DeclRefExpr" and y.get("referencedDecl", {}).get("id") in f.walked:
        ok_args.add(id(y))
        return
    why = (f"argument for the walked pointer parameter {g.params[i][1]} of {g.name} ({line_of(n)}): only a "
           "walked pointer, a whole local array a or &a[k], or &x of a whole local variable")
    if x.get("kind") == "ImplicitCastExpr" and x.get("castKind") == "ArrayToPointerDecay":
        arr = strip_paren(kid(x, 0))
    elif x.get("kind") == "UnaryOperator" and x.get("opcode") == "&":
        arr = strip_paren(kid(x, 0))
        if arr.get("kind") == "ArraySubscriptExpr":
            b = kid(arr, 0)
            if b.get("kind") != "ImplicitCastExpr" or b.get("castKind") != "ArrayToPointerDecay":
                reject(why)
            arr = strip_paren(kid(b, 0))
        ok_args.add(id(x))
    else:
        reject(why)
    ref = arr.get("referencedDecl", {}) if arr.get("kind") == "DeclRefExpr" else {}
    if not ref or ref.get("kind") not in ("VarDecl", "ParmVarDecl") or ref.get("id") in prog.globals or \
            ref.get("id") in prog.mglobals or ref.get("id") in f.modes:
        reject(why)
    where = f"argument of {g.name}, {line_of(n)}"
    t = parse_type(node_qt(arr.get("type", {}), where), prog.structs, where, allow_array=True, allow_const=True)
    if t[0] == "union" or (t[0] == "array" and t[1][0] == "union"):
        reject(why)


def check_pointers(prog: Program, f: Func) -> None:
    """Pointers exist only as parameters (`ptr_param_type`) and as `&D`
    arguments for them (README, "Out-parameters"). In `f`'s body:

    - a pointer parameter `p` is only read, and only as `*p`, as `p->m`, or
      as a call's argument for a pointer parameter of the callee (passed on);
      anything else (a null test, `p == q`, arithmetic, `p[i]`, assignment,
      `&p`, storing it) is rejected;
    - `*` is only `*p`, `->` only `p->m` of a pointer parameter;
    - `&` is only a call's argument for a pointer parameter, of a designator
      `D`: a local variable or parameter, `.` fields of one, or `*q` / `q->m`
      of a pointer parameter (and `.` fields of these); not an array element,
      a `static const` object or anything else;
    - a call's argument for a pointer parameter is such a `&D` or a pointer
      parameter, or a null pointer constant for a guarded nullable
      out-parameter (`find_guards`); never another pointer."""
    body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
    ok_args: set[int] = set()     # id() of the admitted pointer arguments
    stack = [(body, None)]
    nodes = []
    while stack:
        n, parent = stack.pop()
        if not isinstance(n, dict) or id(n) in SKIP_IDS:
            continue
        nodes.append((n, parent))
        for c in n.get("inner", []) + n.get("array_filler", []):
            stack.append((c, n))
    for n, _ in nodes:
        if n.get("kind") != "CallExpr":
            continue
        callee = n.get("inner", [{}])[0]
        while callee.get("kind") in ("ImplicitCastExpr", "ParenExpr"):
            callee = kid(callee, 0)
        if callee.get("referencedDecl", {}).get("name") in OVERFLOW_BUILTINS and len(n.get("inner", [])) == 4:
            overflow_result(prog, f, n, ok_args)
            continue
        g = prog.funcs.get(callee.get("referencedDecl", {}).get("name"))
        if g is None:
            continue
        for i, a in enumerate(n.get("inner", [])[1:]):
            if not g.pointer_mode(i):
                continue
            if g.params[i][0] in g.walked and not is_null_constant(a):
                walk_arg_ok(prog, f, g, i, a, n, ok_args)
                continue
            x = strip_noop(a)
            if x.get("castKind") == "NullToPointer" and not is_null_constant(a):
                # `(T *)(1-1)`, `1-1`: a null pointer constant `FnCtx.e_call`
                # does not take as one (only `0`, `NULL`, `(T *)0`).
                reject(f"null pointer constant other than 0 or NULL ({g.name}, {line_of(n)})")
            null_arg = x.get("kind") == "CStyleCastExpr" and x.get("castKind") == "NullToPointer"   # `(T *)0`
            if x.get("kind") == "ImplicitCastExpr" and x.get("castKind") == "NullToPointer":
                null_arg = True
            if null_arg:
                tw = g.params[i][0] in g.tw
                if (g.name, i) not in prog.guards and not tw:
                    reject(f"null pointer argument ({g.name}, {line_of(n)}): a pointer parameter is never null "
                           "unless the callee guards it (if (!p) p = &local; or if (p) *p = e;)")
                why = (f"null pointer argument ({g.name}, {line_of(n)}): the callee's fallback has no "
                       f"initializer and {g.name} may read *{g.params[i][1]} before writing it")
                if (g.name, i) in prog.guards and not tw:
                    if prog.guards[(g.name, i)] is None and not pointee_written(prog, g, i):
                        reject(why)
                elif prog.guards.get((g.name, i), 0) is None and not pointee_written(prog, g, i, present=False):
                    reject(why)   # test-and-write guards not taken
                ok_args.add(id(x))
                # The null constant itself (`NullToPointer`, `NULL`'s
                # `(void *)0`) is not translated (`FnCtx.e_call`).
                SKIP_IDS.add(id(a))
                continue
            y = strip_paren(x)
            if y.get("kind") == "ImplicitCastExpr" and y.get("castKind") == "LValueToRValue":
                y = strip_paren(kid(y, 0))
            if y.get("kind") == "DeclRefExpr" and y.get("referencedDecl", {}).get("id") in f.modes:
                ok_args.add(id(y))
                continue
            if x.get("kind") != "UnaryOperator" or x.get("opcode") != "&":
                reject(f"pointer argument other than &x ({g.name}, {line_of(n)})")
            if table_element(prog, kid(x, 0)) is not None:
                # `&T[i]` of a static const table (`table_element`): only
                # for an in-parameter, which reads it by value.
                if g.pointer_mode(i) != "in":
                    reject(f"address of a static const table element passed to {g.name}, which writes through "
                           f"its parameter {g.params[i][1]} ({line_of(n)}): the object is const")
                if not reads_first(g, i):
                    reject(f"address of a static const table element passed to {g.name}, which may not read "
                           f"*{g.params[i][1]} before anything else ({line_of(n)}): the element is read at the call")
                TABLE_ARGS.add(id(x))
                ok_args.add(id(x))
                continue
            d = kid(x, 0)
            while True:
                d = strip_paren(d)
                k = d.get("kind")
                if k == "MemberExpr" and not d.get("isArrow"):
                    d = kid(d, 0)
                    continue
                if k == "ArraySubscriptExpr":
                    reject(f"address of an array element ({line_of(n)}): only variables and their fields")
                if k == "DeclRefExpr":
                    ref = d.get("referencedDecl", {})
                    if ref.get("id") in prog.globals:
                        reject(f"address of a static const object ({ref.get('name')}, {line_of(n)})")
                    if ref.get("id") in prog.mglobals:
                        reject(f"address of a global variable ({ref.get('name')}, {line_of(n)})")
                    if ref.get("id") in f.modes:
                        reject(f"pointer to a pointer (&{ref.get('name')}, {line_of(n)})")
                    if ref.get("kind") not in ("VarDecl", "ParmVarDecl"):
                        reject(f"address of a {ref.get('kind')} ({line_of(n)})")
                    break
                if (k == "MemberExpr" and d.get("isArrow")) or (k == "UnaryOperator" and d.get("opcode") == "*"):
                    if pointer_root(d) in f.walked:
                        reject(f"address of an element of a walked pointer ({line_of(n)}): only variables and "
                               "their fields")
                    break   # checked below as a use of the pointer parameter
                reject(f"address of a {k} ({line_of(n)}): only variables and their fields")
            ok_args.add(id(x))
    for d, init in f.table_ptrs.items():
        if init.get("kind") == "UnaryOperator":
            ok_args.add(id(init))   # `const T *ip = &t[i][k];` (`table_pointers`)
        if d in f.cast_away or d in f.aliases.values():
            reject(f"pointer into a static const table cast to another pointer type ({line_of(init)}): "
                   "the table is const")
    bad_derefs = []
    for n, parent in nodes:
        if id(n) in f.casts:
            # `(T *)p` of `cast_away`: its operand is a use of `p`.
            y = strip_paren(kid(n, 0))
            if y.get("kind") == "ImplicitCastExpr" and y.get("castKind") == "LValueToRValue":
                y = strip_paren(kid(y, 0))
            ok_args.add(id(y))
    for n, parent in nodes:
        k = n.get("kind")
        if k == "UnaryOperator" and n.get("opcode") == "*" and walk_step_of(f, kid(n, 0)) is not None:
            continue   # `*p++` of a walked pointer parameter (`FnCtx.walk_step`)
        if k in ("UnaryOperator", "CompoundAssignOperator") and n.get("opcode") in ("++", "--", "+=", "-="):
            y = strip_paren(kid(n, 0))
            if y.get("kind") == "DeclRefExpr" and y.get("referencedDecl", {}).get("id") in f.walked:
                ok_args.add(id(y))   # a step of a walked pointer parameter
                continue
        if k == "UnaryOperator" and n.get("opcode") == "*" or k == "MemberExpr" and n.get("isArrow"):
            y = strip_cast_away(f, kid(n, 0))
            if y.get("kind") == "ImplicitCastExpr" and y.get("castKind") == "LValueToRValue":
                y = strip_paren(kid(y, 0))
            if y.get("kind") != "DeclRefExpr" or y.get("referencedDecl", {}).get("id") not in f.modes:
                bad_derefs.append(n)
            else:
                ok_args.add(id(y))
        if k == "ArraySubscriptExpr":
            y = strip_lvalue(kid(n, 0))
            if y.get("kind") == "DeclRefExpr" and y.get("referencedDecl", {}).get("id") in f.walked:
                ok_args.add(id(y))   # `p[i]` of a walked pointer parameter
    up = {id(c): par for c, par in nodes}
    for n, parent in nodes:
        if n.get("kind") != "DeclRefExpr" or n.get("referencedDecl", {}).get("id") not in f.modes:
            continue
        if id(n) in ok_args or id(n) in f.ptr_ok:
            continue
        if f.ret_ptr is not None and n["referencedDecl"]["id"] == f.params[f.ret_ptr][0]:
            # `return p;` of the returned out-parameter (`ret_ptr_param`).
            q, par = n, parent
            while par is not None and (par.get("kind") == "ParenExpr" or
                                       par.get("castKind") in ("LValueToRValue", "NoOp")):
                q, par = par, up.get(id(par))
            if par is not None and par.get("kind") == "ReturnStmt":
                continue
        # Name the misuse: the nearest enclosing node that is not a
        # parenthesis or the lvalue-to-rvalue conversion.
        q, par = n, parent
        while par is not None and (par.get("kind") == "ParenExpr" or par.get("castKind") == "LValueToRValue"):
            q, par = par, up.get(id(par))
        pk, op = (par or {}).get("kind"), (par or {}).get("opcode")
        name = f"{n['referencedDecl'].get('name')}, of pointer type {n.get('type', {}).get('qualType')}"
        if (pk == "UnaryOperator" and op == "!") or (pk == "BinaryOperator" and op in ("==", "!=")) or \
                (pk == "ImplicitCastExpr" and par.get("castKind") == "PointerToBoolean"):
            reject(f"null test of a pointer ({name}, {line_of(n)}): a pointer parameter is never null")
        if pk in ("BinaryOperator", "CompoundAssignOperator") and op in ("+", "-", "+=", "-=", "<", ">", "<=", ">=") \
                or pk == "ArraySubscriptExpr" or (pk == "UnaryOperator" and op in ("++", "--")):
            reject(f"pointer arithmetic ({name}, {line_of(n)})")
        if pk == "BinaryOperator" and op == "=":
            reject(f"assignment to or of a pointer ({name}, {line_of(n)})")
        if pk == "UnaryOperator" and op == "&":
            reject(f"pointer to a pointer ({name}, {line_of(n)})")
        reject(f"pointer parameter {name} used other than as *p, p->m or an argument ({line_of(n)})")
    for n, _ in nodes:
        if n.get("kind") == "UnaryOperator" and n.get("opcode") == "&" and id(n) not in ok_args:
            reject(f"address-of operator outside an argument for a pointer parameter ({line_of(n)})")
    for n in bad_derefs:
        reject(f"pointer dereference of other than a pointer parameter ({line_of(n)})")


# --- uninitialised locals ------------------------------------------------------------


def check_gotos(prog: Program, f: Func) -> None:
    """`goto L;` and labels (C17 6.8.6.1, 6.8.1) within `f`. Admitted: a
    label directly in a block's statement list (a chain of labels on one
    statement too), every `goto` to it inside that block (a jump forward or
    backward within the block, or out of nested blocks, loops and switches
    to it). Rejected, each naming the case: a jump into a block (the label
    in a block not enclosing the goto, or on the substatement of an `if`, a
    loop or a label not in a block), a label in a switch body's statement
    list, and a forward jump past a declaration of the block (into the scope
    of an object whose initializer it skips: its value would be
    indeterminate; C17 6.8.6.1p1 forbids it only for a variably modified
    type); a backward jump re-runs the declaration. `goto *p` (computed goto,
    `IndirectGotoStmt`) is rejected by its kind. Records the blocks
    (`Program.label_blocks`) and the labels' codes (`label_codes`) for
    `Stmts.s_block`."""
    body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
    owner: dict[str, tuple[dict, int]] = {}     # label decl id -> (block, child index)
    names: dict[str, str] = {}
    gotos: list[tuple[dict, list]] = []         # (goto, ancestors [(block, child index)])
    switch_bodies = set()

    def walk(n, anc, parent):
        if not isinstance(n, dict) or id(n) in SKIP_IDS:
            return
        k = n.get("kind")
        if k == "SwitchStmt" and len(n.get("inner", [])) > 1:
            switch_bodies.add(id(kid(n, 1)))
        if k == "LabelStmt":
            names[n.get("declId")] = n.get("name", "?")
            if parent is None or parent[0].get("kind") != "CompoundStmt":
                reject(f"label {n.get('name')} on a statement that is not in a block's statement list "
                       f"({line_of(n)}): a jump into a nested statement")
            if id(parent[0]) in switch_bodies:
                reject(f"label {n.get('name')} in a switch body's statement list ({line_of(n)})")
            owner[n.get("declId")] = parent
            walk(kid(n, 0), anc, parent)
            return
        if k == "GotoStmt":
            gotos.append((n, list(anc)))
        if k == "CompoundStmt":
            for i, c in enumerate(n.get("inner", [])):
                walk(c, anc + [(n, i)], (n, i))
            return
        for c in n.get("inner", []):
            walk(c, anc, None)

    walk(body, [], None)
    codes: dict[str, int] = {}
    for g, anc in gotos:
        t = g.get("targetLabelDeclId")
        if t not in owner:
            raise RuntimeError(f"internal: goto without its label ({line_of(g)})")
        blk, li = owner[t]
        gi = next((i for b, i in anc if b is blk), None)
        if gi is None:
            reject(f"goto {names[t]} into a block ({line_of(g)}): the label is in a block that does not enclose "
                   "the goto")
        for c in blk.get("inner", [])[gi + 1:li]:
            if c.get("kind") == "DeclStmt" and any(d.get("kind") != "VarDecl" or d.get("storageClass") != "static"
                                                   for d in c.get("inner", [])):
                reject(f"goto {names[t]} jumps forward past a declaration into its scope ({line_of(g)}): "
                       "the object would be indeterminate")
        codes.setdefault(t, len(codes))
    for t in codes:
        blk, _ = owner[t]
        prog.label_blocks.setdefault(id(blk), {})[t] = 0
    # Segment indices: the targeted label chains of each block, in order.
    for t in codes:
        blk, _ = owner[t]
        segs = prog.label_blocks[id(blk)]
        heads = sorted({owner[x][1] for x in segs})
        segs[t] = heads.index(owner[t][1]) + 1
    if codes:
        prog.label_codes[f.name] = codes


def check_assigned(prog: Program, f: Func) -> None:
    """Every read of a local declared without an initializer (`T x;`) follows an
    assignment `x = e;` on every path (README, "Uninitialised locals"), else
    reject: C17 6.3.2.1p2 makes reading such an object undefined, and no build
    of the oracle reports it. A forward analysis over the structured body: the
    state is the set of such locals definitely assigned (None: unreachable).
    `return`, `break`, `continue` and `abort();` end a path. Only a
    statement `x = e;` assigns (`e` read first), and a call taking `&x` for
    an out-parameter its callee writes before reading (`written_out_args`);
    every other mention is a read, any other `&x` for an out-parameter too
    (its copy-in reads `x`); a mention in an unevaluated operand is none. A loop's condition and body are checked
    once, in its entry state: a later iteration starts with at least as much
    assigned, except a local declared in the body, which no path can assign
    before its declaration (so it is unassigned in the entry state too, and
    the core's `declUninit` makes it indeterminate again); a loop exits with its
    entry state (none for a constant-true or empty condition) met with every
    `break`'s, a `do` body's end met with every `continue`'s reaches the
    condition."""
    body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
    tracked: dict[str, str] = {}
    # Struct locals without an initializer: decl id -> the paths (field
    # names) of their scalar leaves; the state holds (decl id, path) per
    # leaf assigned.
    struct_leaves: dict[str, list[tuple]] = {}
    stack = [body]
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            for d in x.get("inner", []) if x.get("kind") == "DeclStmt" else []:
                if d.get("kind") != "VarDecl" or "init" in d or d.get("id") in prog.guard_locals:
                    continue
                if d.get("id") in f.ends:
                    # `const T *end;` (`end_pointers`): read only after its
                    # one `end = p + n;`.
                    tracked[d["id"]] = d.get("name", "")
                    continue
                where = f"variable {d.get('name')}"
                t = parse_type(node_qt(d["type"], where), prog.structs, where, allow_array=True, allow_const=True)
                if t[0] == "array":
                    reject(f"declaration without an initializer of an array or struct (an array, no per-element tracking: {d.get('name')}, {line_of(d)})")
                if t[0] == "union":
                    # Tracked bytewise by the model: a read of a byte never
                    # written is `ub` there (Lib/Std.lean "Unions").
                    continue
                tracked[d["id"]] = d.get("name", "")
                if t[0] == "struct":
                    struct_leaves[d["id"]] = leaf_paths(prog, t, d)
            stack.extend(v for kk, v in x.items() if isinstance(v, (dict, list)) and kk != "referencedDecl")
        elif isinstance(x, list):
            stack.extend(x)
    if not tracked:
        return

    def member_path(x):
        """(decl id, field-name path, root DeclRef) of `d.f.g` (also `d`)
        rooted at a tracked struct local, else None."""
        x = strip_paren(x)
        path = []
        while x.get("kind") == "MemberExpr" and not x.get("isArrow"):
            path.append(x.get("name"))
            x = strip_paren(kid(x, 0))
        if x.get("kind") == "DeclRefExpr" and x.get("referencedDecl", {}).get("id") in struct_leaves:
            return x["referencedDecl"]["id"], tuple(reversed(path)), x
        return None

    def missing(d, prefix, a) -> bool:
        return any(lf[:len(prefix)] == prefix and (d, lf) not in a for lf in struct_leaves[d])

    def reads(n, a):
        # `&x` of a local passed to an out-parameter that the callee writes
        # before reading on every path (`pointee_written`) is an assignment
        # of `x` by the call, not a read: the value copied in is never
        # observed (`FnCtx.pointer_arg` copies in a zero for it).
        outs = written_out_args(prog, n, tracked)
        st = [n]
        inner_assigned = set()
        while st:
            x = st.pop()
            if isinstance(x, dict):
                if id(x) in SKIP_IDS or id(x) in outs:
                    continue
                if x.get("kind") == "BinaryOperator" and x.get("opcode") in ("&&", "||"):
                    # The left operand runs first, the right only sometimes
                    # (`FnCtx.e_logical`): the right's reads are checked
                    # after the left's assignments, and its own assignments
                    # are not definite after the operator.
                    # (Each operand under a parenthesis node, so an operand
                    # that is itself `y = e` is an inner assignment.)
                    a1 = reads({"kind": "ParenExpr", "inner": [kid(x, 0)]}, a)
                    reads({"kind": "ParenExpr", "inner": [kid(x, 1)]}, a1)
                    inner_assigned |= a1 - a
                    continue
                if x is not n and x.get("kind") == "BinaryOperator" and x.get("opcode") == "=":
                    # `x = e` inside a controlling expression (`FnCtx.e_assign`):
                    # `e` is read, then `x` assigned; its object is named
                    # nowhere else in the expression, so the order against
                    # the other operands does not matter.
                    a2 = reads(kid(x, 1), a)
                    d = assigns(strip_paren(kid(x, 0)))
                    if d is None:
                        a2 = reads(kid(x, 0), a2)
                    inner_assigned |= (a2 - a) | (d or set())
                    continue
                mp = member_path(x) if x.get("kind") in ("MemberExpr", "DeclRefExpr") else None
                if mp is not None:
                    d, path, ref = mp
                    if ref.get("nonOdrUseReason") != "unevaluated" and missing(d, path, a):
                        what = ".".join((tracked[d],) + path)
                        reject(f"read of {what}, which may be uninitialised ({line_of(x)}): "
                               "assign every member on every path before the read")
                    continue
                if x.get("kind") == "DeclRefExpr" and x.get("nonOdrUseReason") != "unevaluated":
                    d = x.get("referencedDecl", {}).get("id")
                    if d in tracked and d not in a:
                        why = out_arg_of(prog, n, d)
                        reject(f"read of {tracked[d]}, which may be uninitialised ({line_of(x)}): "
                               f"assign it on every path before the read{why}")
                st.extend(v for v in x.values() if isinstance(v, (dict, list)))
            elif isinstance(x, list):
                st.extend(x)
        WRITTEN_ARGS.update(outs)
        done = set(inner_assigned)
        for d in outs.values():
            done |= {(d, lf) for lf in struct_leaves[d]} if d in struct_leaves else {d}
        return a | done

    def assigns(lhs):
        mp = member_path(lhs)
        if mp is not None:
            # `d = e` or `d.f = e`: every leaf under the path assigned.
            d, path, _ = mp
            return {(d, lf) for lf in struct_leaves[d] if lf[:len(path)] == path}
        d = lhs.get("referencedDecl", {}).get("id") if lhs.get("kind") == "DeclRefExpr" else None
        return {d} if d in tracked else None

    flow(prog, f, body, assigns, reads)


def flow(prog: Program, f: Func, body: dict, assigns, reads, at_exit=None, taken=None) -> None:
    """A forward definite-assignment analysis over a structured function body
    (`check_assigned`, `pointee_written`). The state is the set of tracked
    keys definitely assigned (None: unreachable). `assigns(lhs)` names the
    keys a statement `lhs = e;` assigns (after `e` is read), or None;
    `reads(n, a)` checks the reads of the evaluated parts of `n` in state `a`
    and returns the state after them; `at_exit(a)` is called at each
    `return` (after its value is read) and at the end of the body if it is
    reachable. `return`, `break`, `continue` and `abort();` end a path. A
    loop's condition and body are checked once, in its entry state (a later
    iteration starts with at least as much assigned); a loop exits with its
    entry state (none for a constant-true or empty condition) met with every
    `break`'s; a `do` body's end met with every `continue`'s reaches the
    condition; nodes of `SKIP_IDS` (removed by the translation) are none;
    an `if` of `taken` (a test-and-write guard, `pointee_written`) runs its
    branch if its value is true and is skipped if false; one whose value is
    a string (a fallback guard) adds that key to the state.
    `goto L;` ends a path and its state flows to `L` (`check_gotos`: a label
    is directly in a block enclosing every goto to it): a label's state is
    the meet of the state falling into it and every goto's. A backward goto
    makes a cycle, so the analysis runs to a fixpoint: each pass reads the
    goto states of the previous one (none at first: optimistic), they only
    shrink, and the last pass reads its own. A rejection in an earlier pass
    happens in a state with at least as much assigned as the fixpoint's,
    so it would happen there too. A backward goto re-runs a declaration,
    which makes its object indeterminate again (C17 6.2.4p6); no key needs
    removing there: the state at the declaration is a meet over every path
    to it, one of which reaches it for the first time, where nothing has
    assigned the object (a forward jump past it is rejected, `check_gotos`;
    a loop body is checked in its entry state)."""
    taken = taken or {}
    loops: list[tuple[list, list]] = []   # (break states, continue states)
    # Label decl id -> the meet of the goto states into it: of the previous
    # pass (`label_in`), of this pass (`label_now`).
    label_in: dict = {}
    label_now: dict = {}
    has_labels = contains_kind(body, "LabelStmt")

    def meet(states):
        live = [s for s in states if s is not None]
        return frozenset.intersection(*live) if live else None

    def const_true(c) -> bool:
        while c.get("kind") in ("ParenExpr", "ImplicitCastExpr"):
            c = kid(c, 0)
        return c.get("kind") == "IntegerLiteral" and int(c.get("value", "0")) != 0

    def loop(run_body, a):
        loops.append(([], []))
        b = run_body(a)
        brks, conts = loops.pop()
        return b, brks, conts

    def label_entry(n, a):
        """The state at a chain of labels `n` reached by falling in with `a`
        (None: unreachable), and the statement it labels."""
        ins = [a]
        while n.get("kind") == "LabelStmt":
            ins.append(label_in.get(n.get("declId")))
            n = kid(n, 0)
        return meet(ins), n

    def st(n, a):
        k = n.get("kind")
        if isinstance(taken.get(id(n)), str):
            return a | {taken[id(n)]}
        if id(n) in SKIP_IDS:
            return a
        if k == "CompoundStmt":
            cur, live = a, True
            for c in n.get("inner", []):
                if c.get("kind") == "LabelStmt":
                    # Reached by falling in (if live) and by its gotos.
                    entry, c = label_entry(c, cur if live else None)
                    if entry is not None:
                        cur, live = entry, True
                if not live and has_labels:
                    # Unreachable in this pass (a later pass may reach it
                    # through a label): checking it in a stale state could
                    # reject what the fixpoint admits.
                    continue
                r = st(c, cur)
                if r is None:
                    live = False
                else:
                    cur = r
            return cur if live else None
        if k == "LabelStmt":
            entry, sub = label_entry(n, a)
            return st(sub, a if entry is None else entry)
        if k == "GotoStmt":
            t = n.get("targetLabelDeclId")
            label_now[t] = a if t not in label_now else meet([label_now[t], a])
            return None
        if k == "DeclStmt":
            for d in n.get("inner", []):
                a = reads(d, a)
            return a
        if k == "ParenExpr":
            return st(kid(n, 0), a)
        if k == "BinaryOperator" and n.get("opcode") == ",":
            # `a, b;`: `a` then `b` (a sequence point between, C17 6.5.17p2).
            cur = st(kid(n, 0), a)
            return None if cur is None else st(kid(n, 1), cur)
        if k == "BinaryOperator" and n.get("opcode") == "=":
            lhs = strip_paren(kid(n, 0))
            ci = chained_inner(kid(n, 1))
            # `a = b = e;` (`Stmts.chained_assign`): `b = e` as a statement,
            # then `a` gets `b`'s value, a read of the now assigned `b`.
            a = st(ci, a) if ci is not None else reads(kid(n, 1), a)
            if a is None:
                return None
            d = assigns(lhs)
            if d is not None:
                return a | d
            return reads(lhs, a)
        if k == "IfStmt":
            inner = n.get("inner", [])
            if id(n) in taken:
                w, o = TW_BRANCH[id(n)]
                if taken[id(n)]:
                    return st(inner[w], a)
                return st(inner[o], a) if o is not None else a
            a = reads(inner[0], a)
            t = st(inner[1], a)
            e = st(inner[2], a) if n.get("hasElse") else a
            return meet([t, e])
        if k == "WhileStmt":
            c = kid(n, 0)
            a = reads(c, a)
            _, brks, _ = loop(lambda s: st(kid(n, 1), s), a)
            return meet(brks if const_true(c) else [a] + brks)
        if k == "DoStmt":
            c = kid(n, 1)
            b, brks, conts = loop(lambda s: st(kid(n, 0), s), a)
            head = meet([b] + conts)
            if head is None:
                return meet(brks)
            head = reads(c, head)
            return meet(brks if const_true(c) else [head] + brks)
        if k == "ForStmt":
            init, _, cond, inc, fbody = (n.get("inner", []) + [{}] * 5)[:5]
            cur = st(init, a) if init else a
            if cur is None:
                return None
            if cond:
                cur = reads(cond, cur)
            b, brks, conts = loop(lambda s: st(fbody, s), cur)
            end = meet([b] + conts)
            if inc and end is not None:
                st(inc, end)
            return meet(brks if not cond or const_true(cond) else [cur] + brks)
        if k == "SwitchStmt":
            # Each item is entered from the previous one (fall through) or
            # from the controlling expression; the switch exits at a
            # `break`, the end of the last item, or (no `default`) at once.
            # A `continue` belongs to the enclosing loop.
            a = reads(kid(n, 0), a)
            items = switch_items(prog, n, switch_kind(prog, n), f.ret)
            conts = loops[-1][1] if loops else []
            loops.append(([], conts))
            cur = None
            for s0, vals, d in items:
                entry = meet([cur, a]) if (vals or d) else cur
                cur = st(s0, entry) if entry is not None else None
            brks, _ = loops.pop()
            dflt = any(d for _, _, d in items)
            return meet([cur] + brks + ([] if dflt else [a]))
        if k == "ReturnStmt":
            a = reads(n, a)
            if at_exit:
                at_exit(a)
            return None
        if k == "BreakStmt":
            loops[-1][0].append(a)
            return None
        if k == "ContinueStmt":
            loops[-1][1].append(a)
            return None
        a = reads(n, a)
        if k == "CallExpr" and is_abort(n, prog):
            return None   # `abort();` does not return
        return a

    for _ in range(MAX_GOTO_PASSES):
        label_now.clear()
        end = st(body, frozenset())
        if label_now == label_in:
            break
        label_in = dict(label_now)
    else:
        raise RuntimeError(f"internal: the definite assignment analysis of {f.name} did not converge")
    if end is not None and at_exit:
        at_exit(end)


class NotWritten(Exception):
    pass


def pointee_written(prog: Program, g: Func, j: int, present: bool = True) -> bool:
    """Whether `g` writes the whole object its out-parameter `j` points to
    before anything reads it, on every path to a return (`flow`): an
    assignment `*p = e;` writes it; a read (`*p`, `p->m`, `*p op= e`, passing
    `p` on to a parameter that is not itself written first) before that is
    a reading path; passing `p` on to a callee's parameter that is written
    first writes it; a path ending in `abort();` needs nothing. Then the value
    copied in at a call is never observed, so a guarded nullable parameter
    may take a null argument (`find_guards`), and a caller may pass `&x` of
    a local `x` not yet assigned (`check_assigned`, `written_out_args`: a
    zero is copied in). With `present` (the argument is not null) a
    test-and-write guard `if (p) *p = e;` of `p` (`find_guards`) is always
    taken, so it writes; without (a null argument) it is never taken.
    Memoized; a cycle (recursion, rejected later) is a reading path."""
    if g.params[j][0] in g.walked:
        return False   # a walked parameter: `*p` is one element of the object
    key = (g.name, j, present)
    if key in prog.written:
        return prog.written[key]
    prog.written[key] = False
    pid = g.params[j][0]
    body = [c for c in g.node["inner"] if c.get("kind") == "CompoundStmt"][0]

    def passed_on(n: dict) -> set[int]:
        out = set()
        st = [n]
        while st:
            x = st.pop()
            if isinstance(x, dict):
                if id(x) in SKIP_IDS:
                    continue
                if x.get("kind") == "ReturnStmt" and g.ret_ptr == j and x.get("inner"):
                    # `return p;` of the returned out-parameter: not a read.
                    y = strip_lvalue(strip_noop(x["inner"][0]))
                    if y.get("kind") == "DeclRefExpr" and y.get("referencedDecl", {}).get("id") == pid:
                        out.add(id(y))
                if x.get("kind") == "CallExpr" and strip_callee(x) in OVERFLOW_BUILTINS and \
                        len(x.get("inner", [])) == 4:
                    # An overflow builtin's result: written, never read.
                    y = strip_lvalue(strip_noop(x["inner"][3]))
                    if y.get("kind") == "DeclRefExpr" and y.get("referencedDecl", {}).get("id") == pid:
                        out.add(id(y))
                if x.get("kind") == "CallExpr":
                    h = prog.funcs.get(strip_callee(x))
                    for k, a in enumerate(x.get("inner", [])[1:]):
                        y = strip_lvalue(strip_noop(a))
                        if h is not None and h.pointer_mode(k) == "out" and y.get("kind") == "DeclRefExpr" and \
                                y.get("referencedDecl", {}).get("id") == pid and pointee_written(prog, h, k):
                            out.add(id(y))
                st.extend(v for v in x.values() if isinstance(v, (dict, list)))
            elif isinstance(x, list):
                st.extend(x)
        return out

    def reads(n, a):
        if pid in a:
            return a
        ok = passed_on(n)
        seen = False
        st = [n]
        while st:
            x = st.pop()
            if isinstance(x, dict):
                if id(x) in SKIP_IDS:
                    continue
                if x.get("kind") == "DeclRefExpr" and x.get("referencedDecl", {}).get("id") == pid and \
                        x.get("nonOdrUseReason") != "unevaluated":
                    if id(x) not in ok:
                        raise NotWritten
                    seen = True
                st.extend(v for v in x.values() if isinstance(v, (dict, list)))
            elif isinstance(x, list):
                st.extend(x)
        return a | {pid} if seen else a

    def assigns(lhs):
        if lhs.get("kind") == "UnaryOperator" and lhs.get("opcode") == "*":
            y = strip_lvalue(kid(lhs, 0))
            if y.get("kind") == "DeclRefExpr" and y.get("referencedDecl", {}).get("id") == pid:
                return {pid}
        return None

    def at_exit(a):
        if pid not in a:
            raise NotWritten

    def at_exit_null(a):
        if "$fb" in a:
            at_exit(a)

    taken = {gid: present for gid, q in TW_GUARDS.items() if q == pid}
    # With a null argument the fallback object exists from the fallback
    # guard on: a return before it observes nothing (its state lacks "$fb").
    fb = prog.guard_ifs.get((g.name, j))
    if not present and fb is not None:
        taken[fb] = "$fb"
    try:
        flow(prog, g, body, assigns, reads, at_exit_null if not present and fb is not None else at_exit, taken)
        r = True
    except NotWritten:
        r = False
    prog.written[key] = r
    return r


# The `id()`s of `x` in `&x` arguments that `check_assigned` counted as the
# call's assignment of an unassigned local (`FnCtx.pointer_arg` copies in a
# zero for them).
WRITTEN_ARGS: set = set()


def written_out_args(prog: Program, n: dict, tracked: dict) -> dict:
    """In `n`, the `&x` arguments (`x` a tracked local, no fields) for
    out-parameters their callee writes before reading (`pointee_written`):
    `id()` of the `x` reference -> its decl id."""
    out = {}
    st = [n]
    while st:
        x = st.pop()
        if isinstance(x, dict):
            if x.get("kind") == "CallExpr" and strip_callee(x) in OVERFLOW_BUILTINS and len(x.get("inner", [])) == 4:
                # The overflow builtins write `*r` and never read it.
                y = strip_noop(x["inner"][3])
                if y.get("kind") == "UnaryOperator" and y.get("opcode") == "&":
                    r = strip_paren(kid(y, 0))
                    d = r.get("referencedDecl", {}).get("id") if r.get("kind") == "DeclRefExpr" else None
                    if d in tracked:
                        out[id(r)] = d
            if x.get("kind") == "CallExpr":
                g = prog.funcs.get(strip_callee(x))
                for k, a in enumerate(x.get("inner", [])[1:]):
                    y = strip_noop(a)
                    if g is None or g.pointer_mode(k) != "out" or y.get("kind") != "UnaryOperator" \
                            or y.get("opcode") != "&":
                        continue
                    r = strip_paren(kid(y, 0))
                    d = r.get("referencedDecl", {}).get("id") if r.get("kind") == "DeclRefExpr" else None
                    if d in tracked and pointee_written(prog, g, k):
                        out[id(r)] = d
            st.extend(v for v in x.values() if isinstance(v, (dict, list)))
        elif isinstance(x, list):
            st.extend(x)
    return out


def out_arg_of(prog: Program, n: dict, d: str) -> str:
    """A note for a read of the unassigned local `d` that is an `&d`
    argument for an out-parameter whose callee may read it first."""
    st = [n]
    while st:
        x = st.pop()
        if isinstance(x, dict):
            if x.get("kind") == "CallExpr":
                g = prog.funcs.get(strip_callee(x))
                for k, a in enumerate(x.get("inner", [])[1:]):
                    y = strip_noop(a)
                    if g is not None and g.pointer_mode(k) == "out" and y.get("kind") == "UnaryOperator" and \
                            y.get("opcode") == "&" and mentions(y, d) and not pointee_written(prog, g, k):
                        return (f" (passed as &{strip_paren(kid(y, 0)).get('referencedDecl', {}).get('name', '?')} "
                                f"to {g.name}, which may read *{g.params[k][1]} before writing it on some path)")
            st.extend(v for v in x.values() if isinstance(v, (dict, list)))
        elif isinstance(x, list):
            st.extend(x)
    return ""


def strip_lvalue(n: dict) -> dict:
    """`n` without parentheses and the lvalue-to-rvalue conversion."""
    n = strip_paren(n)
    if n.get("kind") == "ImplicitCastExpr" and n.get("castKind") == "LValueToRValue":
        n = strip_paren(kid(n, 0))
    return n


def strip_callee(call: dict) -> str | None:
    """The name of the function a CallExpr calls directly, else None."""
    c = call.get("inner", [{}])[0]
    while c.get("kind") in ("ImplicitCastExpr", "ParenExpr"):
        c = kid(c, 0)
    return c.get("referencedDecl", {}).get("name") if c.get("kind") == "DeclRefExpr" else None


def is_null_constant(n: dict) -> bool:
    """`n` is a null pointer constant as clang spells it: `0`, `NULL`
    (`((void *)0)`), through parentheses and the pointer casts."""
    while True:
        k = n.get("kind")
        if k == "ParenExpr" or (k in ("ImplicitCastExpr", "CStyleCastExpr")
                                and n.get("castKind") in ("NullToPointer", "BitCast", "NoOp")):
            n = kid(n, 0)
        elif k == "IntegerLiteral":
            return n.get("value") == "0"
        else:
            return False


def null_test(c: dict, f: Func, negated: bool) -> str | None:
    """The decl id of the out-parameter `p` that `c` tests for null, exactly:
    `!p`, `p == NULL`, `p == 0` (`negated`: true when p is null), or `p`,
    `p != NULL`, `p != 0` (true when p is non-null); else None."""
    c = strip_paren(c)
    if negated and c.get("kind") == "UnaryOperator" and c.get("opcode") == "!":
        c = strip_lvalue(kid(c, 0))
        if c.get("kind") == "ImplicitCastExpr" and c.get("castKind") == "PointerToBoolean":
            c = strip_lvalue(kid(c, 0))
    elif c.get("kind") == "BinaryOperator" and c.get("opcode") == ("==" if negated else "!="):
        if not is_null_constant(kid(c, 1)):
            return None
        c = strip_lvalue(kid(c, 0))
    elif not negated:
        c = strip_lvalue(c)
        if c.get("kind") == "ImplicitCastExpr" and c.get("castKind") == "PointerToBoolean":
            c = strip_lvalue(kid(c, 0))
    else:
        return None
    pid = c.get("referencedDecl", {}).get("id") if c.get("kind") == "DeclRefExpr" else None
    return pid if f.modes.get(pid) == "out" else None


def find_guards(prog: Program, f: Func) -> None:
    """Nullable out-parameters (README, "Out-parameters"), two shapes.

    A fallback guard: a top-level statement of `f`'s body `if (!p) p = &d;`
    (or `if (p == NULL)`, `if (p == 0)`, the assignment alone in braces), `p`
    an out-parameter not mentioned by an earlier statement except in
    test-and-write guards (below), `d` a local of `p`'s pointee type declared
    by an earlier top-level declaration (alone or with others), mentioned
    nowhere but the guard, without an initializer or with a constant one.
    After the guard `p` is never null. The guard and `d`'s declarator are
    removed from the translation (`SKIP_IDS`, `guard_locals`); `p` keeps its
    copy-in/copy-out slot, and a null argument at a call (`FnCtx.e_call`)
    copies in `d`'s initial value and drops the copy-out: the callee then
    works on a fresh object of `d`'s value, exactly as C does with `d`.
    Without an initializer, `d`'s value is indeterminate, so a null argument
    is admitted only if `f` writes `*p` before reading it on every path
    (`pointee_written`, with the test-and-write guards not taken).

    A test-and-write guard: `if (p) *p = e;` (or `p != NULL`, `p != 0`;
    an `else` branch not naming `p`, run when `p` is null; also reversed,
    `if (!p) E else *p = e;`, `E` not naming `p`: `TW_BRANCH`), or a block body `if (p) { ... }` with other statements and
    exactly one top-level `*p = e;`, its only mention of `p`, anywhere in the body before a
    fallback guard of `p` (or anywhere, without one), `e` not mentioning
    `p`. A parameter with one (`Func.tw`) takes a trailing boolean flag,
    "present": a null argument passes false (and `d`'s value, or a zero,
    never observed), any other true; the guard is `if (present) body`
    (`Stmts.s_if`, `TW_GUARDS`): the whole body is skipped when `p` is null,
    as in C, and the `else` branch runs exactly then. Such a parameter mentioned before its
    fallback guard (or anywhere, without one) other than in its
    test-and-write guards is rejected."""
    body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
    stmts = body.get("inner", [])
    fallback: dict[str, int] = {}   # p's decl id -> the index of its fallback guard
    for i, g in enumerate(stmts):
        if g.get("kind") != "IfStmt" or g.get("hasElse") or g.get("hasInit") or g.get("hasVar"):
            continue
        cond, then = g["inner"][0], g["inner"][1]
        pid = null_test(cond, f, negated=True)
        if pid is None:
            continue
        if then.get("kind") == "CompoundStmt" and len(then.get("inner", [])) == 1:
            then = then["inner"][0]
        if not (then.get("kind") == "BinaryOperator" and then.get("opcode") == "="):
            continue
        lhs, rhs = strip_paren(kid(then, 0)), strip_paren(kid(then, 1))
        if lhs.get("kind") != "DeclRefExpr" or lhs.get("referencedDecl", {}).get("id") != pid or \
                rhs.get("kind") != "UnaryOperator" or rhs.get("opcode") != "&":
            continue
        dref = strip_paren(kid(rhs, 0))
        if dref.get("kind") != "DeclRefExpr":
            continue
        did = dref.get("referencedDecl", {}).get("id")
        name = dict((q, nm) for q, nm, _ in f.params)[pid]
        where = f"nullable out-parameter {name} of {f.name}, {line_of(g)}"
        decl = [s_ for s_ in stmts[:i] if s_.get("kind") == "DeclStmt"
                and did in [d.get("id") for d in s_.get("inner", [])]]
        if not decl:
            reject(f"guard of a {where}: its fallback must be a local declared before it, at the top level of the body")
        d = [x for x in decl[0]["inner"] if x.get("id") == did][0]
        others = [x for x in decl[0]["inner"] if x is not d]
        if any(mentions(s_, did) for j, s_ in enumerate(stmts) if j != i and s_ is not decl[0]) or \
                any(mentions(x, did) for x in others):
            reject(f"guard of a {where}: its fallback {dref['referencedDecl'].get('name')} is used outside the guard")
        t = dict((q, ty) for q, _, ty in f.params)[pid]
        dt = parse_type(node_qt(d["type"], where), prog.structs, where, allow_const=True)
        if d.get("storageClass") or dt != t:
            reject(f"guard of a {where}: its fallback must be a local of the pointee's type")
        init = None
        if d.get("inner"):
            if d.get("init") != "c" or t[0] in ("struct", "array"):
                reject(f"guard of a {where}: its fallback's initializer must be an integer constant")
            init = const_value(prog, d["inner"][-1], t)
        if pid in fallback:
            continue   # a second guard: `p` is no longer null, a null test (`check_pointers`)
        fallback[pid] = i
        prog.guards[(f.name, [q for q, _, _ in f.params].index(pid))] = init
        prog.guard_locals.add(did)
        prog.guard_ifs[(f.name, [q for q, _, _ in f.params].index(pid))] = id(g)
        SKIP_IDS.add(id(g))
        SKIP_IDS.add(id(decl[0]) if not others else id(d))
    # Test-and-write guards, before a parameter's fallback guard.
    tw: dict[str, list] = {}
    st = [(c, j) for j, c in enumerate(stmts)]
    while st:
        x, top = st.pop()
        if isinstance(x, list):
            st.extend((y, top) for y in x)
            continue
        if not isinstance(x, dict):
            continue
        if x.get("kind") == "IfStmt" and not x.get("hasInit") and not x.get("hasVar"):
            pid = null_test(x["inner"][0], f, negated=False)
            neg = False
            if pid is None and x.get("hasElse"):
                # `if (!p) E else W`: W the guarded write.
                pid = null_test(x["inner"][0], f, negated=True)
                neg = True
                if pid is not None and mentions(x["inner"][1], pid):
                    pid = None   # not this shape: `p` used under `!p` (`check_pointers` rejects)
            if pid is not None and top < fallback.get(pid, len(stmts)):
                name = dict((q, nm) for q, nm, _ in f.params)[pid]
                where = f"test-and-write guard of the nullable out-parameter {name} of {f.name}, {line_of(x)}"
                w, o = (2, 1) if neg else (1, 2 if x.get("hasElse") else None)
                if o is not None and mentions(x["inner"][o], pid):
                    reject(f"{where}: an else naming {name} (only *{name} = e; under a null test of {name})")
                then = x["inner"][w]
                body_stmts = then.get("inner", []) if then.get("kind") == "CompoundStmt" else [then]
                writes = []   # the `*p = e;` statements of the body's top level
                for s_ in body_stmts:
                    lhs = strip_paren(kid(s_, 0)) if s_.get("kind") == "BinaryOperator" and \
                        s_.get("opcode") == "=" else {}
                    y = strip_lvalue(kid(lhs, 0)) if lhs.get("kind") == "UnaryOperator" and \
                        lhs.get("opcode") == "*" else {}
                    if y.get("kind") == "DeclRefExpr" and y.get("referencedDecl", {}).get("id") == pid:
                        if mentions(kid(s_, 1), pid):
                            reject(f"{where}: *{name} = e; with {name} in e (a read of *{name})")
                        writes.append(y)
                if len(writes) != 1:
                    reject(f"{where}: its body must be exactly *{name} = e; or a block with exactly one "
                           f"*{name} = e; at its top level")
                if mentions_except(then, pid, {id(y) for y in writes}):
                    reject(f"{where}: {name} used in its body other than as *{name} = e;")
                tw.setdefault(pid, []).append(x)
                TW_BRANCH[id(x)] = (w, o)
                if o is not None:
                    st.append((x["inner"][o], top))   # guards of other parameters
                continue
        st.extend((v, top) for v in x.values() if isinstance(v, (dict, list)))
    for pid in set(tw) | set(fallback):
        name = dict((q, nm) for q, nm, _ in f.params)[pid]
        inside = {id(g) for g in tw.get(pid, [])}
        end = fallback.get(pid, len(stmts))
        if any(mentions_except(s_, pid, inside) for s_ in stmts[:end]):
            if pid in fallback:
                reject(f"guard of a nullable out-parameter {name} of {f.name}, {line_of(stmts[end])}: "
                       f"the parameter is used before the guard (other than in if ({name}) *{name} = e;)")
            reject(f"nullable out-parameter {name} of {f.name}: used outside a test-and-write guard "
                   f"if ({name}) *{name} = e;")
    for pid, guards in tw.items():
        for g in guards:
            TW_GUARDS[id(g)] = pid
            SKIP_IDS.add(id(g["inner"][0]))   # the test: the presence flag
    f.tw = [q for q, _, _ in f.params if q in tw]


def mentions_except(n, decl_id: str, skip: set[int]) -> bool:
    """`n` names `decl_id` outside the nodes whose `id()` is in `skip`."""
    stack = [n]
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            if id(x) in skip:
                continue
            if x.get("kind") == "DeclRefExpr" and x.get("referencedDecl", {}).get("id") == decl_id:
                return True
            stack.extend(v for v in x.values() if isinstance(v, (dict, list)))
        elif isinstance(x, list):
            stack.extend(x)
    return False


# Test-and-write guards (`find_guards`): `id()` of the IfStmt -> the decl id
# of the parameter it tests.
TW_GUARDS: dict[int, str] = {}
# ... and its branches: the index (in `inner`) of the guarded write's
# branch, taken when `p` is present, and of the other branch (an `else` not
# naming `p`), taken when it is null, or None.
TW_BRANCH: dict[int, tuple[int, int | None]] = {}


def leaf_paths(prog: Program, t, d: dict, prefix: tuple = ()) -> list[tuple]:
    """The field-name paths of the scalar leaves of struct type `t` (a
    struct local without an initializer, `check_assigned`); an array member
    is rejected (no per-element tracking)."""
    out = []
    for name, ft in prog.structs[t[1]]:
        if ft[0] == "array":
            reject(f"declaration without an initializer of an array or struct (an array member, no per-element "
                   f"tracking: {d.get('name')}.{name}, "
                   f"{line_of(d)})")
        if ft[0] == "struct":
            out += leaf_paths(prog, ft, d, prefix + (name,))
        else:
            out.append(prefix + (name,))
    return out


def is_abort(n: dict, prog: Program) -> bool:
    """`n` (a CallExpr) calls the C library's `abort` (the program cannot
    define one: a reserved name)."""
    c = strip_paren(kid(n, 0))
    while c.get("kind") == "ImplicitCastExpr":
        c = strip_paren(kid(c, 0))
    d = c.get("referencedDecl", {})
    return c.get("kind") == "DeclRefExpr" and d.get("name") == "abort" and "abort" not in prog.funcs


# --- bounds ----------------------------------------------------------------------------


def frame_weight(prog: Program, f: Func) -> int:
    """An over-estimate of `f`'s stack frame in any of the oracle's builds."""
    params = sum(sizeof(t, prog.structs) for _, _, t in f.params)
    ret = sizeof(f.ret, prog.structs) + (8 if f.ret_ptr_type is not None else 0)
    return FRAME_FACTOR * (f.frame + params + ret) + 64 * (f.nlocals + len(f.params) + len(f.calls)) + FRAME_BASE


def check_calls(prog: Program) -> None:
    """No recursion; every call chain at most MAX_CALL_DEPTH deep and of total
    frame weight at most STACK_BUDGET."""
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
            callees = sorted(prog.funcs[f].calls)
            if i < len(callees):
                stack.append((f, i + 1))
                g = callees[i]
                if state.get(g) == 1:
                    reject(f"recursion ({f} calls {g})")
                if state.get(g) != 2:
                    stack.append((g, 0))
                continue
            depth = 1 + max((memo[g][0] for g in callees), default=0)
            weight = frame_weight(prog, prog.funcs[f]) + max((memo[g][1] for g in callees), default=0)
            if depth > MAX_CALL_DEPTH:
                reject(f"call chain deeper than {MAX_CALL_DEPTH} (from {f})")
            if weight > STACK_BUDGET:
                reject(f"call chain stack weight {weight} over {STACK_BUDGET} bytes (from {f})")
            memo[f] = (depth, weight)
            state[f] = 2


# --- the translation -------------------------------------------------------------------


def case_funcs(prog: Program) -> list[str]:
    """The functions a conformance case may call: those without pointer
    parameters (a case passes values; a function with pointer parameters is
    tested through a caller) and without parameters holding bit-fields (the
    harness's initializer would wrap an argument outside a field's width,
    the case runner would not)."""
    return [nm for nm in prog.order if not any(pid in prog.funcs[nm].modes for pid, _, _ in prog.funcs[nm].params)
            and not any(has_bitfield(prog, t) for _, _, t in prog.funcs[nm].params)
            and not any(has_union(t, prog.structs) for _, _, t in prog.funcs[nm].params)
            and not has_union(prog.funcs[nm].ret, prog.structs)
            and not any(has_ptr_field(prog, t) for t in [prog.funcs[nm].ret] + [t for _, _, t in prog.funcs[nm].params])
            and not any(anon_struct(t) for t in [prog.funcs[nm].ret] + [t for _, _, t in prog.funcs[nm].params])]


def anon_struct(t) -> bool:
    """`t` is an anonymous struct named by a typedef, or an array of them:
    the oracle harness declares a case's arguments and result as `struct T`,
    which names no complete type then (`ANON_STRUCTS`). A function of such a
    parameter or result is tested through its callers."""
    while t[0] == "array":
        t = t[1]
    return t[0] == "struct" and t[1] in ANON_STRUCTS


def case_structs(prog: Program) -> dict:
    """The structs a case type may hold: none with a pointer field."""
    return {k: v for k, v in prog.structs.items() if not has_ptr_field(prog, ("struct", k))}


def translate(src: str, module: str | None) -> tuple[str, dict]:
    text = open(src, encoding="utf-8", errors="surrogateescape", newline="").read()
    macros = raw_gate(text)
    OWN_RESERVED.clear()
    IMPLEMENTATION[0] = re.search(r"^// lhl-implementation$", text, re.M) is not None
    PROBE_NAMES[:] = sorted({x for x in IDENT.findall(text) if re.match(r"_[A-Z_]|_", x)})
    global _PROBED
    _PROBED = None
    toolchain.check()
    r = tool(toolchain.syntax_check, src)
    if r.returncode != 0:
        errs = [ln for ln in r.stderr.splitlines() if ": error: " in ln]
        reject(f"does not compile: {(errs[0].split(': error: ', 1)[1] if errs else r.stderr.strip()[-200:])}")
    r = tool(toolchain.ast_json, src)
    if r.returncode != 0:
        raise RuntimeError(f"clang -ast-dump failed after a clean compile: {r.stderr[-500:]}")
    tu = json.loads(r.stdout)
    load_inventory()
    annotate_files(tu)
    # clang names the main file as given on its command line.
    prog = Program(text, src)
    std_typedefs(tu, src)
    if BE_SUFFIX:
        target_independence(src, tu)
    own = [n for n in tu.get("inner", []) if not n.get("isImplicit") and loc_file(n) == src]
    if not own:
        reject("no declarations")
    collect(prog, tu)
    errno_refs(prog, tu)
    ctype_refs(prog, tu)
    # Uses of pointer fields first, then pointers: a null test or a pointer
    # comparison is named as such, not as the pointer conversion inside it.
    check_ptr_fields(prog, own)
    global_uses(prog)
    for name in prog.order:
        cast_away(prog, prog.funcs[name])
    const_callers(prog)
    SKIP_IDS.clear()
    TW_GUARDS.clear()
    TW_BRANCH.clear()
    WRITTEN_ARGS.clear()
    TABLE_ARGS.clear()
    for name in prog.order:
        find_guards(prog, prog.funcs[name])
    RET_PTR_CALLS.clear()
    RET_NULL_TESTS.clear()
    ADMITTED_CASTS.clear()
    ret_ptr_param(prog)
    for name in prog.order:
        ret_ptr_calls(prog, prog.funcs[name])
    for name in prog.order:
        table_pointers(prog, prog.funcs[name])
    walk_params(prog)
    for name in prog.order:
        end_pointers(prog, prog.funcs[name])
    for name in prog.order:
        check_pointers(prog, prog.funcs[name])
    nodes = 0
    for n in own:
        nodes += check_tree(n)
        if nodes > MAX_NODES:
            reject(f"program over {MAX_NODES} AST nodes")
    if not prog.funcs:
        reject("no function definitions")
    for name in prog.order:
        check_gotos(prog, prog.funcs[name])
    for name in prog.order:
        check_assigned(prog, prog.funcs[name])
    lean_funcs = []
    for name in prog.order:
        f = prog.funcs[name]
        ctx = FnCtx(prog, f)
        body = [c for c in f.node["inner"] if c.get("kind") == "CompoundStmt"][0]
        sts = Stmts(ctx)
        code = sts.stmt(body)
        if sts.gj is not None:
            code = f"(.block [(.decl {sts.gj} {lit_int(-1)}), {code}])"
        if f.ret == ("void",) and f.copies_out():
            # The end of a void function with out-parameters: `return;`.
            code = f"(.block [{code}, {out_return(ctx, None)}])"
        elif f.ret != ("void",):
            # Reaching the end of a non-void function: -Werror=return-type
            # rejects every program where clang sees it is possible; what is
            # left is unreachable, and undefined if reached.
            code = f"(.block [{code}, .fallOffEnd])"
        params = "[" + ", ".join(str(i) for i in range(f.nparams())) + "]"
        lname = name + "$g" if f.gparams else name
        lean_funcs.append(f"  {{ name := {lean_module.lean_str(lname)}, params := {params},\n    body := {code} }}")
    # A case function using mutable globals: an entry `f` calling `f$g`
    # with the globals' initial values (each case runs in a fresh process).
    for name in case_funcs(prog):
        f = prog.funcs[name]
        if not f.gparams:
            continue
        args = [f"(.var {i})" for i in range(len(f.params))] + \
            [f"(.lit {prog.mglobals[g][2]})" for g in f.gparams]
        call = f"(.call {lean_module.lean_str(name + '$g')} [{', '.join(args)}])"
        if f.copies_out():
            call = f"(.field {call} 0)"
        body = f"(.eval {call})" if f.ret == ("void",) else f"(.ret (some {call}))"
        params = "[" + ", ".join(str(i) for i in range(len(f.params))) + "]"
        lean_funcs.append(f"  {{ name := {lean_module.lean_str(name)}, params := {params},\n    body := {body} }}")
    check_calls(prog)
    sigs = {"macros": macros,
            "structs": {k: [[fn, t] for fn, t in v] for k, v in case_structs(prog).items()},
            "funcs": {name: {"params": [t for _, _, t in prog.funcs[name].params], "ret": prog.funcs[name].ret}
                      for name in case_funcs(prog)}}
    if module is None:
        return "", sigs
    # The library table: `CLib.libF64` (`C.Lib.F64`, over FloatLib) only for a program
    # that calls a `c::f64::` entry, else `CLib.lib`, whose constants reach no FloatLib
    # or Mathlib (`C.Lib.Std`), so that a statement about the program does not either.
    uses_f64 = any('.lib "c::f64::' in c for c in lean_funcs)
    imports = "C.Semantics.Run\nimport C.Lib.F64" if uses_f64 else "C.Semantics.Run"
    lib_def = "CLib.libF64" if uses_f64 else "CLib.lib"
    out = lean_module.render(module, os.path.basename(src), "c2lhl.py", lean_funcs,
                             imports=imports, opens="Cxx C")
    tail = f"end {module}"
    assert out.endswith(tail)
    structs = "[" + ", ".join(f"({lean_module.lean_str(k)}, [{', '.join(lean_cty(t) for _, t in v)}])"
                              for k, v in case_structs(prog).items()) + "]"
    fsigs = "[" + ", ".join(f"({lean_module.lean_str(nm)}, ([{', '.join(lean_cty(t) for _, _, t in f.params)}], "
                            f"{lean_cty(f.ret)}))" for nm, f in ((nm, prog.funcs[nm]) for nm in case_funcs(prog))) + "]"
    extra = (f"/-- The structs (field types in order) and the signatures, for `C.runCase`. -/\n"
             f"def structs : List (String × List CTy) := {structs}\n"
             f"def sigs : List (String × List CTy × CTy) := {fsigs}\n"
             f"/-- The library table the program runs with. -/\n"
             f"def lib : Lib := {lib_def}\n")
    out = out[: -len(tail)] + extra + tail
    # Deeply nested expressions elaborate within this recursion depth.
    gdefs = "".join(f"/-- `static const {g[0]}`. -/\ndef {g[2]} : Val := {g[3]}\n"
                    for g in prog.globals.values())
    gdefs += "".join(f"/-- The initial value of the global `{g[0]}`. -/\ndef {g[2]} : Val := {g[3]}\n"
                     for g in prog.mglobals.values())
    # The program's own declarations with names C17 7.1.3 reserves (`check_name`).
    rnote = "".join(f"-- reserved identifier (C17 7.1.3), declared by the program: {w} {nm}\n"
                    for nm, w in OWN_RESERVED.items())
    out = out.replace(f"open Cxx C\n", "open Cxx C\n" + rnote + "set_option maxRecDepth 100000\n" + gdefs, 1)
    return out, sigs


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--module")
    ap.add_argument("--sigs", action="store_true")
    ap.add_argument("--byte-order", choices=["little", "big"], default="little",
                    help="big: unions in big-endian order, for a big-endian target (README \"Byte order\")")
    a = ap.parse_args()
    global BE_SUFFIX
    BE_SUFFIX = "BE" if a.byte_order == "big" else ""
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
