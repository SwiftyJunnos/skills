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

"""C's plug-in for `tools/langdriver.py`, `tools/langmutate.py` and `lang_gates`
in `ci/check.sh` (interface: `tools/README.md`, "Language plug-ins").

The oracle is the pinned clang (`Languages/C/oracle.toml`, `Frontend/toolchain.py`).
Per program: one translation unit made of the program, then `#undef` of each of
its macros (the frontend's own list, `--sigs`), then the generated harness (`#include <stdio.h>`, `<stdlib.h>`,
`<string.h>` and functions named `lhl_*`: the frontend rejects that prefix,
`main`, and every name the standard headers declare, so the program can neither
shadow nor redefine what the harness uses). The harness's `main` runs case
`argv[1]` by calling its function `lhl_case<i>` (`noinline`: one case's
arguments and result on the stack, whatever the number of cases), which builds
the arguments as C initializers at the parameter types (read from the program
by `c2lhl.py --sigs`), calls the function, and prints
`OK <value>` (integers decimal, `_Bool` `True`/`False`, struct `(f1,f2)`, array
`[a,b]`, `void` `None`) to stdout.

Three builds (oracle.toml `modes`): O0, O2, and san (sanitized -O0). Each case
runs once per build, in its own process, with exactly the pin's `env`, an
`RLIMIT_STACK` of `stack_bytes` and a timeout; the sanitizers write their
reports to files in a directory the harness creates (`log_path`), never to the
program's stderr. A run's outcome: a sanitizer report of undefined behaviour (a UBSan
`runtime error`, an ASan stack-buffer access, `ASAN_UB`) is `EXC ub`, any other
report (stack-overflow, SEGV, out of memory) a harness error; death by
SIGABRT (`abort()`) is `EXC abort`; exit 0 with one `OK` line is that line; a
timeout is `TIMEOUT`; anything else is `CRASH <how>`. The case's outcome: an
error (`HarnessError`, the driver's `error` row, naming every build's outcome)
if any build had a harness error; else `EXC ub [O0=<a>|O2=<b>|san=EXC ub]` if the
sanitized run reported undefined behaviour (positive evidence decides: O0 and
O2 may then do anything, and do differ, e.g. `handwritten/ints.c` `quot`: O0
SIGFPE, O2 a value; their outcomes are shown in the note, never compared:
`split_outcome` makes the driver compare `EXC ub` and keep the note in the
verdict row); else the common outcome if all three builds agree; else
`MODES O0=<a>|O2=<b>|san=<c>`, which no Lean outcome equals (a surfaced
divergence, never a discard). The Lean side runs `C.runCase` on the
translation and renders it with `tools/Harness/C.lean`.
"""

from __future__ import annotations

import json
import os
import resource
import shutil
import signal
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
C_DIR = os.path.dirname(os.path.dirname(HERE))
REPO = os.path.dirname(os.path.dirname(C_DIR))
sys.path.insert(0, os.path.join(REPO, "tools"))
sys.path.insert(0, os.path.join(C_DIR, "Frontend"))
import results  # noqa: E402
import toolchain  # noqa: E402

PIN = toolchain.PIN
# The interpreter's fuel (Core/Interp.lean): it bounds the nesting depth of the
# evaluation, and each iteration of a running loop nests one level, so one loop
# runs at most about this many iterations (README, "Limits"); an endless loop
# spends it in about a minute (measured: 100 000 iterations in 7.7 s).
FUEL = 1_000_000
INT_MIN, INT_MAX = -2 ** 31, 2 ** 31 - 1
# The integer types other than `int` (`c2lhl.py` type ("integer", kind)): the C
# type the harness declares for each core kind, and its width.
KIND_CTYPE = {"i8": "signed char", "u8": "unsigned char", "i16": "short", "u16": "unsigned short",
              "u32": "unsigned int", "i64": "long long", "u64": "unsigned long long",
              "i128": "__int128", "u128": "unsigned __int128"}
KIND_BITS = {"i8": 8, "u8": 8, "i16": 16, "u16": 16, "u32": 32, "i64": 64, "u64": 64, "i128": 128,
             "u128": 128}


def kind_range(k: str) -> tuple[int, int]:
    b = KIND_BITS[k]
    return (-2 ** (b - 1), 2 ** (b - 1) - 1) if k[0] == "i" else (0, 2 ** b - 1)

COMMENT = "//"
EXT = ".c"
ORACLE_NAME = "clang"
FRONTEND = "Languages/C/Frontend/c2lhl.py"   # relative to the repository

BUILD_TARGETS = ["C.Semantics.Run", "C.Lib.F64", "Harness.C"]
COPY = ["Core", "Proofs", "Languages", "tools", "lakefile.toml", "lake-manifest.json",
        "lean-toolchain", "Core.lean", "Proofs.lean"]
MUTANT_LEAN_TIMEOUT = 60

UNIT_TARGETS = ["CTests", "Harness.C"]
GEN_DEV: list[tuple[int, int]] = []   # no generator yet (README, Gaps)

FRONTEND_FILES = ("c2lhl.py", "kinds.py", "toolchain.py")


def oracle_identity() -> list[object]:
    """The compiler as it reports itself, its pin and environment, this file, and
    the frontend files that read the signatures (`--sigs`)."""
    return [*toolchain.identity(), results.file_hash(os.path.abspath(__file__)),
            *(results.file_hash(os.path.join(C_DIR, "Frontend", f)) for f in FRONTEND_FILES),
            sorted(PIN["env"].items())]


def frontend_identity(frontend: str) -> list[object]:
    fdir = os.path.dirname(os.path.realpath(frontend))
    return [*(results.file_hash(os.path.join(fdir, f)) for f in FRONTEND_FILES),
            results.file_hash(os.path.join(fdir, "..", "oracle.toml")), toolchain.version_line()]


def translate(path: str, frontend: str) -> dict:
    t = subprocess.run([sys.executable, frontend, "--src", path, "--module", "T"],
                       capture_output=True, text=True)
    return {"rc": t.returncode, "stdout": t.stdout, "stderr": t.stderr}


def signatures(path: str) -> dict:
    fe = os.path.join(C_DIR, "Frontend", "c2lhl.py")
    t = subprocess.run([sys.executable, fe, "--src", path, "--sigs"], capture_output=True, text=True)
    if t.returncode != 0:
        raise RuntimeError(f"c2lhl --sigs failed (exit {t.returncode}): {t.stderr.strip()[-500:]}")
    return json.loads(t.stdout)


# --- case arguments ------------------------------------------------------------------


def check_arg(v: object, t: list, structs: dict) -> None:
    """A case argument fits its parameter type (else the case is malformed: an
    `error` on both sides, never an outcome)."""
    k = t[0]
    if k == "int":
        if isinstance(v, bool) or not isinstance(v, int) or not INT_MIN <= v <= INT_MAX:
            raise ValueError(f"case argument {v!r} is not an int")
    elif k == "integer":
        lo, hi = kind_range(t[1])
        if isinstance(v, bool) or not isinstance(v, int) or not lo <= v <= hi:
            raise ValueError(f"case argument {v!r} is not a {KIND_CTYPE[t[1]]}")
    elif k == "bool":
        if not isinstance(v, bool):
            raise ValueError(f"case argument {v!r} is not a _Bool")
    elif k == "array":
        if not isinstance(v, list) or len(v) > t[2]:
            raise ValueError(f"case argument {v!r} does not fit {t}")
        for x in v:
            check_arg(x, t[1], structs)
    elif k == "struct":
        fields = structs[t[1]]
        if not isinstance(v, list) or len(v) != len(fields):
            raise ValueError(f"case argument {v!r} does not fit struct {t[1]}")
        for x, (_, ft) in zip(v, fields):
            check_arg(x, ft, structs)
    else:
        raise ValueError(f"parameter type {t}")


def c_init(v: object, t: list, structs: dict) -> str:
    """A C initializer of type `t` denoting `v` (INT_MIN written as an expression:
    `-2147483648` would be a long)."""
    if t[0] == "int":
        return f"({v})" if v != INT_MIN else "(-2147483647 - 1)"
    if t[0] == "integer":
        return int_expr(v, KIND_CTYPE[t[1]])
    if t[0] == "bool":
        return "1" if v else "0"
    if not v:
        return "{0}"
    fts = [t[1]] * len(v) if t[0] == "array" else [ft for _, ft in structs[t[1]]]
    return "{" + ", ".join(c_init(x, ft, structs) for x, ft in zip(v, fts)) + "}"


def int_expr(v: int, ctype: str) -> str:
    """An expression of type `ctype` denoting `v` (C has no literal of a
    128-bit type and no negative literals: the value is built from 64-bit
    halves of its two's-complement representation and converted, which the
    pinned clang does modulo 2^128)."""
    if -2 ** 63 < v < 2 ** 63:
        return f"(({ctype})({v}LL))"
    if v == -2 ** 63:
        return f"(({ctype})(-9223372036854775807LL - 1))"
    if 0 <= v < 2 ** 64:
        return f"(({ctype}){v}ULL)"
    u = v % 2 ** 128
    return f"(({ctype})(((unsigned __int128){u >> 64}ULL << 64) | {u & (2 ** 64 - 1)}ULL))"


def c_decl(t: list, name: str) -> str:
    if t[0] == "array":
        return f"{c_decl(t[1], name)}[{t[2]}]"
    if t[0] == "integer":
        return f"{KIND_CTYPE[t[1]]} {name}"
    return {"int": "int ", "bool": "_Bool ", "void": "void "}.get(t[0], f"struct {t[1]} " if t[0] == "struct" else "") + name


def printer(t: list, expr: str, structs: dict, depth: int = 0) -> list[str]:
    """C statements printing the value of lvalue `expr` of type `t`."""
    if t[0] == "int":
        return [f'printf("%d", {expr});']
    if t[0] == "integer" and KIND_BITS[t[1]] == 128:
        return [f"lhl_p{t[1]}({expr});"]
    if t[0] == "integer":
        return [f'printf("%lld", (long long){expr});' if t[1][0] == "i"
                else f'printf("%llu", (unsigned long long){expr});']
    if t[0] == "bool":
        return [f'fputs({expr} ? "True" : "False", stdout);']
    if t[0] == "array":
        i = f"lhl_i{depth}"
        body = printer(t[1], f"{expr}[{i}]", structs, depth + 1)
        return ['putchar(\'[\');', f"for (int {i} = 0; {i} < {t[2]}; {i}++) {{",
                f"  if ({i}) putchar(\',\');", *("  " + b for b in body), "}", 'putchar(\']\');']
    out = ['putchar(\'(\');']
    for j, (f, ft) in enumerate(structs[t[1]]):
        if j:
            out.append("putchar(\',\');")
        out += printer(ft, f"{expr}.{f}", structs, depth)
    return out + ['putchar(\')\');']


def harness(text: str, sigs: dict, cases: list) -> str:
    """The program, its macros undefined, then the harness. The macros are the
    frontend's own list (`c2lhl.py` `raw_gate`, passed on by `--sigs`), never
    a second parse of the text. Each case is its own `noinline` function
    `lhl_case<i>` holding that case's arguments and result, so the stack the
    harness uses is one case's, whatever the number of cases (README, "Limits")."""
    structs = sigs["structs"]
    out = [text, "", "/* Generated by Languages/C/Conformance/oracle/hooks.py. */"]
    out += [f"#undef {m}" for m in sigs["macros"]]
    out += ["#include <stdio.h>", "#include <stdlib.h>", "#include <string.h>", ""]
    # Decimal printers of the 128-bit types (printf has none).
    out += ["static void lhl_pu128(unsigned __int128 lhl_v) {",
            "  char lhl_b[40]; int lhl_n = 0;",
            "  do { lhl_b[lhl_n++] = (char)('0' + (int)(lhl_v % 10)); lhl_v /= 10; } while (lhl_v);",
            "  while (lhl_n) putchar(lhl_b[--lhl_n]);",
            "}",
            "static void lhl_pi128(__int128 lhl_v) {",
            "  if (lhl_v < 0) { putchar('-'); lhl_pu128(-(unsigned __int128)lhl_v); } else lhl_pu128((unsigned __int128)lhl_v);",
            "}", ""]
    for i, (f, args) in enumerate(cases):
        sig = sigs["funcs"].get(f)
        if sig is None:
            raise ValueError(f"case function {f!r} is not a function of the program")
        if len(args) != len(sig["params"]):
            raise ValueError(f"case {f}{args}: {len(sig['params'])} parameters")
        out.append(f"static __attribute__((noinline)) void lhl_case{i}(void) {{")
        names = []
        for j, (a, t) in enumerate(zip(args, sig["params"])):
            check_arg(a, t, structs)
            out.append(f"  {c_decl(t, f'lhl_a{j}')} = {c_init(a, t, structs)};")
            names.append(f"lhl_a{j}")
        call = f"{f}({', '.join(names)})"
        if sig["ret"][0] == "void":
            out += [f"  {call};", '  fputs("OK None", stdout);']
        else:
            out += [f"  {c_decl(sig['ret'], 'lhl_r')} = {call};", '  fputs("OK ", stdout);']
            out += ["  " + p for p in printer(sig["ret"], "lhl_r", structs)]
        out += ["  putchar('\\n');", "}", ""]
    out += ["int main(int lhl_argc, char **lhl_argv) {",
            "  if (lhl_argc != 2) return 2;",
            "  int lhl_case = atoi(lhl_argv[1]);"]
    out += [f"  if (lhl_case == {i}) {{ lhl_case{i}(); return 0; }}" for i in range(len(cases))]
    out += ["  return 2;", "}", ""]
    return "\n".join(out)


# The AddressSanitizer reports that are positive evidence of undefined behaviour
# in a pointer-free program: an access outside an object of the stack. Anything
# else it reports (stack-overflow, SEGV, out of memory, ...) is a failure of
# the harness's resources or an unexplained crash: a harness error (an `error`
# row of the driver), never an outcome.
ASAN_UB = {"stack-buffer-overflow", "stack-buffer-underflow", "stack-use-after-scope",
           "dynamic-stack-buffer-overflow"}


class HarnessError(RuntimeError):
    pass


def classify_reports(texts: list[str]) -> str | None:
    """`EXC ub` for sanitizer reports that show undefined behaviour, None for
    no report; a HarnessError for any other report."""
    import re
    if not texts:
        return None
    for t in texts:
        if re.search(r"^\S*: runtime error: ", t, re.M):
            continue
        m = re.search(r"ERROR: AddressSanitizer: ([\w-]+)", t)
        if m and m.group(1) in ASAN_UB:
            continue
        raise HarnessError("sanitizer report that is not undefined behaviour "
                           f"(a harness or resource failure): {t.strip()[:600]}")
    return "EXC ub"


def limits() -> None:
    st = PIN["stack_bytes"]
    resource.setrlimit(resource.RLIMIT_STACK, (st, st))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def run_one(exe: str, i: int, d: str, mode: str) -> str:
    logs = tempfile.mkdtemp(prefix=f"san-{mode}-{i}-", dir=d)
    env = dict(PIN["env"])
    env["ASAN_OPTIONS"] += f":log_path={logs}/asan"
    env["UBSAN_OPTIONS"] += f":log_path={logs}/ubsan"
    try:
        # Not UTF-8 decoding strictly: a build whose case is undefined may print
        # anything (O2 printing a 128-bit value the optimiser left undefined).
        p = subprocess.run([exe, str(i)], capture_output=True, text=True, errors="replace",
                           timeout=PIN["timeout_seconds"], env=env, cwd=d, preexec_fn=limits)
    except subprocess.TimeoutExpired:
        return "TIMEOUT"
    reports = [open(os.path.join(logs, f), errors="replace").read() for f in sorted(os.listdir(logs))
               if os.path.getsize(os.path.join(logs, f)) > 0]
    if classify_reports(reports):
        return "EXC ub"
    lines = p.stdout.splitlines()
    if p.returncode == -signal.SIGABRT and not p.stdout:
        return "EXC abort"
    if p.returncode == 0 and len(lines) == 1 and lines[0].startswith("OK "):
        return lines[0]
    if p.returncode < 0:
        return f"CRASH {signal.Signals(-p.returncode).name}"
    return f"CRASH exit {p.returncode}"


def run_oracle(path: str, cases: list) -> list[str] | None:
    toolchain.check()
    sigs = signatures(path)
    text = open(path, newline="").read()
    with tempfile.TemporaryDirectory(prefix="lhl-c-") as d:
        src = os.path.join(d, "prog.c")
        open(src, "w").write(harness(text, sigs, cases))
        outs = {}
        for mode in PIN["modes"]:
            exe = os.path.join(d, f"prog-{mode}")
            r = toolchain.build(mode, [src], exe)
            if r.returncode != 0:
                raise RuntimeError(f"clang ({mode}) failed on the harnessed program: {r.stderr[-3000:]}")
            outs[mode] = []
            for i in range(len(cases)):
                try:
                    outs[mode].append(run_one(exe, i, d, mode))
                except HarnessError as e:
                    outs[mode].append(e)
    res = []
    for i in range(len(cases)):
        per = {m: outs[m][i] for m in outs}
        bad = [o for o in per.values() if not isinstance(o, str)]
        if bad:
            raise HarnessError(f"case {i} {cases[i]}: {modes_text(per)}: {bad[0]}")
        res.append(case_outcome(per))
    return res


def modes_text(per: dict) -> str:
    return "|".join(f"{m}={o if isinstance(o, str) else 'HARNESS-ERROR'}" for m, o in per.items())


def case_outcome(per: dict[str, str]) -> str:
    """One case's outcome line from its builds' outcomes (no harness errors).
    Undefined behaviour reported by the sanitized build decides: `EXC ub`, with
    every build's outcome appended as a note, `EXC ub [O0=..|O2=..|san=EXC ub]`
    (the O0/O2 outcomes of a UB case are undefined: shown, never compared;
    `split_outcome`). Else all builds agree, or the line is `MODES ...`, which
    no Lean outcome equals."""
    if per["san"] == "EXC ub":
        return f"EXC ub [{modes_text(per)}]"
    if len(set(per.values())) == 1:
        return per["san"]
    return "MODES " + modes_text(per)


def split_outcome(line: str) -> tuple[str, str | None]:
    """The part of an oracle line the driver compares, and the note it keeps in
    the verdict row: `EXC ub [<modes>]` is compared as `EXC ub`, its builds'
    outcomes kept as the note; every other line is compared whole."""
    import re
    m = re.fullmatch(r"(EXC ub) \[(O0=.*)\]", line)
    return (m.group(1), m.group(2)) if m else (line, None)


def lean_arg(v: object) -> str:
    if isinstance(v, bool):
        return f"(.bool {'true' if v else 'false'})"
    if isinstance(v, int):
        return f"(.int ({v}))"
    return "(.list [" + ", ".join(lean_arg(x) for x in v) + "])"  # type: ignore[union-attr]


def lean_prepare(translation: str) -> str:
    # The translation's `set_option maxRecDepth` ends with its `namespace T`; the
    # case `#eval`s come after it, and a full argument of an admitted type (e.g.
    # 1024 structs of 16 ints, `handwritten/bounds_args.c`) needs the raised depth.
    return translation.replace("import C.Semantics.Run", "import C.Semantics.Run\nimport Harness.C", 1) + \
        "\nset_option maxRecDepth 100000"


def lean_case(func: str, args: list) -> str:
    a = ", ".join(lean_arg(x) for x in args)
    return (f"#eval IO.println (Harness.C.outcome (C.runCase T.program T.structs T.sigs {FUEL} "
            f"{json.dumps(func)} [{a}] T.lib))")


def undecided(oracle: str, lean: str) -> bool:
    """Lean `FUEL` against an oracle `TIMEOUT` (neither side decided)."""
    return lean == "FUEL" and oracle == "TIMEOUT"


def smoke_case() -> tuple[str, list, str]:
    return ("int f(int a) {\n  return a - 1;\n}\n", [("f", [-2147483647])], "OK -2147483648")


def oracle_description() -> str:
    toolchain.check()
    return f"{toolchain.version_line()}, {' '.join(toolchain.lang_flags())}"
