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

"""Cpp's plug-in for `tools/langdriver.py`, `tools/langmutate.py` and
`lang_gates` in `ci/check.sh` (interface: `tools/README.md`, "Language plug-ins").

The oracle is the pinned clang++ (`Languages/Cpp/oracle.toml`,
`Frontend/toolchain.py`). Per program: one translation unit made of the
program, then `#undef` of each of its macros (from `cpp2lhl.py --sigs`), then
the generated harness (`#include <cstdio>`, `<cstdlib>`, `<cstdint>`,
`<cstring>` and functions named `lhl_*`). The harness's `main` runs case `argv[1]` by calling its `noinline` function
`lhl_case<i>`, which builds the arguments as C++ initializers at the parameter
types, calls the function's qualified C++ name (`sig["qname"]`, so a mangled
overload key such as `combine(i32,i32)` resolves to the intended overload), and
prints `OK <value>` to stdout. Because `tools/langdriver.py` matches `// lhl-case:`
function names with `[\w.]+`, conformance files test overloaded or namespaced
functions through a plain top-level wrapper function.

Three builds (oracle.toml `modes`): O0, O2, and san (sanitized -O0). A
sanitizer report of undefined behaviour in `san` decides `EXC ub [O0=..|O2=..|san=EXC ub]`;
`split_outcome` compares `EXC ub` against Lean and keeps the builds' outcomes as
a note. Otherwise all three builds must agree, else `MODES ...`. The Lean side
runs `Cpp.runCase` on the translation and renders it with `tools/Harness/Cpp.lean`.
"""

from __future__ import annotations

import json
import os
import re
import resource
import signal
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CPP_DIR = os.path.dirname(os.path.dirname(HERE))
REPO = os.path.dirname(os.path.dirname(CPP_DIR))
sys.path.insert(0, os.path.join(REPO, "tools"))
sys.path.insert(0, os.path.join(CPP_DIR, "Frontend"))
import results  # noqa: E402
import toolchain  # noqa: E402

PIN = toolchain.PIN
FUEL = 1_000_000

KIND_CTYPE = {
    "i8": "std::int8_t", "u8": "std::uint8_t",
    "i16": "std::int16_t", "u16": "std::uint16_t",
    "i32": "std::int32_t", "u32": "std::uint32_t",
    "i64": "std::int64_t", "u64": "std::uint64_t",
}
KIND_BITS = {"i8": 8, "u8": 8, "i16": 16, "u16": 16, "i32": 32, "u32": 32, "i64": 64, "u64": 64}


def kind_range(k: str) -> tuple[int, int]:
    b = KIND_BITS[k]
    return (-2 ** (b - 1), 2 ** (b - 1) - 1) if k[0] == "i" else (0, 2 ** b - 1)


COMMENT = "//"
EXT = ".cpp"
ORACLE_NAME = "clang++"
FRONTEND = "Languages/Cpp/Frontend/cpp2lhl.py"   # relative to the repository

BUILD_TARGETS = ["Cpp.Semantics.Run", "Harness.Cpp"]
COPY = ["Core", "Proofs", "Languages", "tools", "lakefile.toml", "lake-manifest.json",
        "lean-toolchain", "Core.lean", "Proofs.lean"]
MUTANT_LEAN_TIMEOUT = 60

UNIT_TARGETS = ["CppTests", "Harness.Cpp"]
GEN_DEV: list[tuple[int, int]] = []

FRONTEND_FILES = ("cpp2lhl.py", "kinds.py", "toolchain.py")


def oracle_identity() -> list[object]:
    return [*toolchain.identity(), results.file_hash(os.path.abspath(__file__)),
            *(results.file_hash(os.path.join(CPP_DIR, "Frontend", f)) for f in FRONTEND_FILES),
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
    fe = os.path.join(CPP_DIR, "Frontend", "cpp2lhl.py")
    t = subprocess.run([sys.executable, fe, "--src", path, "--sigs"], capture_output=True, text=True)
    if t.returncode != 0:
        raise RuntimeError(f"cpp2lhl --sigs failed (exit {t.returncode}): {t.stderr.strip()[-500:]}")
    return json.loads(t.stdout)


# --- case arguments ------------------------------------------------------------------


def check_arg(v: object, t: list, structs: dict, enums: dict | None = None) -> None:
    """`v` fits type `t`; an enum type (`["int", kind, name]`) holds exactly the
    values `lo..hi` of `enums[name]` (cpp2lhl.py `enum_decl`); one missing from
    `enums` is an error, never its underlying kind's range."""
    k = t[0]
    if k == "int":
        if len(t) > 2 and t[2] not in (enums or {}):
            raise ValueError(f"enum type {t[2]!r} of a case argument is not in the signatures' enum table")
        lo, hi = enums[t[2]] if len(t) > 2 else kind_range(t[1])  # type: ignore[index]
        if isinstance(v, bool) or not isinstance(v, int) or not lo <= v <= hi:
            raise ValueError(f"case argument {v!r} is not a {t[2] if len(t) > 2 else KIND_CTYPE[t[1]]}")
    elif k == "bool":
        if not isinstance(v, bool):
            raise ValueError(f"case argument {v!r} is not a bool")
    elif k == "array":
        if not isinstance(v, list) or len(v) > t[2]:
            raise ValueError(f"case argument {v!r} does not fit {t}")
        for x in v:
            check_arg(x, t[1], structs, enums)
    elif k == "struct":
        fields = structs[t[1]]
        if not isinstance(v, list) or len(v) != len(fields):
            raise ValueError(f"case argument {v!r} does not fit struct {t[1]}")
        for x, (_, ft) in zip(v, fields):
            check_arg(x, ft, structs, enums)
    else:
        raise ValueError(f"parameter type {t}")


def int_expr(v: int, ctype: str) -> str:
    if -2 ** 63 < v < 2 ** 63:
        return f"static_cast<{ctype}>({v}LL)"
    if v == -2 ** 63:
        return f"static_cast<{ctype}>(-9223372036854775807LL - 1)"
    return f"static_cast<{ctype}>({v}ULL)"


def cpp_init(v: object, t: list, structs: dict) -> str:
    if t[0] == "int":
        return int_expr(v, t[2] if len(t) > 2 else KIND_CTYPE[t[1]])  # type: ignore[arg-type]
    if t[0] == "bool":
        return "true" if v else "false"
    if not v:
        return "{}"
    fts = [t[1]] * len(v) if t[0] == "array" else [ft for _, ft in structs[t[1]]]  # type: ignore[arg-type]
    return "{" + ", ".join(cpp_init(x, ft, structs) for x, ft in zip(v, fts)) + "}"  # type: ignore[arg-type]


def cpp_decl(t: list, name: str) -> str:
    if t[0] == "array":
        return f"{cpp_decl(t[1], name)}[{t[2]}]"
    if t[0] == "int":
        return f"{t[2] if len(t) > 2 else KIND_CTYPE[t[1]]} {name}"
    if t[0] == "bool":
        return f"bool {name}"
    if t[0] == "void":
        return f"void {name}"
    if t[0] == "struct":
        return f"{t[1]} {name}"
    raise ValueError(t)


def printer(t: list, expr: str, structs: dict, depth: int = 0) -> list[str]:
    if t[0] == "int":
        return [f'std::printf("%lld", static_cast<long long>({expr}));' if t[1][0] == "i"
                else f'std::printf("%llu", static_cast<unsigned long long>({expr}));']
    if t[0] == "bool":
        return [f'std::fputs({expr} ? "True" : "False", stdout);']
    if t[0] == "array":
        i = f"lhl_i{depth}"
        body = printer(t[1], f"{expr}[{i}]", structs, depth + 1)
        return ["std::putchar('[');", f"for (int {i} = 0; {i} < {t[2]}; {i}++) {{",
                f"  if ({i}) std::putchar(',');", *("  " + b for b in body), "}", "std::putchar(']');"]
    out = ["std::putchar('(');"]
    for j, (f, ft) in enumerate(structs[t[1]]):
        if j:
            out.append("std::putchar(',');")
        out += printer(ft, f"{expr}.{f}", structs, depth)
    return out + ["std::putchar(')');"]


def anonymous_enum(t: list, structs: dict) -> bool:
    """`t` is or holds an anonymous enum type (cpp2lhl.py `enum_decl` names it
    `$enumN`), which has no C++ name for the harness to declare or convert to."""
    if t[0] == "int":
        return len(t) > 2 and t[2].startswith("$")
    if t[0] == "array":
        return anonymous_enum(t[1], structs)
    if t[0] == "struct":
        return any(anonymous_enum(ft, structs) for _, ft in structs[t[1]])
    return False


def harness(text: str, sigs: dict, cases: list) -> str:
    structs = sigs["structs"]
    out = [text, "", "/* Generated by Languages/Cpp/Conformance/oracle/hooks.py. */"]
    out += [f"#undef {m}" for m in sigs["macros"]]
    out += ["#include <cstdio>", "#include <cstdlib>", "#include <cstdint>", "#include <cstring>", ""]
    for i, (f, args) in enumerate(cases):
        sig = sigs["funcs"].get(f)
        if sig is None:
            overloads = [k for k, v in sigs["funcs"].items() if v.get("qname") == f]
            if overloads:
                raise ValueError(f"case function {f!r} is overloaded (use a non-overloaded wrapper "
                                 f"or a mangled key: {', '.join(overloads)})")
            raise ValueError(f"case function {f!r} is not a function of the program")
        if sig.get("has_mut_refs"):
            raise ValueError(f"case function {f!r} has a non-const reference parameter")
        if len(args) != len(sig["params"]):
            raise ValueError(f"case {f}{args}: {len(sig['params'])} parameters")
        if any(anonymous_enum(t, structs) for t in sig["params"]) or (sig["ret"][0] == "int" and anonymous_enum(sig["ret"], structs)):
            raise ValueError(f"case function {f!r} has a parameter or result of an anonymous enum type "
                             "(no C++ name for the harness; use a wrapper)")
        out.append(f"static __attribute__((noinline)) void lhl_case{i}() {{")
        names = []
        for j, (a, t) in enumerate(zip(args, sig["params"])):
            check_arg(a, t, structs, sigs.get("enums", {}))
            out.append(f"  {cpp_decl(t, f'lhl_a{j}')} = {cpp_init(a, t, structs)};")
            names.append(f"lhl_a{j}")
        callee = sig.get("qname", f)
        call = f"{callee}({', '.join(names)})"
        if sig["ret"][0] == "void":
            out += [f"  {call};", '  std::fputs("OK None", stdout);']
        else:
            out += [f"  {cpp_decl(sig['ret'], 'lhl_r')} = {call};", '  std::fputs("OK ", stdout);']
            out += ["  " + p for p in printer(sig["ret"], "lhl_r", structs)]
        out += ["  std::putchar('\\n');", "}", ""]
    out += ["int main(int lhl_argc, char **lhl_argv) {",
            "  if (lhl_argc != 2) return 2;",
            "  int lhl_case = std::atoi(lhl_argv[1]);"]
    out += [f"  if (lhl_case == {i}) {{ lhl_case{i}(); return 0; }}" for i in range(len(cases))]
    out += ["  return 2;", "}", ""]
    return "\n".join(out)


ASAN_UB = {"stack-buffer-overflow", "stack-buffer-underflow", "stack-use-after-scope",
           "dynamic-stack-buffer-overflow"}


class HarnessError(RuntimeError):
    pass


def classify_reports(texts: list[str]) -> str | None:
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
    with tempfile.TemporaryDirectory(prefix="lhl-cpp-") as d:
        src = os.path.join(d, "prog.cpp")
        open(src, "w").write(harness(text, sigs, cases))
        outs = {}
        for mode in PIN["modes"]:
            exe = os.path.join(d, f"prog-{mode}")
            r = toolchain.build(mode, [src], exe)
            if r.returncode != 0:
                raise RuntimeError(f"clang++ ({mode}) failed on the harnessed program: {r.stderr[-3000:]}")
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
    if per["san"] == "EXC ub":
        return f"EXC ub [{modes_text(per)}]"
    if len(set(per.values())) == 1:
        return per["san"]
    return "MODES " + modes_text(per)


def split_outcome(line: str) -> tuple[str, str | None]:
    m = re.fullmatch(r"(EXC ub) \[(O0=.*)\]", line)
    return (m.group(1), m.group(2)) if m else (line, None)


def lean_arg(v: object) -> str:
    if isinstance(v, bool):
        return f"(.bool {'true' if v else 'false'})"
    if isinstance(v, int):
        return f"(.int ({v}))"
    return "(.list [" + ", ".join(lean_arg(x) for x in v) + "])"  # type: ignore[union-attr]


def lean_prepare(translation: str) -> str:
    return (translation.replace("import Cpp.Semantics.Run", "import Cpp.Semantics.Run\nimport Harness.Cpp", 1)
            + "\nset_option maxRecDepth 100000")


def lean_case(func: str, args: list) -> str:
    a = ", ".join(lean_arg(x) for x in args)
    return (f"#eval IO.println (Harness.Cpp.outcome (Cpp.runCase T.program T.structs T.sigs {FUEL} "
            f"{json.dumps(func)} [{a}]))")


def undecided(oracle: str, lean: str) -> bool:
    return lean == "FUEL" and oracle == "TIMEOUT"


def smoke_case() -> tuple[str, list, str]:
    return ("int f(int a) {\n  return a - 1;\n}\n", [("f", [-2147483647])], "OK -2147483648")


def oracle_description() -> str:
    toolchain.check()
    return f"{toolchain.version_line()}, {' '.join(toolchain.lang_flags())}"
