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

"""Turn one compile_commands.json entry into the oracle pin (called by cdb-oracle-pin.sh, and
by any build-system-specific pin script that produces a compilation database).

    oracle_pin.py ENTRY_JSON OUT_DIR LABEL MODE

  ENTRY_JSON  one entry of a JSON Compilation Database (CMake, Bear, a build system's export)
  LABEL       what was pinned, in the build's own terms (a target, a source path); recorded only
  MODE        the build mode or configuration production ships (e.g. Release); recorded only
  $CODE_PROOF_CXX_LANG  the folder under semantics/Languages/ of a C++ source's rules (default
              Cpp; cdb-oracle-pin.sh sets it from scripts/cxx-lang.sh; the older name
              $ANTONY_CXX_LANG is read when it is unset)

Writes OUT_DIR/{oracle.overlay.toml, oracle-modes.sh}. Build-system neutral: it reads only the
entry's `directory`, `file` and `arguments` or `command`.

Rules, each fixing a way a hand-rolled parser goes wrong:
- `arguments` is used verbatim; a `command` string is split with shell rules (shlex), as the
  JSON Compilation Database format specifies.
- Response files (@file, relative to `directory`) are expanded recursively with GCC/Clang
  quoting rules (shlex), so quoted defines and paths survive.
- A launcher (env, ccache, distcc, sccache, a wrapper script) is not the compiler: the first
  argument that looks like a C/C++ compiler is. The launcher is recorded too.
- Every flag is recorded (`flags`), so nothing is lost to an allowlist. `semantic_flags` is a
  convenience view of flags known to change program meaning; anything not known is not
  dropped, only not highlighted.
- The triple is asked of the compiler WITH the entry's flags (-m32, --target change it).
- The oracle-modes flags drop what writes files or needs a real compile: -c, -o/-MF/-MT/-MQ/-MJ in
  joined and separate forms, -M*, --serialize-diagnostics, and -Xclang pairs that do the same.
- Every generated value is quoted for its target language (TOML strings via json.dumps,
  which TOML basic strings accept for printable text; shell via shlex.quote), so a filename
  or version string cannot inject keys or commands.
"""

from __future__ import annotations  # run by python3 3.9 too: annotations stay strings

import json
import os
import re
import shlex
import subprocess
import sys

if len(sys.argv) != 5:
    sys.exit("usage: oracle_pin.py ENTRY_JSON OUT_DIR LABEL MODE")
entry_path, out, label, mode = sys.argv[1:5]
with open(entry_path) as fh:
    entry = json.load(fh)
directory = entry["directory"]
source = entry["file"]
source_abs = os.path.normpath(os.path.join(directory, source))


def expand(args: list[str], depth: int = 0) -> list[str]:
    res: list[str] = []
    for a in args:
        p = os.path.join(directory, a[1:]) if a.startswith("@") else None  # absolute stays absolute
        if p and not os.path.isfile(p):
            sys.exit(
                f"STOP  response file {a} not found (relative to {directory}); build the target "
                "first so the build materialises it, then re-run"
            )
        if p and depth < 16:
            with open(p) as f:
                res += expand(shlex.split(f.read()), depth + 1)
        else:
            res.append(a)
    return res


argv = entry["arguments"] if "arguments" in entry else shlex.split(entry["command"])
argv = expand(argv)

ASSIGNMENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*=")  # VAR=value before the command
COMPILER = re.compile(
    r"(^|/)([A-Za-z0-9._-]+-)?((clang|gcc|g|c)\+\+|clang|gcc|cc|c\+\+|clang-cl)(-[0-9.]+)?$"
)
LAUNCHER = re.compile(r"(^|/)(ccache|sccache|distcc|icecc|buildcache|env|time|nice)$")
LAUNCHER_VALUE_OPTS: dict[str, set[str]] = {
    "env": {"-u", "--unset", "-C", "--chdir", "-S", "--split-string"},
    "nice": {"-n", "--adjustment"},
    "time": {"-f", "--format", "-o", "--output"},
}


def find_compiler(args: list[str]) -> int | None:
    """Index of the compiler: prefer a recognized compiler token (ignoring VAR=value),
    else skip VAR=value, known launchers and their options; reject leading flags."""
    for i, a in enumerate(args):
        if not ASSIGNMENT.match(a) and not a.startswith("-") and COMPILER.search(a):
            return i
    i = 0
    while i < len(args):
        a = args[i]
        if ASSIGNMENT.match(a):
            i += 1
            continue
        if LAUNCHER.search(a):
            base = os.path.basename(a)
            val_opts = LAUNCHER_VALUE_OPTS.get(base, set())
            i += 1
            while i < len(args) and args[i].startswith("-") and args[i] != "--":
                i += 2 if args[i] in val_opts else 1
            if i < len(args) and args[i] == "--":
                i += 1
            continue
        return None if a.startswith("-") else i
    return None


ci = find_compiler(argv)
if ci is None:
    sys.exit(f"STOP  no compiler found in the compilation database entry: {' '.join(argv)}")
launcher, compiler, flags = argv[:ci], argv[ci], argv[ci + 1 :]
if not os.path.isabs(compiler) and "/" in compiler:
    compiler = os.path.join(directory, compiler)

# Flags with a separate value argument (value kept with its flag).
TAKES_VALUE = {
    "-o",
    "-MF",
    "-MT",
    "-MQ",
    "-MJ",
    "-D",
    "-U",
    "-I",
    "-isystem",
    "-iquote",
    "-idirafter",
    "-include",
    "-include-pch",
    "-imacros",
    "-target",
    "-Xclang",
    "-mllvm",
    "-x",
    "-arch",
    "-isysroot",
    "--serialize-diagnostics",
    "-Xlinker",
}
pairs, i = [], 0
while i < len(flags):
    f = flags[i]
    if f in TAKES_VALUE and i + 1 < len(flags):
        pairs.append([f, flags[i + 1]])
        i += 2
    else:
        pairs.append([f])
        i += 1


def is_source(p: list[str]) -> bool:
    return os.path.normpath(os.path.join(directory, p[0])) == source_abs


def drops_for_ast(p: list[str]) -> bool:
    f = p[0]
    if f in ("-c", "-M", "-MM", "-MD", "-MMD", "-MP", "-MG"):
        return True
    if f in ("-o", "-MF", "-MT", "-MQ", "-MJ", "--serialize-diagnostics"):
        return True
    if re.match(r"^-(o|MF|MT|MQ|MJ).+", f) or f.startswith("--serialize-diagnostics="):
        return True
    return (
        f == "-Xclang"
        and len(p) > 1
        and p[1]
        in (
            "-dependency-file",
            "-MT",
            "-MQ",
            "-sys-header-deps",
            "-module-file-deps",
            "-serialize-diagnostic-file",
        )
    )


# -Xclang -dependency-file is followed by -Xclang <path>: drop that pair too.
ast_pairs, skip_next_xclang = [], False
for p in pairs:
    if is_source(p):
        continue
    if skip_next_xclang and p[0] == "-Xclang":
        skip_next_xclang = False
        continue
    if (
        p[0] == "-Xclang"
        and len(p) > 1
        and p[1] in ("-dependency-file", "-MT", "-MQ", "-serialize-diagnostic-file")
    ):
        skip_next_xclang = True
        continue
    if drops_for_ast(p):
        continue
    ast_pairs.append(p)

SEMANTIC = re.compile(
    r"^-(O[0-9sgz]?|Ofast|std=.*|f(no-)?(signed-char|unsigned-char|wrapv|trapv|strict-aliasing|strict-overflow|"
    r"exceptions|rtti|fast-math|finite-math-only|short-enums|short-wchar|pack-struct.*|trivial-auto-var-init.*|"
    r"sanitize.*|delete-null-pointer-checks|char8_t|sized-deallocation|aligned-allocation|ms-extensions|"
    r"semantic-interposition|PIC|PIE|pic|pie|common|lax-vector-conversions)|m.*|march=.*|mtune=.*|target=.*|"
    r"DNDEBUG|UNDEBUG|D_GLIBCXX_ASSERTIONS|D_LIBCPP_.*|D_FORTIFY_SOURCE.*)$"
)


def semantic_pair(p: list[str]) -> bool:
    if p[0] in ("-target", "-mllvm", "-arch") or p[0].startswith("--target="):
        return True
    if p[0] == "-D" and len(p) > 1:  # "-D NDEBUG" is the same as "-DNDEBUG"
        return bool(SEMANTIC.match("-D" + p[1]))
    return bool(SEMANTIC.match(p[0]))


semantic = [" ".join(p) for p in pairs if semantic_pair(p)]


def run(args: list[str]) -> str:
    try:
        r = subprocess.run(args, cwd=directory, capture_output=True, text=True, timeout=60)
        return (
            (r.stdout or r.stderr).strip().splitlines()[0] if (r.stdout or r.stderr) else "UNKNOWN"
        )
    except Exception as e:  # record, do not crash the pin
        return f"UNKNOWN ({e.__class__.__name__})"


target_flags = [
    x
    for p in pairs
    if p[0] in ("-target", "-arch", "-isysroot") or re.match(r"^-(m|-target=|march=)", p[0])
    for x in p
]
version = run([compiler, "--version"])
triple = run([compiler, *target_flags, "-dumpmachine"])
std = next((p[0][5:] for p in reversed(pairs) if p[0].startswith("-std=")), "")


def tstr(s: str) -> str:
    if any(ord(c) < 0x20 and c != "\t" for c in s):
        sys.exit(f"STOP  control character in a pinned value: {s!r}")
    return json.dumps(s, ensure_ascii=False)


def tlist(xs: list[str]) -> str:
    return "[" + ", ".join(tstr(x) for x in xs) + "]"


# A .c source is C (Languages/C, frontend c2lhl.py); C17 leaves these to the implementation.
# C++ goes to the folder cdb-oracle-pin.sh names (CODE_PROOF_CXX_LANG, scripts/cxx-lang.sh;
# ANTONY_CXX_LANG before the rename).
cxx_lang = os.environ.get("CODE_PROOF_CXX_LANG") or os.environ.get("ANTONY_CXX_LANG") or "Cpp"
lang = "C" if source.endswith(".c") else cxx_lang
impl_cxx = (
    'signed_right_shift = "arithmetic (C++20 defines it)"\n'
    'integer_representation = "two\'s complement (C++20 defines it)"'
)
impl_c = (
    'signed_right_shift = "FIXME"   # implementation-defined in C17; Languages/C/oracle.toml'
    " fixes arithmetic\n"
    'integer_representation = "FIXME"  # C17 allows three; Languages/C/oracle.toml fixes'
    " two's complement"
)

with open(os.path.join(out, "oracle.overlay.toml"), "w") as f:
    f.write(
        f"""# Generated by oracle_pin.py from the build's compilation database. Do not edit by hand,
# except the [implementation_defined] section below. Regenerate when the mode, toolchain or
# target changes, and treat a difference as a finding.
# The semantics' Languages/{lang}/oracle.toml fixes the language rules; this overlay records
# what production actually compiles with, so the two can be compared.
label = {tstr(label)}
mode = {tstr(mode)}
source = {tstr(source)}
directory = {tstr(directory)}
launcher = {tlist(launcher)}
compiler = {tstr(compiler)}
version = {tstr(version)}
target = {tstr(triple)}
std = {tstr(std)}
# Flags known to change program meaning. Compare each with the semantics' oracle.toml.
semantic_flags = {tlist(semantic)}
# Every flag of the production command (value-taking flags joined with a space).
flags = {tlist([" ".join(p) for p in pairs if not is_source(p)])}

[implementation_defined]
# The one section to fill in by hand (the rest of this file is generated): from the target ABI,
# recording the source of each answer (compiler docs or a live run of oracle-modes.sh). The
# semantics must fix the same choices. Replace each FIXME; regeneration overwrites this file,
# so keep your answers in the semantics' notes too.
char_signed = "FIXME"        # -fsigned-char / -funsigned-char, else the target default
data_model = "FIXME"         # LP64 on x86_64-linux and aarch64-linux
{impl_c if lang == "C" else impl_cxx}
"""
    )

q = shlex.quote
modes_cc = [*launcher, compiler]

# Oracle modes: the production flags minus inputs, outputs and the optimisation and sanitizer
# choices each mode sets itself. Include paths stay: a production build may name the
# standard library's directories explicitly. Forced includes (-include) go.
MODE_OWNED = re.compile(r"^-(O[0-9sgz]?|Ofast|fsanitize.*|fno-sanitize.*|g.*)$")
mode_flags = [
    x
    for p in ast_pairs
    if not (p[0] in ("-include", "-include-pch", "-imacros") or MODE_OWNED.match(p[0]))
    for x in p
]
with open(os.path.join(out, "oracle-modes.sh"), "w") as f:
    f.write(
        f"""#!/usr/bin/env bash
# Oracle: compile and run a test program with the production flags at -O0, -O2 and UBSan.
# Usage: oracle-modes.sh PROGRAM.cpp  -> prints mode, exit code and output per mode.
# Linking may need the platform's link flags (a build may add them at link time only, so they
# are not in the compilation database): ORACLE_LINK_FLAGS, e.g. link_flags of a toolchain
# profile in the semantics.
# If -O0 and -O2 disagree, do not count it as a passing comparison: keep both outcomes and
# investigate (references/semantics.md). A UBSan failure must correspond to ub in Lean.
# Generated by oracle_pin.py.
set -uo pipefail
prog="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
cd {q(directory)}   # the production flags' relative paths resolve here
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cc=({" ".join(q(x) for x in modes_cc)})
base=({" ".join(q(x) for x in mode_flags)})
for mode in O0 O2 ubsan; do
  case $mode in
    O0) m=(-O0) ;; O2) m=(-O2) ;; ubsan) m=(-O1 -fsanitize=undefined -fno-sanitize-recover=all) ;;
  esac
  if "${{cc[@]}}" "${{base[@]}}" "${{m[@]}}" "$prog" ${{ORACLE_LINK_FLAGS:-}} -o "$tmp/$mode" 2>"$tmp/$mode.err"; then
    out=$("$tmp/$mode" 2>&1); echo "$mode exit=$? output=$out"
  else
    echo "$mode compile-failed: $(head -3 "$tmp/$mode.err")"
  fi
done
"""  # noqa: E501 (the generated script's lines are written verbatim)
    )
os.chmod(os.path.join(out, "oracle-modes.sh"), 0o755)

print(f"   compiler  {compiler}" + (f"  (launcher: {' '.join(launcher)})" if launcher else ""))
print(f"   version   {version}")
print(f"   target    {triple}")
print(f"   std       {std}")
print(f"   semantic  {' '.join(semantic)}")
