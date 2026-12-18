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

"""The pinned C compiler (`Languages/C/oracle.toml`), shared by the frontend
(`c2lhl.py`, `features_test.py`) and the oracle (`Conformance/oracle/hooks.py`).

Which clang: `$LEANSEM_C` (a clang binary, e.g. of the sha256-checked
release archive of the pin), else `$LEANSEM_C_TOOLCHAIN` (a TOML profile of a
local installation, `${VAR}` expanded from the environment: `compiler`,
`target`, `compile_flags`, `link_flags`), else `clang` on the caller's PATH.
Its `--version` must start with the pin's `version_prefix`. This mirrors `Languages/Cpp/Frontend/toolchain.py`'s
discovery without importing it, so the two languages stay independent.
Every compiler run gets exactly the pin's `compile_env`. Standard library only."""

from __future__ import annotations

import functools
import hashlib
import os
import shutil
import subprocess
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
C_DIR = os.path.dirname(HERE)
PIN_PATH = os.path.join(C_DIR, "oracle.toml")
PIN = tomllib.load(open(PIN_PATH, "rb"))
# Seconds one compiler run may take.
TIMEOUT = 300


class ToolchainError(RuntimeError):
    pass


def sha256_file(path: str) -> str:
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


@functools.cache
def profile() -> dict:
    path = os.environ.get("LEANSEM_C_TOOLCHAIN")
    if os.environ.get("LEANSEM_C") or not path:
        return {}

    def expand(v):
        if isinstance(v, str):
            return os.path.expandvars(v)
        if isinstance(v, list):
            return [expand(x) for x in v]
        return v

    with open(path, "rb") as f:
        return {k: expand(v) for k, v in tomllib.load(f).items()}


def clang() -> str:
    default = shutil.which("clang") or "clang"
    return os.environ.get("LEANSEM_C") or profile().get("compiler") or default


def compile_env() -> dict[str, str]:
    return dict(PIN["compile_env"])


@functools.cache
def version_line() -> str:
    try:
        r = subprocess.run([clang(), "--version"], capture_output=True, text=True,
                           env=compile_env(), timeout=60)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise ToolchainError(f"cannot run {clang()}: {e}") from e
    return (r.stdout.splitlines() or [""])[0].strip()


def check() -> None:
    """The compiler is the pinned version."""
    v = version_line()
    if not v.startswith(PIN["version_prefix"]):
        raise ToolchainError(f"{clang()} is {v!r}, not the pinned {PIN['version_prefix'].strip()!r}")


def target() -> str:
    return profile().get("target") or PIN["target"]


def lang_flags() -> list[str]:
    """The flags every parse and build uses: target, language, meaning-changing flags."""
    return [f"--target={target()}", *profile().get("compile_flags", []), "-x", "c",
            f"-std={PIN['std']}", *PIN["flags"]]


def run(args: list[str], timeout: float = TIMEOUT) -> subprocess.CompletedProcess:
    check()
    return subprocess.run([clang(), *args], capture_output=True, text=True, env=compile_env(),
                          timeout=timeout)


def syntax_check(src: str) -> subprocess.CompletedProcess:
    """The compile-first gate: the pinned compiler's own diagnostics (errors only)."""
    return run([*lang_flags(), *PIN["frontend_flags"], "-fsyntax-only", src])


def ast_json(src: str) -> subprocess.CompletedProcess:
    return run([*lang_flags(), "-fsyntax-only", "-Xclang", "-ast-dump=json", src])


def build(mode: str, srcs: list[str], out: str) -> subprocess.CompletedProcess:
    """A build of `srcs` in `mode` (a key of the pin's `modes`)."""
    return build_args(mode, srcs, out, [])


def build_args(mode: str, srcs: list[str], out: str, extra: list[str]) -> subprocess.CompletedProcess:
    """`build` with `extra` flags after the link flags (`-Wl,-t`)."""
    # -lm: the slice's <math.h> functions (fabs, floor: Frontend/c2lhl.py MATH_FUNCS).
    return run([*lang_flags(), *PIN["modes"][mode], *srcs, "-o", out, *profile().get("link_flags", []), "-lm",
                *extra])


def resource_include() -> str:
    """The compiler's own header directory (`clang/AST/*.inc` live next to its
    `lib/` in the release layout: `<prefix>/include/clang`)."""
    return os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(clang()))), "include", "clang")


def identity() -> list[object]:
    check()
    return [version_line(), target(), lang_flags(), profile().get("link_flags", []),
            sha256_file(PIN_PATH), sha256_file(os.path.abspath(__file__))]
