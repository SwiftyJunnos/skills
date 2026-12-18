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

"""The pinned C++ compiler (`Languages/Cpp/oracle.toml`), shared by the frontend
(`cpp2lhl.py`, `features_test.py`) and the oracle (`Conformance/oracle/hooks.py`).

Which clang++: `$LEANSEM_CPP` (a clang++ binary, e.g. of the sha256-checked
release archive of the pin), else `$LEANSEM_CPP_TOOLCHAIN` (a TOML profile of a
local installation, `${VAR}` expanded from the environment: `compiler`,
`target`, `compile_flags`, `link_flags`), else `clang++` on the caller's PATH.
Its `--version` must start with the pin's `version_prefix`. Every compiler run
gets exactly the pin's `compile_env`. Standard library only."""

from __future__ import annotations

import functools
import hashlib
import os
import shutil
import subprocess
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
CPP_DIR = os.path.dirname(HERE)
PIN_PATH = os.path.join(CPP_DIR, "oracle.toml")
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
    path = os.environ.get("LEANSEM_CPP_TOOLCHAIN")
    if os.environ.get("LEANSEM_CPP") or not path:
        return {}

    def expand(v):
        if isinstance(v, str):
            return os.path.expandvars(v)
        if isinstance(v, list):
            return [expand(x) for x in v]
        return v

    with open(path, "rb") as f:
        return {k: expand(v) for k, v in tomllib.load(f).items()}


def clangxx() -> str:
    default = shutil.which("clang++") or "clang++"
    return os.environ.get("LEANSEM_CPP") or profile().get("compiler") or default


def compile_env() -> dict[str, str]:
    return dict(PIN["compile_env"])


@functools.cache
def version_line() -> str:
    try:
        r = subprocess.run([clangxx(), "--version"], capture_output=True, text=True,
                           env=compile_env(), timeout=60)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise ToolchainError(f"cannot run {clangxx()}: {e}") from e
    return (r.stdout.splitlines() or [""])[0].strip()


def check() -> None:
    """The compiler is the pinned version."""
    v = version_line()
    if not v.startswith(PIN["version_prefix"]):
        raise ToolchainError(f"{clangxx()} is {v!r}, not the pinned {PIN['version_prefix'].strip()!r}")


def target() -> str:
    return profile().get("target") or PIN["target"]


def lang_flags() -> list[str]:
    """The flags every parse and build uses: target, language, meaning-changing flags."""
    return [f"--target={target()}", *profile().get("compile_flags", []), "-x", "c++",
            f"-std={PIN['std']}", *PIN["flags"]]


def run(args: list[str], timeout: float = TIMEOUT) -> subprocess.CompletedProcess:
    check()
    return subprocess.run([clangxx(), *args], capture_output=True, text=True, env=compile_env(),
                          timeout=timeout)


def syntax_check(src: str) -> subprocess.CompletedProcess:
    """The compile-first gate: the pinned compiler's own diagnostics (errors only)."""
    return run([*lang_flags(), *PIN["frontend_flags"], "-fsyntax-only", src])


def ast_json(src: str) -> subprocess.CompletedProcess:
    return run([*lang_flags(), "-fsyntax-only", "-Xclang", "-ast-dump=json", src])


def build(mode: str, srcs: list[str], out: str) -> subprocess.CompletedProcess:
    """A build of `srcs` in `mode` (a key of the pin's `modes`)."""
    return run([*lang_flags(), *PIN["modes"][mode], *srcs, "-o", out, *profile().get("link_flags", [])])


def resource_include() -> str:
    """The compiler's own header directory (`clang/AST/*.inc` live next to its
    `lib/` in the release layout: `<prefix>/include/clang`)."""
    return os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(clangxx()))), "include", "clang")


def identity() -> list[object]:
    check()
    return [version_line(), target(), lang_flags(), profile().get("link_flags", []),
            sha256_file(PIN_PATH), sha256_file(os.path.abspath(__file__))]
