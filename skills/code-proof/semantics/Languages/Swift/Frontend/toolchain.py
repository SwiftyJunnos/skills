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

"""The pinned Swift toolchain (`Languages/Swift/oracle.toml`), shared by the frontend
(`swift2lhl.py`, `features_test.py`) and the oracle (`hooks.py`).

`$LEANSEM_SWIFT` is the directory holding `usr/` of the pinned tarball (default:
the one holding `usr/bin/swiftc` for the `swiftc` on PATH); `check` verifies `swiftc --version` and the binaries' sha256.
Every process runs with exactly the pin's `env` (nothing inherited). Standard
library only."""

from __future__ import annotations

import functools
import hashlib
import os
import shutil
import subprocess
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
SWIFT = os.path.dirname(HERE)
PIN_PATH = os.path.join(SWIFT, "oracle.toml")
PIN = tomllib.load(open(PIN_PATH, "rb"))
REPO = os.path.dirname(os.path.dirname(SWIFT))


class ToolchainError(RuntimeError):
    pass


def home() -> str:
    # <home>/usr/bin/swiftc
    found = shutil.which("swiftc")
    default = os.path.dirname(os.path.dirname(os.path.dirname(os.path.realpath(found)))) if found else ""
    h = os.environ.get("LEANSEM_SWIFT") or default
    if not h:
        raise ToolchainError("no swiftc on PATH: set LEANSEM_SWIFT to the directory holding usr/")
    return h


def sha256(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def env() -> dict[str, str]:
    return dict(PIN["env"])


def swiftc() -> str:
    return os.path.join(home(), "usr", "bin", "swiftc")


def demangler() -> str:
    return os.path.join(home(), "usr", "bin", "swift-demangle")


@functools.cache
def check() -> None:
    """The toolchain is the pinned one (once per process)."""
    h = home()
    for rel, want in PIN["binaries_sha256"].items():
        got = sha256(os.path.join(h, rel))
        if got != want:
            raise ToolchainError(f"{h}/{rel} has sha256 {got}, not the pinned {want}")
    r = subprocess.run([swiftc(), "--version"], capture_output=True, text=True, env=env())
    first = (r.stdout or r.stderr).splitlines()[0].strip()
    if first != PIN["version_string"]:
        raise ToolchainError(f"swiftc --version is {first!r}, not {PIN['version_string']!r}")


def build(srcs: list[str], out: str, timeout: float = 600) -> subprocess.CompletedProcess:
    """A full build with the pinned flags (the compile step of the frontend and the
    oracle's build)."""
    check()
    return subprocess.run([swiftc(), *PIN["compiler_flags"], *srcs, "-o", out],
                          capture_output=True, text=True, env=env(), timeout=timeout)


def dump_ast(src: str, out: str, timeout: float = 600) -> subprocess.CompletedProcess:
    """The type-checked AST as JSON (`-dump-ast -dump-ast-format json`)."""
    check()
    return subprocess.run([swiftc(), *PIN["compiler_flags"], "-dump-ast", "-dump-ast-format", "json", src,
                           "-o", out], capture_output=True, text=True, env=env(), timeout=timeout)


def demangle(names: list[str], timeout: float = 600) -> list[str]:
    """The pinned demangler's rendering of mangled type names (`$s...D`)."""
    check()
    if not names:
        return []
    r = subprocess.run([demangler(), "--compact", *names], capture_output=True, text=True, env=env(),
                       check=True, timeout=timeout)
    out = r.stdout.splitlines()
    if len(out) != len(names):
        raise ToolchainError(f"swift-demangle printed {len(out)} lines for {len(names)} names")
    return out


def identity() -> list[object]:
    check()
    return [sha256(PIN_PATH), sorted(env().items())]
