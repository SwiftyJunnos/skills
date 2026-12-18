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

"""The pinned Go toolchain, as the frontend and the oracle run it
(`Languages/Go/oracle.toml`).

`$LEANSEM_GO` names the `go` binary (default: `go` on PATH); it must report
exactly one of `builds`. Every `go` subprocess gets the environment `env()`:
`oracle.toml`'s `env` and nothing inherited, plus the toolchain's own bin
directory on PATH and private build-cache directories (`$LEANSEM_GOCACHE`,
default `~/.cache/leansem-go`), which hold compiled objects keyed by Go itself
and never change a program's meaning. Programs are built in a fresh module whose
`go.mod` says `go 1.27`: the language version changes meaning (loop variables
per iteration since 1.22), so it is pinned too.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
PIN_FILE = os.path.join(HERE, "..", "oracle.toml")
PIN = tomllib.load(open(PIN_FILE, "rb"))
GO = shutil.which(os.environ.get("LEANSEM_GO", "go")) or os.environ.get("LEANSEM_GO", "go")
CACHE = os.environ.get("LEANSEM_GOCACHE", os.path.join(os.path.expanduser("~"), ".cache", "leansem-go"))
GO_MOD = f"module lhlprog\n\ngo {PIN['language']}\n"


def run_env() -> dict[str, str]:
    """The environment a compiled program runs with: exactly `oracle.toml`'s."""
    return dict(PIN.get("env", {}))


def env() -> dict[str, str]:
    """The environment of a `go` command."""
    e = run_env()
    e.update({
        "PATH": os.path.dirname(os.path.realpath(GO)) + ":/usr/bin:/bin",
        "HOME": CACHE,
        "GOCACHE": os.path.join(CACHE, "build"),
        "GOPATH": os.path.join(CACHE, "path"),
        "GOMODCACHE": os.path.join(CACHE, "path", "mod"),
        "GOTMPDIR": "",
    })
    return e


def version() -> str:
    """`go version`, checked against the pin."""
    v = subprocess.run([GO, "version"], capture_output=True, text=True, check=True, env=env()).stdout.strip()
    have = v.removeprefix("go version ")
    if have not in PIN["builds"]:
        raise SystemExit(f"gotool: {GO} is {have!r}, not a pinned build {PIN['builds']} "
                         f"(set LEANSEM_GO to the pinned toolchain)")
    return v


def go(args: list[str], cwd: str) -> subprocess.CompletedProcess:
    return subprocess.run([GO, *args], capture_output=True, text=True, cwd=cwd, env=env())
