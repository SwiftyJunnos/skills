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

"""The pinned .NET toolchain, as the frontend and the oracle run it
(`Languages/CSharp/oracle.toml`).

`$LEANSEM_DOTNET` names the `dotnet` host (default: `dotnet` on PATH); its
directory must hold exactly the pinned SDK and runtime (`version()`). Every
`dotnet` subprocess gets `env()`: `oracle.toml`'s `env`, `DOTNET_ROOT` (the
toolchain's directory) and nothing inherited. C# programs are compiled by the
SDK's own `csc.dll` with `oracle.toml`'s `compiler_flags` against the reference
pack; the frontend's analyser (`cs2lhl/`) and the oracle's harness
(`Conformance/oracle/Harness/`) are compiled the same way into a private cache
(`$LEANSEM_DOTNET_CACHE`, default `~/.cache/leansem-dotnet`), keyed by their
sources and the toolchain, which never changes a program's meaning.
"""

from __future__ import annotations

import glob
import hashlib
import json
import os
import shutil
import subprocess
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
PIN_FILE = os.path.join(HERE, "..", "oracle.toml")
PIN = tomllib.load(open(PIN_FILE, "rb"))
_dn = os.environ.get("LEANSEM_DOTNET", "dotnet")
DOTNET = os.path.realpath(shutil.which(_dn) or _dn)
ROOT = os.path.dirname(DOTNET)
SDK = os.path.join(ROOT, "sdk", PIN["sdk_version"])
ROSLYN = os.path.join(SDK, "Roslyn", "bincore")
CSC = os.path.join(ROSLYN, "csc.dll")
REFPACK = os.path.join(ROOT, PIN["reference_pack"])
CACHE = os.environ.get("LEANSEM_DOTNET_CACHE",
                       os.path.join(os.path.expanduser("~"), ".cache", "leansem-dotnet"))
RUNTIMECONFIG = {"runtimeOptions": {"tfm": "net10.0", "framework": {
    "name": "Microsoft.NETCore.App", "version": PIN["runtime_version"]}, "rollForward": "Disable"}}


def env() -> dict[str, str]:
    """The environment of every `dotnet` process: exactly `oracle.toml`'s, plus
    `DOTNET_ROOT` (where the host finds the pinned runtime)."""
    e = dict(PIN.get("env", {}))
    e["DOTNET_ROOT"] = ROOT
    return e


_version: str | None = None


def version() -> str:
    """The SDK and runtime the host reports, checked against the pin."""
    global _version
    if _version is None:
        def q(arg: str) -> str:
            return subprocess.run([DOTNET, arg], capture_output=True, text=True, check=True,
                                  env=env()).stdout
        sdk = q("--version").strip()
        sdks = [ln.split()[0] for ln in q("--list-sdks").splitlines() if ln.strip()]
        rts = [" ".join(ln.split()[:2]) for ln in q("--list-runtimes").splitlines() if ln.strip()]
        want_rt = f"Microsoft.NETCore.App {PIN['runtime_version']}"
        nc = [r for r in rts if r.startswith("Microsoft.NETCore.App ")]
        if sdk != PIN["sdk_version"] or sdks != [PIN["sdk_version"]] or nc != [want_rt] \
                or not os.path.isdir(REFPACK):
            raise SystemExit(f"cstool: {DOTNET} has SDK {sdk!r} (all: {sdks}), runtimes {nc}, "
                             f"not exactly the pinned SDK {PIN['sdk_version']} and {want_rt} with its "
                             f"reference pack (set LEANSEM_DOTNET to the pinned toolchain's dotnet)")
        _version = f".NET SDK {sdk}, {want_rt}, linux-x64"
    return _version


def references() -> list[str]:
    return sorted(glob.glob(os.path.join(REFPACK, "*.dll")))


def csc(sources: list[str], out: str, extra: list[str] | None = None) -> subprocess.CompletedProcess:
    """The pinned compiler on `sources`, with the pinned flags (a library)."""
    args = [DOTNET, "exec", CSC, "-nologo", *PIN["compiler_flags"],
            *[f"-r:{r}" for r in references()], *(extra or []), f"-out:{out}", *sources]
    return subprocess.run(args, capture_output=True, text=True, env=env())


def build_tool(name: str, sources: list[str], extra_refs: list[str]) -> str:
    """A helper program (the analyser, the oracle's harness) compiled once per
    source hash and toolchain into the cache: the path of its `.dll`."""
    h = hashlib.sha256()
    for p in sorted(sources):
        h.update(os.path.basename(p).encode() + b"\0" + open(p, "rb").read() + b"\0")
    h.update(version().encode())
    d = os.path.join(CACHE, f"{name}-{h.hexdigest()[:16]}")
    dll = os.path.join(d, name + ".dll")
    if os.path.exists(dll):
        return dll
    tmp = f"{d}.{os.getpid()}.tmp"
    shutil.rmtree(tmp, ignore_errors=True)
    os.makedirs(tmp)
    flags = [f for f in PIN["compiler_flags"] if f != "-target:library"]
    args = [DOTNET, "exec", CSC, "-nologo", *flags, "-target:exe", "-optimize+",
            *[f"-r:{r}" for r in references()], *[f"-r:{r}" for r in extra_refs],
            f"-out:{os.path.join(tmp, name + '.dll')}", *sorted(sources)]
    r = subprocess.run(args, capture_output=True, text=True, env=env())
    if r.returncode != 0:
        raise RuntimeError(f"building {name} failed:\n{r.stdout}\n{r.stderr}")
    for ref in extra_refs:
        shutil.copy(ref, tmp)
    json.dump(RUNTIMECONFIG, open(os.path.join(tmp, name + ".runtimeconfig.json"), "w"))
    try:
        os.rename(tmp, d)
    except OSError:
        shutil.rmtree(tmp, ignore_errors=True)   # built concurrently by another process
    return dll


def run_tool(dll: str, args: list[str], **kw) -> subprocess.CompletedProcess:
    return subprocess.run([DOTNET, "exec", dll, *args], capture_output=True, text=True,
                          env=env(), **kw)
