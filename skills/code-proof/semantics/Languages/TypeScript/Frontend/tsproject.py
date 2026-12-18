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

"""The controlled TypeScript project both the frontend (`ts2lhl.py`) and the oracle
(`Conformance/oracle/hooks.py`) compile a program in: a fresh directory holding
`prog.ts` and the `tsconfig.json` below (`oracle.toml`, `tsconfig`), compiled by the
pinned native tsc (`$LEANSEM_TS`, required: the npm directory holding
`node_modules/typescript` 7.0.2 and its platform binary, checked by sha256).
tsc runs with the environment of `oracle.toml`'s `tsc_env` (nothing inherited)."""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
TS_ROOT = os.path.dirname(HERE)
PIN = tomllib.load(open(os.path.join(TS_ROOT, "oracle.toml"), "rb"))
TS_DIR = os.environ.get("LEANSEM_TS", "")
TSC = os.path.join(TS_DIR, "node_modules", "@typescript", "typescript-linux-x64", "lib", "tsc")
PKG = os.path.join(TS_DIR, "node_modules", "typescript")
PLATFORM = os.path.join(TS_DIR, "node_modules", "@typescript", "typescript-linux-x64")


_checked = False


def tsc_bin() -> str:
    """The pinned tsc binary, byte for byte, and its platform package (the
    lib.*.d.ts files) as pinned."""
    global _checked
    if not _checked:
        need_ts_dir()
        have = hashlib.sha256(open(os.path.realpath(TSC), "rb").read()).hexdigest()
        if have != PIN["tsc_linux_x64_sha256"]:
            raise RuntimeError(f"tsc at {TSC} has sha256 {have}, not the pinned {PIN['tsc_linux_x64_sha256']}")
        have = package_hash(PLATFORM)
        if have != PIN["platform_package_hash"]:
            raise RuntimeError(f"{PLATFORM} has hash {have}, not the pinned {PIN['platform_package_hash']}")
        _checked = True
    return TSC


def need_ts_dir() -> None:
    if not TS_DIR:
        raise RuntimeError("set LEANSEM_TS to the npm directory holding node_modules/typescript")


def package_hash(root_dir: str = PKG) -> str:
    """Every file of an npm package directory: by default `typescript` (the API
    client ts_dump.mjs loads); `PLATFORM` is the tsc binary with the `lib.*.d.ts`
    files it type-checks against."""
    need_ts_dir()
    h = hashlib.sha256()
    for root, dirs, files in os.walk(root_dir):
        dirs.sort()
        for f in sorted(files):
            p = os.path.join(root, f)
            h.update(os.path.relpath(p, root_dir).encode() + b"\0")
            h.update(hashlib.sha256(open(p, "rb").read()).digest())
    return h.hexdigest()


def tsc_env() -> dict[str, str]:
    return dict(PIN.get("tsc_env", {}))


def project(d: str, src: str) -> None:
    """Write `prog.ts` (a copy of `src`) and the controlled `tsconfig.json` into `d`."""
    shutil.copyfile(src, os.path.join(d, "prog.ts"))
    cfg = {"compilerOptions": PIN["tsconfig"], "files": ["prog.ts"]}
    with open(os.path.join(d, "tsconfig.json"), "w") as w:
        json.dump(cfg, w, indent=1)


# A tsc run that takes longer is killed (SIGKILL: tsc ignores SIGTERM while
# checking) and raises subprocess.TimeoutExpired: an error of the caller (exit 1 in
# the frontend, `error` in the drivers), never a verdict. ts2lhl.check_brackets
# keeps accepted programs far from tsc's superlinear cases.
TSC_TIMEOUT = 120


def tsc(d: str, *flags: str) -> subprocess.CompletedProcess:
    return subprocess.run([tsc_bin(), "-p", os.path.join(d, "tsconfig.json"), "--pretty", "false", *flags],
                          capture_output=True, text=True, env=tsc_env(), cwd=d, timeout=TSC_TIMEOUT)


def first_error(r: subprocess.CompletedProcess) -> str:
    out = (r.stdout + r.stderr).splitlines()
    return next((x for x in out if "error TS" in x), (r.stdout + r.stderr).strip()[-300:])


def gate(d: str) -> str | None:
    """The compile-first gate: `tsc -p tsconfig.json --noEmit`, exit 0. None if it
    passes, else tsc's first error line."""
    r = tsc(d, "--noEmit")
    return None if r.returncode == 0 else first_error(r)


def emit(d: str) -> str:
    """tsc's JavaScript for `prog.ts` (`out/prog.js`; noEmitOnError): the program
    the oracle runs and the frontend translates."""
    r = tsc(d)
    js = os.path.join(d, "out", "prog.js")
    if r.returncode != 0 or not os.path.exists(js):
        raise RuntimeError(f"tsc emit failed after the gate passed: {first_error(r)}")
    return js
