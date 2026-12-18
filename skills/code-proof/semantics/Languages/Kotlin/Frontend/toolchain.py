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

"""The pinned Kotlin toolchain (`Languages/Kotlin/oracle.toml`), shared by the
frontend (`kt2lhl.py`, `features_test.py`) and the oracle (`hooks.py`).

`$LEANSEM_KOTLINC` (default: the distribution of `kotlinc` on PATH) is the compiler
distribution, checked against the pin's `build_txt` and `jars_sha256`; `$LEANSEM_JDK`
(default: the JDK of `java` on PATH) the JDK, checked against `jdk_release`, `java_sha256` and
`modules_sha256`. Every JVM runs with exactly the pin's `env` (nothing
inherited) and is started directly, never through the `kotlinc`/`kotlin`
launcher scripts (which read `JAVA_OPTS` and friends). Standard library only.
"""

from __future__ import annotations

import functools
import hashlib
import os
import re
import shutil
import subprocess
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
KOTLIN = os.path.dirname(HERE)
PIN_PATH = os.path.join(KOTLIN, "oracle.toml")
PIN = tomllib.load(open(PIN_PATH, "rb"))
REPO = os.path.dirname(os.path.dirname(KOTLIN))


class ToolchainError(RuntimeError):
    pass


def kotlinc_home() -> str:
    # <home>/bin/kotlinc
    found = shutil.which("kotlinc")
    default = os.path.dirname(os.path.dirname(os.path.realpath(found))) if found else ""
    h = os.environ.get("LEANSEM_KOTLINC") or default
    if not h:
        raise ToolchainError("no kotlinc on PATH: set LEANSEM_KOTLINC to the compiler distribution's directory")
    return h


def jdk_home() -> str:
    # <home>/bin/java
    found = shutil.which("java")
    default = os.path.dirname(os.path.dirname(os.path.realpath(found))) if found else ""
    h = os.environ.get("LEANSEM_JDK") or default
    if not h:
        raise ToolchainError("no java on PATH: set LEANSEM_JDK to the JDK's home directory")
    return h


def sha256(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


@functools.cache
def check() -> None:
    """The compiler and the JDK are the pinned ones (once per process)."""
    k = kotlinc_home()
    build = open(os.path.join(k, "build.txt")).read().strip()
    if build != PIN["build_txt"]:
        raise ToolchainError(f"kotlinc at {k} is build {build!r}, not the pinned {PIN['build_txt']!r}")
    for rel, want in PIN["jars_sha256"].items():
        got = sha256(os.path.join(k, rel))
        if got != want:
            raise ToolchainError(f"{k}/{rel} has sha256 {got}, not the pinned {want}")
    j = jdk_home()
    release = dict(re.findall(r'^(\w+)="(.*)"$', open(os.path.join(j, "release")).read(), re.M))
    for key, want in PIN["jdk_release"].items():
        if release.get(key) != want:
            raise ToolchainError(f"JDK at {j} has {key}={release.get(key)!r}, not the pinned {want!r}")
    for rel, key in (("bin/java", "java_sha256"), ("lib/modules", "modules_sha256")):
        got = sha256(os.path.join(j, rel))
        if got != PIN[key]:
            raise ToolchainError(f"{j}/{rel} has sha256 {got}, not the pinned {PIN[key]}")


def env(extra: dict[str, str] | None = None) -> dict[str, str]:
    """The whole environment of a JVM: the pin's `env` (plus `extra`), nothing
    inherited (in particular none of `env_unset`)."""
    e = dict(PIN["env"])
    e.update(extra or {})
    assert not set(e) & set(PIN["env_unset"])
    return e


def java() -> str:
    return os.path.join(jdk_home(), "bin", "java")


def javac() -> str:
    return os.path.join(jdk_home(), "bin", "javac")


def compiler_jar() -> str:
    return os.path.join(kotlinc_home(), "lib", "kotlin-compiler.jar")


def runtime_classpath() -> list[str]:
    return [os.path.join(kotlinc_home(), p) for p in PIN["runtime_classpath"]]


def kotlinc(src: str, out: str, plugins: list[str] = (), extra_env: dict[str, str] | None = None,
            timeout: float = 600) -> subprocess.CompletedProcess:
    """Compile `src` into the class directory `out` with the pinned compiler and
    flags (`K2JVMCompiler` on the pinned JDK, the launcher's JVM flags)."""
    check()
    k = kotlinc_home()
    cmd = [java(), *PIN["compiler_jvm_flags"], "-cp", compiler_jar(),
           "org.jetbrains.kotlin.cli.jvm.K2JVMCompiler", "-kotlin-home", k, *PIN["compiler_flags"],
           *[f"-Xplugin={p}" for p in plugins], "-d", out, src]
    return subprocess.run(cmd, capture_output=True, text=True, env=env(extra_env), timeout=timeout)


def errors(stderr: str) -> list[str]:
    """The compiler's error lines (`FILE:LINE:COL: error: MESSAGE`), as `line N: MESSAGE`."""
    out = []
    for m in re.finditer(r"^.*?:(\d+):\d+: error: (.*)$", stderr, re.M):
        out.append(f"line {m.group(1)}: {m.group(2)}")
    for m in re.finditer(r"^error: (.*)$", stderr, re.M):
        out.append(m.group(1))
    return out


def identity() -> list[object]:
    """What a result of this toolchain depends on: the pin (whose hashes `check`
    enforces) and the environment."""
    check()
    return [sha256(PIN_PATH), sorted(env().items())]
