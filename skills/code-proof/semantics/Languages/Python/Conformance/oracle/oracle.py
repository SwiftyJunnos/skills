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

"""The Python oracle: run calls of a program's functions under the pinned CPython
(`Languages/Python/oracle.toml`) and print each outcome canonically, one per line,
as `tools/Harness/Python.lean` renders the interpreter's.

    oracle.py PROGRAM.py CASES.py        (CASES.py: a Python literal [(func, [args...]), ...])

The program is executed as a fresh module per case. A case's outcome is
`OK <value>` or `EXC <class>` for an exception escaping the call (the most-derived
builtin class); rendering the value happens outside the call, and its failure is
the oracle's own error, no outcome line. `RecursionError` comes at a fixed call depth, `CALL_DEPTH`, the
interpreter's `callDepthLimit`. A case that runs longer than CASE_SECONDS is
`TIMEOUT` (the driver discards it only if the interpreter runs out of fuel too).
Run this file itself under the pinned interpreter: `python3 oracle.py`;
`check()` refuses any other.
"""

from __future__ import annotations

import json
import os
import signal
import sys
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
PIN = tomllib.load(open(os.path.join(HERE, "..", "..", "oracle.toml"), "rb"))


def check() -> None:
    have = sys.version.split()[0]
    if have not in PIN["builds"]:
        sys.exit(f"oracle.py: interpreter {have} is not a pinned build {PIN['builds']}")
    # A build from a git checkout names its commit; a build from the release
    # tarball (python.org, actions/setup-python) names none, and its release
    # version is then its only identity.
    commit = sys._git[2]
    if commit and not PIN["upstream_commit"].startswith(commit):
        sys.exit(f"oracle.py: interpreter built from {commit}, not {PIN['upstream_commit']}")
    if not commit and have != PIN["version"]:
        sys.exit(f"oracle.py: interpreter {have} names no build commit; only the release {PIN['version']} may")
    env = PIN.get("env", {})
    for k, v in env.items():
        if os.environ.get(k) != v:
            sys.exit(f"oracle.py: {k} must be {v!r} (oracle.toml env)")
    # Nothing else may steer the interpreter: the environment is pinned, not inherited.
    extra = sorted(k for k in os.environ if k.startswith("PYTHON") and k not in env)
    if extra:
        sys.exit(f"oracle.py: environment variables outside oracle.toml env: {extra}")


# Code points escaped in a rendered string, so that an outcome is always one line
# (any line break `str.splitlines` knows, every other C0 control and DEL): as
# `\uXXXX` (4 lowercase hex digits); a backslash as `\\`. `n` in `s<n>:` stays
# the length of the unescaped string. `tools/Harness/Python.lean` escapes alike.
ESCAPED = set(range(0x20)) | {0x7f, 0x85, 0x2028, 0x2029}


def escape(s: str) -> str:
    return "".join("\\\\" if c == "\\" else f"\\u{ord(c):04x}" if ord(c) in ESCAPED else c for c in s)


def render(v: object) -> str:
    if v is None:
        return "None"
    if isinstance(v, bool):
        return "True" if v else "False"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, str):
        return f"s{len(v)}:{escape(v)}"
    if isinstance(v, tuple):
        return "(" + ",".join(render(x) for x in v) + ")"
    if isinstance(v, list):
        return "[" + ",".join(render(x) for x in v) + "]"
    raise TypeError(f"value outside the slice: {type(v).__name__}")


# The call depth the interpreter models (`Py.callDepthLimit`): the called
# function is depth 1, and a call at depth CALL_DEPTH + 1 raises RecursionError.
# CPython counts every frame on the stack against `sys.getrecursionlimit()`, the
# oracle's own included, so the limit is set to the oracle's depth plus this.
CALL_DEPTH = 900


def frame_depth() -> int:
    f, d = sys._getframe(1), 0
    while f is not None:
        d, f = d + 1, f.f_back
    return d


CASE_SECONDS = 10


class CaseTimeout(BaseException):
    """Raised by the alarm; a BaseException so that the case's own `except
    Exception` (none in the slice, but cheap insurance) cannot swallow it."""


def _alarm(signum: int, frame: object) -> None:
    raise CaseTimeout


def outcome(src: str, name: str, func: str, args: list) -> str:
    g: dict = {"__name__": "lhl_case"}
    exec(compile(src, name, "exec"), g)
    old = sys.getrecursionlimit()
    # `frame_depth()` frames are below `outcome`'s callee: with this limit the
    # callee is frame `here + 1` and a call nested CALL_DEPTH deep is the last
    # allowed one.
    sys.setrecursionlimit(frame_depth() + CALL_DEPTH)
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(CASE_SECONDS)
    try:
        v = g[func](*args)
    except CaseTimeout:
        return "TIMEOUT"
    except Exception as e:  # noqa: BLE001
        return "EXC " + type(e).__name__
    finally:
        signal.alarm(0)
        sys.setrecursionlimit(old)
    # Outside the try: a failure to print the value is the oracle's, never the
    # program's exception (it ends the oracle, an `error` in the driver).
    return "OK " + render(v)


# Address-space cap for the oracle process: a repetition the interpreter calls
# `resource` must fail fast here (MemoryError) rather than exhaust the machine.
# Such cases are discarded by the driver either way.
MEMORY_CAP = 4 << 30


def main() -> None:
    import resource
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_CAP, MEMORY_CAP))
    check()
    import ast
    path, cases = sys.argv[1], ast.literal_eval(open(sys.argv[2]).read())
    src = open(path).read()
    for func, args in cases:
        print(outcome(src, os.path.basename(path), func, args))


if __name__ == "__main__":
    main()
