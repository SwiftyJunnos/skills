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

"""The pinned Hack toolchain (`Languages/Hack/oracle.toml`), shared by the frontend
`hack2lhl.py` and the oracle plug-in `Conformance/oracle/hooks.py`:

- `hhvm()`: the HHVM binary ($LEANSEM_HHVM, default: `hhvm` on PATH), checked by
  its sha1 (cached by path, size, mtime and inode in ~/.cache/leansem-hack);
- `hh_parse()`, `hh_server()`: $LEANSEM_HH_PARSE and $LEANSEM_HH_SERVER (default:
  on PATH), checked by sha1 the same way;
- `parse(path)`: the full-fidelity syntax tree of a file (`hh_parse
  --full-fidelity-json`), decoded; a tree too deep for Python's JSON decoder is
  `TooDeep` (the frontend's rejection);
- `lint(path)`, `typecheck(path)`: HHVM's own compile check (`hhvm -l`) and the
  pinned typechecker (`hh_server --check --no-load` on a fresh root holding
  only the file and an empty `.hhconfig`), each in a fixed environment;
- `schema()`: `hh_parse --schema` (every AST kind, token and trivia kind);
- `builtins()`: the lower-cased names of the pinned HHVM's global builtin
  functions, read by program (`get_defined_functions()['internal']`, run under
  the oracle's flags and environment), cached per binary sha1 and ini.

A toolchain that is not the pin raises `ToolchainError` (the frontend's named
error, exit 1, never a rejection). A pinned tool that fails at run time (no
result within TIMEOUT, killed, a nonzero exit without a verdict, output that does
not decode) raises `ToolFailure` (the frontend's rejection `<tool> failed:
<reason>`, exit 3). Standard library only.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import resource
import shutil
import subprocess
import tempfile
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
HACK = os.path.dirname(HERE)
PIN_FILE = os.path.join(HACK, "oracle.toml")
PIN = tomllib.load(open(PIN_FILE, "rb"))
INI = os.path.join(HACK, "oracle.ini")
CACHE = os.environ.get("LEANSEM_HACK_CACHE", os.path.expanduser("~/.cache/leansem-hack"))
BUILTINS_CACHE = os.path.join(CACHE, "builtins")
TIMEOUT = 120
_NAME_RE = re.compile(r"[a-z_][a-z0-9_]*", re.ASCII)


class ToolchainError(RuntimeError):
    pass


class ToolFailure(Exception):
    """A pinned tool ran and gave no verdict: `tool` failed for `reason`."""

    def __init__(self, tool: str, reason: str):
        super().__init__(f"{tool} failed: {reason}")
        self.tool, self.reason = tool, reason


class TooDeep(Exception):
    pass


def _run(tool: str, cmd: list[str], **kw) -> subprocess.CompletedProcess:
    """`cmd` under TIMEOUT; a timeout or a failure to start (including the
    stack limit's preexec_fn) is a ToolFailure."""
    try:
        return subprocess.run(cmd, capture_output=True, text=True, timeout=TIMEOUT, **kw)
    except subprocess.TimeoutExpired as e:
        raise ToolFailure(tool, f"no result within {TIMEOUT} s") from e
    except (OSError, subprocess.SubprocessError) as e:
        raise ToolFailure(tool, f"could not run: {e}") from e


def _exit(r: subprocess.CompletedProcess) -> str:
    return f"killed by signal {-r.returncode}" if r.returncode < 0 else f"exit {r.returncode}"


def _checked(path: str, sha1: str) -> str:
    """`path` if its sha1 is `sha1` (remembered per path, size, mtime, inode)."""
    try:
        st = os.stat(path)
    except OSError as e:
        raise ToolchainError(f"{path}: {e}") from e
    key = hashlib.sha1(f"{os.path.realpath(path)}|{st.st_size}|{st.st_mtime_ns}|{st.st_ino}".encode()).hexdigest()
    mark = os.path.join(CACHE, "sha1", key)
    if os.path.exists(mark) and open(mark).read() == sha1:
        return path
    h = hashlib.sha1()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 22), b""):
            h.update(chunk)
    if h.hexdigest() != sha1:
        raise ToolchainError(f"{path} has sha1 {h.hexdigest()}, not the pinned {sha1}")
    os.makedirs(os.path.dirname(mark), exist_ok=True)
    with open(mark + ".tmp", "w") as w:
        w.write(sha1)
    os.replace(mark + ".tmp", mark)
    return path


def _tool(var: str, name: str) -> str:
    """The path in environment variable `var`, else `name` on PATH (the bare name
    if absent: `_checked` reports it)."""
    default = shutil.which(name) or name
    return os.path.expanduser(os.environ.get(var) or default)


def hhvm() -> str:
    return _checked(_tool("LEANSEM_HHVM", PIN["binary"]), PIN["binary_sha1"])


def hh_parse() -> str:
    return _checked(_tool("LEANSEM_HH_PARSE", PIN["hh_parse"]), PIN["hh_parse_sha1"])


def hh_server() -> str:
    return _checked(_tool("LEANSEM_HH_SERVER", PIN["hh_server"]), PIN["hh_server_sha1"])


def oracle_env() -> dict[str, str]:
    """HHVM's whole environment: `oracle.toml`'s `env`, nothing inherited."""
    return dict(PIN.get("env", {}))


def hhvm_cmd(path: str) -> list[str]:
    return [hhvm(), "--no-config", "-c", INI, "-vEval.Jit=0", path]


def _big_stack() -> None:
    # hh_parse recurses on nesting; the frontend bounds the nesting lexically
    # first, and gives the parser 1 GiB of stack so a bounded file never crashes it.
    resource.setrlimit(resource.RLIMIT_STACK, (1 << 30, 1 << 30))


def parse(path: str) -> dict:
    r = _run("hh_parse", [hh_parse(), "--full-fidelity-json", path], env={"LC_ALL": "C"},
             preexec_fn=_big_stack)
    if r.returncode != 0:
        raise ToolFailure("hh_parse", f"{_exit(r)}: {r.stderr[-300:]}")
    try:
        tree = json.loads(r.stdout)
    except RecursionError as e:
        raise TooDeep() from e
    except ValueError as e:
        raise ToolFailure("hh_parse", f"output is not JSON ({e})") from e
    if not isinstance(tree, dict):
        raise ToolFailure("hh_parse", "output is not a JSON object")
    if tree.get("version") != PIN["hh_parse_schema"]:
        raise ToolchainError(f"hh_parse schema {tree.get('version')}, not {PIN['hh_parse_schema']}")
    return tree


def schema() -> dict:
    r = _run("hh_parse --schema", [hh_parse(), "--schema"], env={"LC_ALL": "C"})
    if r.returncode != 0:
        raise ToolFailure("hh_parse --schema", f"{_exit(r)}: {r.stderr[-300:]}")
    try:
        s = json.loads(r.stdout)
    except ValueError as e:
        raise ToolFailure("hh_parse --schema", f"output is not JSON ({e})") from e
    if s.get("version") != PIN["hh_parse_schema"]:
        raise ToolchainError(f"hh_parse schema {s.get('version')}, not {PIN['hh_parse_schema']}")
    return s


def lint(path: str) -> tuple[bool, str]:
    """HHVM's compile check: (ok, message). A verdict is "No syntax errors
    detected" with exit 0, or a "Fatal error" with exit 127 (measured); anything
    else is a ToolFailure."""
    r = _run("hhvm -l", [hhvm(), "--no-config", "-c", INI, "-vEval.Jit=0", "-l", path], env=oracle_env())
    out = (r.stdout + r.stderr).strip()
    if r.returncode == 0 and "No syntax errors detected" in out:
        return True, out
    if r.returncode == 127 and "Fatal error" in out:
        return False, out
    raise ToolFailure("hhvm -l", f"{_exit(r)} without a verdict: {out[-300:]}")


def typecheck(src: str) -> tuple[bool, str]:
    """The pinned typechecker on a fresh root holding the program as `prog.hack`:
    (ok, the error lines). Its environment is fixed: an empty hh.conf
    (HH_LOCALCONF_PATH, so /etc/hh.conf and its saved-state settings are not
    read), HH_TEST_MODE, a private HH_TMPDIR and HOME, and a stub `scribe_cat`
    on PATH. A run without a verdict (neither "No errors!" nor an ERROR or WARN
    line) is a ToolFailure."""
    with tempfile.TemporaryDirectory(prefix="lhl-hack-tc-") as d:
        root = os.path.join(d, "root")
        conf = os.path.join(d, "conf")
        tmp = os.path.join(d, "tmp")
        for p in (root, conf, tmp):
            os.mkdir(p)
        open(os.path.join(root, ".hhconfig"), "w").close()
        open(os.path.join(conf, "hh.conf"), "w").close()
        with open(os.path.join(root, "prog.hack"), "w") as w:
            w.write(src)
        # A stub `scribe_cat` on PATH that drains its input, so the
        # typechecker never blocks on one (README, "Oddities").
        stub = os.path.join(d, "bin")
        os.mkdir(stub)
        with open(os.path.join(stub, "scribe_cat"), "w") as w:
            w.write("#!/bin/sh\nexec cat > /dev/null\n")
        os.chmod(os.path.join(stub, "scribe_cat"), 0o755)
        env = {"PATH": stub + ":/usr/bin:/bin", "HOME": d, "LC_ALL": "C", "HH_LOCALCONF_PATH": conf,
               "HH_TMPDIR": tmp, "HH_TEST_MODE": "1"}
        r = _run("hh_server", [hh_server(), "--check", "--no-load", "--max-procs", "1", root], env=env)
    out = r.stdout + r.stderr
    errors = [l for l in out.splitlines() if not l.startswith("[")]
    ok = r.returncode == 0 and "No errors!" in out
    if not ok and not any(l.startswith(("ERROR", "WARN")) for l in errors):
        raise ToolFailure("hh_server", f"{_exit(r)} without a verdict: " + "\n".join(l for l in out.splitlines() if "Unrecognized" not in l and "scribe" not in l.lower())[-300:])
    return ok, "\n".join(l for l in errors if l.strip())


BUILTINS_PROG = """<<__EntryPoint>>
function lhl_builtins(): void {
  foreach (\\get_defined_functions()['internal'] as $f) { echo $f . "\\n"; }
  echo "LHL-END\\n";
}
"""
_builtins: frozenset[str] | None = None


def builtins() -> frozenset[str]:
    """The pinned HHVM's builtin functions in the global namespace and directly
    in `HH` (auto-imported: `HH\\invariant` is `invariant`), by their last name,
    lower-cased (function names are case-insensitive): a user function of one
    of the global names passes the typechecker for some (e.g. `is_array`, `_`)
    but HHVM fatals "Cannot redeclare". Read by program and cached (by the binary's sha1 and the ini's
    hash); a run without the list is a ToolFailure."""
    global _builtins
    if _builtins is not None:
        return _builtins
    key = hashlib.sha1((PIN["binary_sha1"] + "|" + hashlib.sha1(open(INI, "rb").read()).hexdigest()
                        + "|" + BUILTINS_PROG).encode()).hexdigest()
    mark = os.path.join(BUILTINS_CACHE, key)
    if os.path.exists(mark):
        names = open(mark).read().split()
    else:
        with tempfile.TemporaryDirectory(prefix="lhl-hack-bi-") as d:
            prog = os.path.join(d, "builtins.hack")
            with open(prog, "w") as w:
                w.write(BUILTINS_PROG)
            r = _run("hhvm builtins", hhvm_cmd(prog), env=oracle_env(), cwd=d)
        lines = r.stdout.splitlines()
        if r.returncode != 0 or not lines or lines[-1] != "LHL-END" or r.stderr.strip():
            raise ToolFailure("hhvm builtins", f"{_exit(r)} without the list: {(r.stdout + r.stderr)[-300:]}")
        names = sorted({n for n in (l.lower().removeprefix("hh\\") for l in lines[:-1]) if "\\" not in n})
        if not names or not all(_NAME_RE.fullmatch(n) for n in names):
            raise ToolFailure("hhvm builtins", "a name outside [a-z0-9_] in the list")
        os.makedirs(BUILTINS_CACHE, exist_ok=True)
        with open(mark + ".tmp", "w") as w:
            w.write("\n".join(names) + "\n")
        os.replace(mark + ".tmp", mark)
    _builtins = frozenset(names)
    return _builtins


def version() -> str:
    r = subprocess.run([hhvm(), "--version"], capture_output=True, text=True, timeout=TIMEOUT,
                       env=oracle_env(), check=True)
    return r.stdout.splitlines()[0].strip()
