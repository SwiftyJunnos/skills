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

"""The results store (tools/README.md): `$LEANSEM_RESULTS/<layer>/<key>`, one
JSON file per result, keyed by a hash of everything the result depends on, so
an entry is either valid or never looked up. Layers: `oracle`, `frontend`,
`lean`. Never key by branch, time or path. Standard library only."""

from __future__ import annotations

import atexit
import functools
import hashlib
import json
import os
import py_compile
import re
import shutil
import sys
import tempfile
import threading
import tomllib

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOT = os.environ.get("LEANSEM_RESULTS", os.path.join(REPO, ".cache", "results"))
LAYERS = ("oracle", "frontend", "lean")


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


@functools.lru_cache(maxsize=None)
def file_hash(path: str) -> str:
    with open(path, "rb") as f:
        return sha256_bytes(f.read())


# Package settings of `lakefile.toml` that cannot change what a Lean run
# computes; every other one is part of a `lean` key.
LAKE_INERT = {
    "name",
    "version",
    "description",
    "keywords",
    "homepage",
    "license",
    "licenseFiles",
    "readmeFile",
    "reservoir",
    "defaultTargets",
    "testDriver",
    "testDriverArgs",
    "lintDriver",
    "lintDriverArgs",
    "lean_exe",
    "lean_lib",
    "require",
}
IMPORT_RE = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)$")


def lean_imports(text: str) -> list[str]:
    """The modules a Lean file's header imports."""
    text = re.sub(r"--[^\n]*", "", text)
    while True:  # block comments nest
        t = re.sub(r"/-(?:(?!/-|-/).)*-/", "", text, flags=re.S)
        if t == text:
            break
        text = t
    mods: list[str] = []
    for line in text.splitlines():
        line = line.strip()
        if not line or line in ("module", "prelude"):
            continue
        m = IMPORT_RE.match(line)
        if m is None:
            break
        mods += m.group(1).split()
    return mods


def glob_matches(glob: str, mod: str) -> bool:
    """Lake's module globs: `M` itself, `M.*` with its submodules, `M.+` its
    submodules only."""
    if glob.endswith(".*"):
        return mod == glob[:-2] or mod.startswith(glob[:-1])
    if glob.endswith(".+"):
        return mod.startswith(glob[:-1])
    return mod == glob


def lean_inputs(root: str, text: str) -> list[object]:
    """What a Lean run of `text` in the Lake project at `root` reads: the
    source of every module of the project in the import closure of `text`'s
    header (by relative path), the `lean_lib` entries of `lakefile.toml` those
    modules belong to, the package's settings that can affect elaboration
    (all but `LAKE_INERT`), the toolchain, and, only when the closure reaches
    a module of a dependency, the `require` entries and `lake-manifest.json`
    (the dependencies' pins)."""
    with open(os.path.join(root, "lakefile.toml"), "rb") as f:
        lake = tomllib.load(f)
    libs = lake.get("lean_lib", [])
    sources: dict[str, str] = {}
    used: dict[str, object] = {}
    deps = False
    todo = lean_imports(text)
    seen: set[str] = set()
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        seen.add(mod)
        lib = next(
            (
                lb
                for lb in libs
                if any(
                    glob_matches(g, mod)
                    for g in lb.get("globs", lb.get("roots", [lb["name"]]))
                )
            ),
            None,
        )
        if lib is None:
            # The toolchain's own libraries are pinned by `lean-toolchain`.
            deps |= mod.split(".")[0] not in ("Init", "Std", "Lean", "Lake")
            continue
        rel = os.path.normpath(
            os.path.join(lib.get("srcDir", "."), *mod.split(".")) + ".lean"
        )
        used[lib["name"]] = lib
        with open(os.path.join(root, rel), "rb") as f:
            src = f.read()
        sources[rel] = sha256_bytes(src)
        todo += lean_imports(src.decode())
    out: list[object] = [
        sorted(sources.items()),
        [used[n] for n in sorted(used)],
        {k: v for k, v in lake.items() if k not in LAKE_INERT},
        file_hash(os.path.join(root, "lean-toolchain")),
    ]
    if deps:
        out += [
            lake.get("require", []),
            file_hash(os.path.join(root, "lake-manifest.json")),
        ]
    return out


def key(*parts: object) -> str:
    """The key of a result: a hash of its inputs (JSON-serialisable values;
    bytes by their hash)."""

    def norm(x: object) -> object:
        if isinstance(x, bytes):
            return {"sha256": sha256_bytes(x)}
        if isinstance(x, (list, tuple)):
            return [norm(y) for y in x]
        if isinstance(x, dict):
            return {str(k): norm(v) for k, v in x.items()}
        return x

    return sha256_bytes(json.dumps(norm(list(parts)), sort_keys=True).encode())


def get(layer: str, k: str) -> dict | None:
    assert layer in LAYERS
    try:
        with open(os.path.join(ROOT, layer, k)) as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def put(layer: str, k: str, value: dict) -> None:
    assert layer in LAYERS
    d = os.path.join(ROOT, layer)
    os.makedirs(d, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=d, prefix=f".{k}.")
    with os.fdopen(fd, "w") as f:
        json.dump(value, f)
    os.replace(tmp, os.path.join(d, k))


FRONTEND_RUNNER = (
    "import os, sys\n"
    "p = os.path.abspath(sys.argv[1])\n"
    "d, n = os.path.dirname(p), os.path.splitext(os.path.basename(p))[0]\n"
    "sys.path[0] = d\n"
    "if not sys.pycache_prefix:\n"
    "  sys.dont_write_bytecode = True\n"
    "m = __import__(n)\n"
    "sys.argv = [p, *sys.argv[2:]]\n"
    "m.main()\n"
)
_PYCACHE_LOCK = threading.Lock()
_PYCACHE_DIR: list[str] = []
_PYCACHE_COMPILED: set[tuple[str, str, int, int]] = set()


def _pycache_prefix() -> str:
    """Process-scoped scratch directory for `PYTHONPYCACHEPREFIX`, always
    outside the repository tree and removed at exit."""
    with _PYCACHE_LOCK:
        if not _PYCACHE_DIR or not os.path.isdir(_PYCACHE_DIR[0]):
            d = tempfile.mkdtemp(prefix="lhl-pycache-")
            atexit.register(shutil.rmtree, d, True)
            _PYCACHE_DIR[:] = [d]
        return _PYCACHE_DIR[0]


def _cfile_for(prefix: str, abs_path: str) -> str:
    rel = os.path.splitdrive(abs_path)[1].lstrip(os.sep)
    stem = os.path.splitext(os.path.basename(rel))[0]
    tag = sys.implementation.cache_tag or "pyc"
    return os.path.join(prefix, os.path.dirname(rel), f"{stem}.{tag}.pyc")


def _precompile_into(prefix: str, path: str) -> None:
    abs_p = os.path.abspath(path)
    try:
        st = os.stat(abs_p)
    except OSError:
        return
    ck = (prefix, abs_p, st.st_mtime_ns, st.st_size)
    with _PYCACHE_LOCK:
        if ck in _PYCACHE_COMPILED:
            return
        cfile = _cfile_for(prefix, abs_p)
        os.makedirs(os.path.dirname(cfile), exist_ok=True)
        try:
            py_compile.compile(abs_p, cfile=cfile, doraise=False)
        except OSError:
            return
        _PYCACHE_COMPILED.add(ck)


def frontend_runner_cmd(frontend: str, args: list[str]) -> list[str]:
    """Command invoking `frontend` via module import (using a scratch
    `PYTHONPYCACHEPREFIX` so the frontend is compiled once rather than per
    subprocess, with zero `__pycache__` written inside the repository). Falls
    back to direct script execution when `frontend`'s stem is not an
    importable `.py` module name."""
    stem, ext = os.path.splitext(os.path.basename(frontend))
    if ext == ".py" and stem.isidentifier():
        return [sys.executable, "-c", FRONTEND_RUNNER, frontend, *args]
    return [sys.executable, frontend, *args]


def is_frontend_runner_cmd(cmd: list[str]) -> bool:
    return len(cmd) >= 4 and cmd[1] == "-c" and cmd[2] == FRONTEND_RUNNER


def frontend_runner_env(frontend: str) -> dict[str, str]:
    """Subprocess environment with `PYTHONPYCACHEPREFIX` pointed at a scratch
    directory holding pre-compiled bytecode for `frontend` and its sibling
    modules."""
    prefix = _pycache_prefix()
    abs_fe = os.path.abspath(frontend)
    fe_dir = os.path.dirname(abs_fe)
    for cand in (
        abs_fe,
        os.path.join(fe_dir, "def_names.py"),
        os.path.join(fe_dir, "..", "..", "..", "Core", "Frontend", "lean_module.py"),
    ):
        if os.path.isfile(cand):
            _precompile_into(prefix, cand)
    env = {k: v for k, v in os.environ.items() if k != "PYTHONDONTWRITEBYTECODE"}
    env["PYTHONPYCACHEPREFIX"] = prefix
    return env
