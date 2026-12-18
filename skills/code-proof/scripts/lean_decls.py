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

"""Scan Lean files for top-level declarations, scopes, and module names.

Shared by scripts/lean-profile.py and scripts/backfill-history.py so neither depends on a web UI
package. Standard library only (Python 3.11+).
"""

import re
import stat
from collections.abc import Iterator
from pathlib import Path
from typing import Any

SKIP_DIRS = {".lake", ".git", "node_modules", "__pycache__", ".telemetry"}

DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?"
    r"(?:(?:public|private|protected|noncomputable|partial|unsafe|nonrec)[ \t]+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)"
    r"[ \t]+([^\s(:{\[]+)",
    re.M,
)
SCOPE = re.compile(r"^[ \t]*(namespace|section|end)\b[ \t]*([^\s-]*)", re.M)


def strip_comments(src: str) -> str:
    """Replace Lean block and line comments with spaces while keeping line numbers intact."""
    src = re.sub(r"/-.*?-/", lambda m: re.sub(r"[^\n]", " ", m.group(0)), src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def lean_files(proj: Path) -> Iterator[tuple[Path, Path]]:
    for p in sorted(proj.rglob("*.lean")):
        rel = p.relative_to(proj)
        if (
            not SKIP_DIRS.intersection(rel.parts)
            and rel.as_posix() != "pinned/Pinned/Solution.lean"
        ):
            yield p, rel


def module_of(rel: Path) -> str:
    parts = list(rel.with_suffix("").parts)
    if parts[:1] == ["pinned"]:
        parts = parts[1:]
    return ".".join(parts)


def file_decls(src: str, rel: Path) -> list[dict[str, Any]]:
    """Declarations of one Lean file, in order: {name, file, line, kind, module}."""
    out: list[dict[str, Any]] = []
    code = strip_comments(src)
    events = [(m.start(), "scope", m) for m in SCOPE.finditer(code)]
    events += [(m.start(), "decl", m) for m in DECL.finditer(code)]
    stack: list[tuple[str, str]] = []
    for pos, what, m in sorted(events, key=lambda e: e[0]):
        if what == "scope":
            kw, name = m.group(1), m.group(2)
            if kw in ("namespace", "section"):
                stack.append((kw, name))
            elif stack:
                stack.pop()
            continue
        kind, name = m.group(1), m.group(2)
        ns = ".".join(n for k, n in stack if k == "namespace" and n)
        full = (
            name[len("_root_.") :]
            if name.startswith("_root_.")
            else (f"{ns}.{name}" if ns else name)
        )
        line = code.count("\n", 0, pos) + 1
        out.append(
            {
                "name": full,
                "file": rel.as_posix(),
                "line": line,
                "kind": kind,
                "module": module_of(rel),
            }
        )
    return out


def lean_index(proj: Path, root: Path | None = None) -> dict[str, dict[str, Any]]:
    """Full name -> {file, line, kind, module} for a project's Lean declarations."""
    inside = (root or proj).resolve()
    index: dict[str, dict[str, Any]] = {}
    for path, rel in lean_files(proj):
        try:
            st = path.lstat()
            if stat.S_ISLNK(st.st_mode) and not path.resolve().is_relative_to(inside):
                continue
            entries = file_decls(path.read_text(errors="replace"), rel)
        except OSError:
            continue
        for e in entries:
            index.setdefault(e["name"], e)
    return index
