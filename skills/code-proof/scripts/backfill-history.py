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

"""Rebuild a project's status-history.jsonl from its version history, for progress over time.

Usage: backfill-history.py PROJECT --revs REVS [--vcs git|sl] [--paths DIR...] [--dry-run]
  PROJECT  the verification project (the directory holding obligations.toml)
  REVS     the versions to replay, oldest first after sorting by commit time:
           git: anything `git log` takes (`main`, `A..B`, several refs);
           sl:  a revset (`allpredecessors(.)`, `::.`); hidden versions are read too
  DIR      subdirectories of PROJECT that hold the theorems (default: all of it); naming them
           skips vendored sources

status.py appends one history line per Lean probe, so a project that adopted it late has no
history before that. This replays the versions instead: for each one it reads the project's
.lean files (only those that changed since the previous version) and counts an obligation of
today's obligations.toml as proved when every theorem it names is declared in that version
with no `sorry` or `admit` in its body. That is a source-level reading, not a Lean probe:
axioms beyond Lean's three are not seen, and a theorem resting on a lemma that has a `sorry`
still counts. It suits histories whose versions all passed a build that rejects `sorry` (a
landing gate); say which in the log.

Theorems a macro generates (`derive_lift x as x_code`) have no `theorem` line to read. When the
history file has a probe line, the theorems its newest probe found proved but the newest version's
sources do not show are counted, in every version, where their name occurs as a word; the summary
says how many obligations that concerned.

Writes PROJECT/status-history.jsonl: the lines status.py wrote are kept, earlier backfilled
lines are replaced, and every line is sorted by time. A backfilled line is
`{"t": ..., "proved": [...], "source": "backfill", "rev": ...}`.
--dry-run prints the lines instead. Reads the version history through git or sl (Sapling);
no Lean. Exit 0, or 2 on bad arguments or an unreadable history.
"""

import argparse
import json
import re
import subprocess
import sys
import tempfile
from collections.abc import Iterable
from pathlib import Path
from typing import Any

SCRIPTS = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS))
import tomllib  # noqa: E402
from datetime import UTC, datetime  # noqa: E402

from lean_decls import DECL, SCOPE, strip_comments  # noqa: E402

UNPROVED = re.compile(r"\bsorry\b|\badmit\b")


def run(cmd: list[str], cwd: str | Path, check: bool = True) -> subprocess.CompletedProcess[str]:
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, errors="replace")
    if check and p.returncode:
        sys.exit(f"backfill-history: {' '.join(cmd)}: {p.stderr.strip()[:500]}")
    return p


class Git:
    def __init__(self, path: Path) -> None:
        self.root = Path(run(["git", "rev-parse", "--show-toplevel"], path).stdout.strip())

    def revs(self, spec: str) -> list[tuple[str, ...]]:
        out = run(["git", "log", "--format=%H%x09%cI", *spec.split()], self.root).stdout
        return [tuple(line.split("\t")) for line in out.splitlines() if "\t" in line]

    def files(self, rev: str, sub: str) -> list[str]:
        return run(["git", "ls-tree", "-r", "--name-only", rev, "--", sub], self.root).stdout.split(
            "\n"
        )

    def changed(self, a: str, b: str, sub: str) -> list[str]:
        return run(["git", "diff", "--name-only", a, b, "--", sub], self.root).stdout.split("\n")

    def cat(self, rev: str, paths: list[str]) -> dict[str, str | None]:
        """path -> contents at rev (None if absent), through one `git cat-file --batch`."""
        req = "".join(f"{rev}:{p}\n" for p in paths).encode()
        out = subprocess.run(
            ["git", "cat-file", "--batch"],
            cwd=self.root,
            input=req,
            capture_output=True,
            check=True,
        ).stdout
        res: dict[str, str | None] = {}
        pos = 0
        for p in paths:
            nl = out.index(b"\n", pos)
            head = out[pos:nl].split()
            if len(head) == 3 and head[1] == b"blob":
                size = int(head[2])
                res[p] = out[nl + 1 : nl + 1 + size].decode(errors="replace")
                pos = nl + 1 + size + 1
            else:
                res[p], pos = None, nl + 1
        return res


class Sl:
    def __init__(self, path: Path) -> None:
        self.root = Path(run(["sl", "root"], path).stdout.strip())

    def revs(self, spec: str) -> list[tuple[str, ...]]:
        out = run(
            ["sl", "log", "--hidden", "-r", spec, "-T", "{node}\t{date|rfc3339date}\n"], self.root
        ).stdout
        return [tuple(line.split("\t")) for line in out.splitlines() if "\t" in line]

    def files(self, rev: str, sub: str) -> list[str]:
        return run(
            ["sl", "files", "--hidden", "-r", rev, f"glob:{sub}/**.lean"], self.root, check=False
        ).stdout.split("\n")

    def changed(self, a: str, b: str, sub: str) -> list[str]:
        return run(
            ["sl", "status", "--hidden", "-n", "--rev", a, "--rev", b, sub], self.root
        ).stdout.split("\n")

    def cat(self, rev: str, paths: list[str]) -> dict[str, str | None]:
        """path -> contents at rev (None if absent), through `sl cat -o` in batches."""
        res: dict[str, str | None] = {}
        with tempfile.TemporaryDirectory() as tmp:
            for i in range(0, len(paths), 200):
                batch = paths[i : i + 200]
                run(
                    ["sl", "cat", "--hidden", "-r", rev, "-o", f"{tmp}/%p", *batch],
                    self.root,
                    check=False,
                )
                for p in batch:
                    f = Path(tmp, p)
                    res[p] = f.read_text(errors="replace") if f.is_file() else None
        return res


def proved_theorems(src: str) -> set[str]:
    """Full names of the theorems a file declares with no sorry or admit in their bodies."""
    code = strip_comments(src)
    events = sorted(
        [(m.start(), "scope", m) for m in SCOPE.finditer(code)]
        + [(m.start(), "decl", m) for m in DECL.finditer(code)],
        key=lambda e: e[0],
    )
    out: set[str] = set()
    stack: list[tuple[str, str]] = []
    for i, (_pos, what, m) in enumerate(events):
        if what == "scope":
            if m.group(1) in ("namespace", "section"):
                stack.append((m.group(1), m.group(2)))
            elif stack:
                stack.pop()
            continue
        if m.group(1) not in ("theorem", "lemma"):
            continue
        end = events[i + 1][0] if i + 1 < len(events) else len(code)
        if UNPROVED.search(code[m.end() : end]):
            continue
        name = m.group(2)
        ns = ".".join(n for k, n in stack if k == "namespace" and n)
        out.add(
            name[len("_root_.") :]
            if name.startswith("_root_.")
            else (f"{ns}.{name}" if ns else name)
        )
    return out


def obligations(proj: Path) -> dict[str, list[str]]:
    """Obligation name -> its theorems (pinned, prop and fn entries of obligations.toml)."""
    data = tomllib.loads((proj / "obligations.toml").read_text())
    out: dict[str, list[str]] = {}
    for kind in ("pinned", "prop", "fn"):
        for it in data.get(kind, []):
            th = it.get("theorem")
            out[it["name"]] = [th] if isinstance(th, str) else list(th or [])
    return out


def iso_utc(t: str) -> str:
    return (
        datetime.fromisoformat(t.replace("Z", "+00:00"))
        .astimezone(UTC)
        .isoformat(timespec="seconds")
    )


WORD = re.compile(r"[\w.']+")


def replay(
    vcs: Git | Sl,
    subs: list[str],
    revs: list[tuple[str, ...]],
    obl: dict[str, list[str]],
    probed: Iterable[str] = frozenset(),
) -> tuple[list[dict[str, Any]], set[str]]:
    """One history line per version: the obligations proved at it. A theorem of `probed` (proved
    by the newest probe) that the parser does not see at the last version counts where its last
    name component occurs as a word."""
    by_file: dict[str, set[str]] = {}
    words: dict[str, set[str]] = {}
    texts: list[set[str]] = []
    lines: list[dict[str, Any]] = []
    prev: str | None = None
    short = {t.rsplit(".", 1)[-1] for ths in obl.values() for t in ths}
    for rev, t in revs:
        paths: list[str] = []
        for sub in subs:
            paths += vcs.files(rev, sub) if prev is None else vcs.changed(prev, rev, sub)
        paths = sorted({p for p in paths if p.endswith(".lean")})
        for path, src in vcs.cat(rev, paths).items() if paths else ():
            if src is None:
                by_file.pop(path, None)
                words.pop(path, None)
            else:
                by_file[path] = proved_theorems(src)
                words[path] = {
                    w.rsplit(".", 1)[-1] for w in WORD.findall(strip_comments(src))
                } & short
        have = set().union(*by_file.values()) if by_file else set()
        texts.append(set().union(*words.values()) if words else set())
        lines.append({"t": iso_utc(t), "have": have, "source": "backfill", "rev": rev})
        prev = rev
    invisible = {t for ths in (obl[n] for n in probed if n in obl) for t in ths} - lines[-1]["have"]
    for line, ws in zip(lines, texts, strict=True):
        have = line.pop("have") | {t for t in invisible if t.rsplit(".", 1)[-1] in ws}
        line["proved"] = sorted(n for n, ths in obl.items() if ths and all(t in have for t in ths))
        line["t"], line["source"], line["rev"] = line.pop("t"), line.pop("source"), line.pop("rev")
    return lines, invisible


def main() -> None:
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    ap.add_argument("project")
    ap.add_argument("--revs", required=True)
    ap.add_argument("--vcs", choices=("git", "sl"), default="git")
    ap.add_argument(
        "--paths",
        nargs="+",
        default=["."],
        help="subdirectories of PROJECT holding the theorems (default: all of it)",
    )
    ap.add_argument("--dry-run", action="store_true")
    a = ap.parse_args()
    proj = Path(a.project).resolve()
    if not (proj / "obligations.toml").is_file():
        print(f"backfill-history: {proj}/obligations.toml missing", file=sys.stderr)
        sys.exit(2)
    vcs = (Git if a.vcs == "git" else Sl)(proj)
    base = proj.relative_to(vcs.root.resolve()).as_posix()
    subs = [(Path(base) / p).as_posix() if base else p for p in a.paths]
    revs = sorted(vcs.revs(a.revs), key=lambda r: iso_utc(r[1]))
    if not revs:
        print(f"backfill-history: no versions in {a.revs!r}", file=sys.stderr)
        sys.exit(2)
    hist = proj / "status-history.jsonl"
    kept: list[dict[str, Any]] = []
    if hist.is_file():
        for raw in hist.read_text().splitlines():
            try:
                d = json.loads(raw)
            except ValueError:
                continue
            if d.get("source") != "backfill":
                kept.append(d)
    probed = set(max(kept, key=lambda d: d.get("t", ""))["proved"]) if kept else set()
    lines, invisible = replay(vcs, subs, revs, obligations(proj), probed)
    if a.dry_run:
        for line in lines:
            print(json.dumps(line, separators=(",", ":")))
        return
    merged = sorted(kept + lines, key=lambda d: d.get("t", ""))
    hist.write_text("".join(json.dumps(d, separators=(",", ":")) + "\n" for d in merged))
    first, last = lines[0], lines[-1]
    print(
        f"backfill-history: {len(lines)} versions, {first['t']} ({len(first['proved'])} proved) "
        f"to {last['t']} ({len(last['proved'])} proved); "
        f"{len(invisible)} theorems found by name only (generated by macros); "
        f"{len(kept)} probe lines kept -> {hist}"
    )
    if probed and set(last["proved"]) != probed:
        print(
            f"backfill-history: the newest version differs from the newest probe: "
            f"{len(set(last['proved']) - probed)} proved only in the sources, "
            f"{len(probed - set(last['proved']))} only by the probe",
            file=sys.stderr,
        )


if __name__ == "__main__":
    main()
