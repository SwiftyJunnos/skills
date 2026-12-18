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

"""Per-declaration time of one Lean module: which theorem makes a build slow.

Usage: lean-profile.py PROJECT MODULE|FILE [--threshold-ms N] [--top N] [--no-guard]
  PROJECT   the Lake project (the .code-proof/flight/ directory)
  MODULE    e.g. ProofsLib.Fifo, or a .lean file below PROJECT
  N         declarations under N ms are not reported (default 100)

Runs `lake env lean -DElab.async=false -Dtrace.profiler=true FILE` in PROJECT, through the
skill's memguard.sh beside this script (--no-guard skips it), and reads Lean's top-level
`[Elab.command] [seconds]` lines: one per declaration, elaboration and kernel checking together
(Elab.async=false keeps the proof inside its command). Writes
PROJECT/.telemetry/profile/MODULE.json and prints the slowest declarations.

Build the module's imports first (`lake build`); this elaborates only the one file.
Exit status: Lean's, or 2 on bad arguments.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import time
from datetime import UTC, datetime
from pathlib import Path
from typing import Any

SCRIPTS = Path(__file__).resolve().parent
MEMGUARD = SCRIPTS / "memguard.sh"
sys.path.insert(0, str(SCRIPTS))
from lean_decls import lean_index, module_of  # noqa: E402

TOP = re.compile(r"^\[Elab\.command\] \[([\d.]+)\] \S*\s*(.*)$")
HEAD = re.compile(
    r"(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|example)"
    r"\s*([^\s(:{\[]*)"
)


def resolve(proj: Path, target: str) -> Path | None:
    p = proj / target
    if target.endswith(".lean") and p.is_file():
        return p
    rel = Path(*target.split(".")).with_suffix(".lean")
    for c in (proj / rel, proj / "pinned" / rel):
        if c.is_file():
            return c
    return None


def parse(out: str, file_decls: list[dict[str, Any]]) -> tuple[list[dict[str, Any]], float]:
    """Declarations with their seconds, full names resolved through the file's index."""
    decls: list[dict[str, Any]] = []
    total = 0.0
    used: set[str] = set()
    lines = out.splitlines()
    for i, line in enumerate(lines):
        m = TOP.match(line)
        if not m:
            continue
        secs = float(m.group(1))
        total += secs
        head = m.group(2)
        if head.startswith("/-"):  # a doc comment heads the command; the declaration follows it
            j = i
            while j < len(lines) and "-/" not in lines[j]:
                j += 1
            head = lines[j + 1].strip() if j + 1 < len(lines) else ""
        h = HEAD.match(head)
        if not h:
            continue
        kind, short = h.group(1), h.group(2)
        cands = (
            [
                e
                for e in file_decls
                if (e["name"] == short or e["name"].endswith("." + short)) and e["name"] not in used
            ]
            if short
            else []
        )
        e = cands[0] if cands else None
        if e:
            used.add(e["name"])
        decls.append(
            {
                "name": e["name"] if e else (short or kind),
                "kind": kind,
                "line": e["line"] if e else None,
                "seconds": round(secs, 3),
            }
        )
    decls.sort(key=lambda d: -d["seconds"])
    return decls, round(total, 3)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("project")
    ap.add_argument("target")
    ap.add_argument("--threshold-ms", type=int, default=100)
    ap.add_argument("--top", type=int, default=15)
    ap.add_argument("--no-guard", action="store_true")
    a = ap.parse_args()
    proj = Path(a.project).resolve()
    f = resolve(proj, a.target)
    if not (proj / "lakefile.toml").is_file() and not (proj / "lakefile.lean").is_file():
        print(f"lean-profile: {proj} is not a Lake project", file=sys.stderr)
        return 2
    if f is None:
        print(f"lean-profile: no file for {a.target} in {proj}", file=sys.stderr)
        return 2
    rel = f.relative_to(proj)
    module = module_of(rel)
    cmd = [
        "lake",
        "env",
        "lean",
        "-DElab.async=false",
        "-Dtrace.profiler=true",
        f"-Dtrace.profiler.threshold={a.threshold_ms}",
    ]
    threads = os.environ.get("LEAN_NUM_THREADS") or os.environ.get("MEMGUARD_THREADS")
    if threads:
        cmd += ["-j", threads]
    cmd.append(str(rel))
    if MEMGUARD.is_file() and not a.no_guard:
        cmd = ["bash", str(MEMGUARD), *cmd]
    print(f"lean-profile: {' '.join(cmd)}", file=sys.stderr, flush=True)
    t0 = time.time()
    p = subprocess.run(cmd, cwd=proj, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    wall = time.time() - t0
    file_decls = [e for e in lean_index(proj).values() if e["file"] == rel.as_posix()]
    decls, total = parse(p.stdout, file_decls)
    errors = [ln for ln in p.stdout.splitlines() if re.match(r"^\S+\.lean:\d+:\d+: error", ln)]
    out_dir = proj / ".telemetry" / "profile"
    out_dir.mkdir(parents=True, exist_ok=True)
    ign = proj / ".telemetry" / ".gitignore"
    if not ign.exists():
        ign.write_text(
            "# Local measurements (scripts/lean-profile.py); not part of the project.\n*\n"
        )
    rec = {
        "module": module,
        "file": rel.as_posix(),
        "t": datetime.now(UTC).isoformat(timespec="seconds"),
        "wall_s": round(wall, 1),
        "elab_s": total,
        "rc": p.returncode,
        "threshold_ms": a.threshold_ms,
        "errors": errors[:20],
        "decls": decls,
    }
    (out_dir / f"{module}.json").write_text(json.dumps(rec, indent=1) + "\n")
    print(
        f"lean-profile: {module}: {wall:.1f}s wall, {total:.1f}s in declarations over "
        f"{a.threshold_ms} ms, exit {p.returncode} -> {out_dir / (module + '.json')}"
    )
    for d in decls[: a.top]:
        print(
            f"  {d['seconds']:9.2f}s  {d['kind']:8} {d['name']}"
            + (f"  ({rel}:{d['line']})" if d["line"] else "")
        )
    if not decls and p.returncode:
        print(p.stdout[-3000:], file=sys.stderr)
    for e in errors[:5]:
        print(f"  {e}", file=sys.stderr)
    return p.returncode


if __name__ == "__main__":
    sys.exit(main())
