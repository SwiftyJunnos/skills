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

"""Derive proof progress from Lean, never from what anyone says is done.

Reads PROJECT/obligations.toml (written in step 3, the survey), asks Lean for the axioms of
every named theorem in one probe, and writes PROJECT/STATUS.md: a summary line, a Mermaid
graph (green = proved with Lean's three axioms only), the open decisions from DECISIONS.md,
and the table behind the graph. A sorry anywhere below a theorem reaches it as sorryAx, so a
node is green only when its whole proof is.

Before any theorem exists (steps 3-4) it also counts the survey's functions found in the
translation: a [[fn]] is translated when a module under Translated/ (or the directories the
top-level `translated_dirs` lists) defines a function named its `translated` key (default: its
`name`), as frontends emit it (`name := "f"`).

Optional levels between the two: a [[prop]] is an intermediate theorem (the property on the
models, a composition lemma) with the functions it `uses` and the props it `needs`; a [[pinned]]
may `needs` props too. An [[assumption]] is code that is not translated (an environment
contract, a model of a dependency, an over-approximation); a [[fn]] names the ones it rests on
in `assumes`, and so may a [[prop]] or [[pinned]] (a premise of its statement). Assumptions are
drawn, never probed: no kernel checks them (TRUST.md).

The headline is the share of pinned statements Lean proves, split by what each proof rests on
(trust.py): every assumption in its closure reviewed, enforced or proved, or some agent-reviewed,
unreviewed or unknown. An [[assumption]] says its review in `status`, one explicit word
(unreviewed, agent-reviewed, reviewed, enforced, proved, unknown; the original text in
`status_detail`), or inherits it from the TRUST.md row named by `covered_by`; any other text
counts as unknown. "reviewed" counts only with `reviewed_by`, `reviewed_on` (a date) and
`review_evidence`: a named human's review; without them it is unreviewed (status.py says how
many). A review by an agent is agent-reviewed. Any entry may say `scope = "out"`: out-of-scope
pinned statements are not counted in the headline. Any entry may also carry `scope_note`, one
line on what its result covers (say, the code revision a translation was made from): STATUS.md
appends it to the entry's row as `; scope: <note>` and STATUS.json gives it as `scope_note`; it
changes no count, and entries without one are rendered as before. [[prop]] entries are helper
lemmas and count apart. A [[pinned]], [[prop]] or [[fn]] may say `track = "<name>"` (untagged
entries form a default track), and `[headline] primary = "<name>"` makes the headline that
track's pinned statements; every other track gets a line of its own.

The summary line leads with the completion of the primary track (trust.py): the share of its
obligations done, every obligation counting once (its pinned statements, helper lemmas and
functions proved, its functions translated, the assumptions under them settled), with each
part's count and the clean pinned statements beside it.

Beside STATUS.md it writes STATUS.json (the same data, for tools) and appends one line to
status-history.jsonl (time, proved names, translated functions, settled assumptions, counts)
after every probe, so progress over time can be charted from the history. Commit all
three with the proofs.

A function proved once per configuration (ILP32 and LP64, two builds) lists every theorem:
`theorem = ["P.Ts64.f_eq", "P.Ts32.f_eq"]`; it is proved when all of them are. Statements in
pinned/Pinned/Challenge.lean that no [[pinned]] entry names (by `theorem`, i.e. the
`-- proved-in:` namespace plus the name) are tracked too, as pinned entries with no `uses`, so
the pinned count matches what pin-check.sh checks.

Usage: status.py PROJECT_DIR [--no-lean]
  --no-lean  skip the probe and write nothing: print the summary (survey, translated, open
             decisions, the last probe's line from STATUS.md). Seconds; the human's view
             (scripts/status.sh adds what runs and the tail of LOG.md).
Exit 0 on success, 2 on a malformed obligations.toml, 3 if the probe could not run.
Run it after `lake build` (check.sh does): the probe imports the built modules. The probe
prints a heartbeat to stderr every STATUS_HEARTBEAT_S seconds (default 60) while it runs.
"""

import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
from collections.abc import Iterable
from pathlib import Path
from typing import Any, NoReturn

# Before anything that needs 3.11, so an older python3 gets this line, not a traceback.
if sys.version_info < (3, 11):  # noqa: UP036 (an older python3 must reach this line)
    sys.exit(
        f"status.py needs Python 3.11+ (for tomllib); this is Python {sys.version.split()[0]} "
        f"({sys.executable}). Run it with a newer python3, e.g. /usr/local/bin/python3 or "
        "python3.11."
    )
from datetime import UTC, datetime

sys.path.insert(0, str(Path(__file__).resolve().parent))
import obligations  # the loader and its checks
import trust  # the headline, assumption status and groups

PROBE_TIMEOUT_S = 1800
SLOW_PROBE_S = 300  # above this, status.py points to references/proofs.md ("A slow status probe")
# above this STATUS.md has the table only: a larger Mermaid graph is unreadable
MAX_GRAPH_NODES = 400

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
STATES = {
    "proved": ("proved", "#2e7d32", "#fff"),
    "sorry": ("sorry", "#f9a825", "#000"),
    "axiom": ("extra axiom", "#c62828", "#fff"),
    "missing": ("missing", "#9e9e9e", "#000"),
    "unchecked": ("unchecked", "#e0e0e0", "#000"),
    "assumption": ("assumption (not checked)", "#6a1b9a", "#fff"),
}


def fail(code: int, msg: str) -> NoReturn:
    print(f"status: {msg}", file=sys.stderr)
    sys.exit(code)


def load(proj: Path) -> obligations.Obligations:
    """obligations.toml, checked by obligations.py (the loader the UI shares), with the
    challenge's statements that no [[pinned]] names; exit 2 on its first error."""
    ob = obligations.load(proj)
    if ob.errors:
        fail(2, ob.errors[0])
    return ob


def worst(states: list[str]) -> str:
    """One state for several theorems: proved only if all are; else the worst one."""
    for s in ("axiom", "sorry", "missing", "unchecked"):
        if s in states:
            return s
    return "proved"


def run_probe(proj: Path, f: Path) -> tuple[str, int]:
    """`lake env lean F`: its output and exit status, with a heartbeat on stderr; a timeout
    kills the whole group (lean too)."""
    beat = int(os.environ.get("STATUS_HEARTBEAT_S", "60"))
    # The lean binary ignores LEAN_NUM_THREADS (memguard sets it for Lake); -j bounds it.
    threads = os.environ.get("LEAN_NUM_THREADS")
    jobs = ["-j", threads] if threads else []
    try:
        # each name the imports do not declare is one error; Lean stops after maxErrors (100)
        p = subprocess.Popen(
            ["lake", "env", "lean", *jobs, "-DmaxErrors=1000000", str(f)],
            cwd=proj,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )
    except OSError as e:
        fail(3, f"probe did not run: {e}")
    start = time.monotonic()
    while True:
        try:
            out, _ = p.communicate(timeout=beat)
            return out, p.wait()
        except subprocess.TimeoutExpired:
            elapsed = int(time.monotonic() - start)
            if elapsed >= PROBE_TIMEOUT_S:
                os.killpg(p.pid, signal.SIGKILL)
                p.communicate()
                fail(3, f"probe did not finish in {PROBE_TIMEOUT_S}s")
            print(
                f"status: Lean probe running, {elapsed}s elapsed (pid {p.pid})",
                file=sys.stderr,
                flush=True,
            )


def translated(
    proj: Path, fns: list[dict[str, Any]], dirs: Iterable[str] = ("Translated",)
) -> set[str]:
    """Names of the [[fn]] entries whose function a module under Translated/ (or `dirs`)
    defines."""
    defined: set[str] = set()
    for d in dirs:
        root = proj / d
        for f in sorted(root.rglob("*.lean")) if root.is_dir() else []:
            text = f.read_text(errors="replace")
            defined.update(re.findall(r'\bname\s*:=\s*"((?:[^"\\]|\\.)*)"', text))
    return {fn["name"] for fn in fns if fn.get("translated", fn["name"]) in defined}


CLASH = re.compile(r"import (\S+) failed, environment already contains")
NOT_FOUND = re.compile(r"error(?:\([\w.]+\))?: Unknown constant")
# A Lean error diagnostic: `FILE:LINE:COL: error: ...` or `error(name): ...` at a line's start;
# not the word "error" elsewhere (a theorem named `error`, say).
DIAGNOSTIC = re.compile(r"^(?:.*?:\d+:\d+: )?error(?:\([\w.]+\))?:")


def probe_once(proj: Path, imports: list[str], theorems: list[str]) -> tuple[str, int]:
    src = "".join(f"import {m}\n" for m in imports)
    src += "".join(f"#print axioms {t}\n" for t in theorems)
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "Status.lean"
        f.write_text(src)
        return run_probe(proj, f)


def probe_groups(
    proj: Path, imports: list[str], theorems: list[str]
) -> tuple[str, list[list[str]]]:
    """Lean's answers for every theorem. All modules are imported at once when they load together;
    two modules whose closures declare the same name (a local notation, a helper) cannot, so a
    group that clashes is split in halves until each part loads, and each group probes only the
    theorems not found before."""
    groups = [list(imports)]
    outs: list[str] = []
    todo = list(theorems)
    i = 0
    while i < len(groups) and todo:
        out, code = probe_once(proj, groups[i], todo)
        if re.search(r"unknown module prefix|object file .* does not exist|unknown package", out):
            fail(3, "probe could not import the modules; run lake build first\n" + out[:2000])
        if CLASH.search(out):
            g = groups[i]
            if len(g) == 1:
                fail(3, "probe could not import the modules\n" + out[:2000])
            groups[i : i + 1] = [g[: len(g) // 2], g[len(g) // 2 :]]
            continue
        diagnostics = [line for line in out.splitlines() if DIAGNOSTIC.match(line)]
        errors = [line for line in diagnostics if not NOT_FOUND.search(line)]
        if errors:
            fail(3, "probe failed\n" + "\n".join(errors[:20]))
        # Lean exits 1 when a theorem is unknown; any other failure leaves no diagnostic.
        if code != 0 and (code < 0 or not diagnostics):
            fail(3, f"probe failed: lean exited with status {code}\n" + out[-2000:])
        outs.append(out)
        flat = " ".join(out.split())
        todo = [t for t in todo if f"'{t}' d" not in flat]
        i += 1
    return " ".join(outs), [g for g in groups if g]


def probe(proj: Path, imports: list[str], theorems: list[str]) -> dict[str, tuple[str, list[str]]]:
    """Map each theorem to proved / sorry / axiom / missing, plus the offending axioms."""
    out, groups = probe_groups(proj, imports, theorems)
    if len(groups) > 1:
        print(
            f"status: probed in {len(groups)} import groups (modules that cannot be imported "
            f"together)",
            file=sys.stderr,
        )
    # Lean answers `'Name' does not depend on any axioms` or `'Name' depends on axioms: [..]`
    # (the list may wrap); an unknown name is an error with no such line, so it is missing.
    flat = " ".join(out.split())
    result: dict[str, tuple[str, list[str]]] = {}
    for t in theorems:
        q = re.escape(f"'{t}'")
        if re.search(q + r" does not depend on any axioms", flat):
            result[t] = ("proved", [])
            continue
        m = re.search(q + r" depends on axioms: \[([^\]]*)\]", flat)
        if not m:
            result[t] = ("missing", [])
            continue
        ax = [a.strip() for a in m.group(1).split(",") if a.strip()]
        extra = [a for a in ax if a not in STD_AXIOMS]
        if not extra:
            result[t] = ("proved", [])
        elif extra == ["sorryAx"]:
            result[t] = ("sorry", [])
        else:
            result[t] = ("axiom", [a for a in extra if a != "sorryAx"] or extra)
    return result


def decisions(proj: Path) -> list[tuple[str, ...]]:
    """Open entries of DECISIONS.md: headings `## D<n> [open] question`."""
    path = proj / "DECISIONS.md"
    if not path.exists():
        return []
    pat = re.compile(r"^##\s+(D\d+)\s+\[open\]\s*(.*)$")
    text = re.sub(r"<!--.*?-->", "", path.read_text(), flags=re.S)  # the template's example
    return [m.groups() for line in text.splitlines() if (m := pat.match(line))]


def label(name: str) -> str:
    return name.replace('"', "'")


def scope_note(it: dict[str, Any]) -> str:
    """The entry's `scope_note` on one line (obligations.py checks it), or "" when it has none."""
    note: object = it.get("scope_note")
    return " ".join(note.split()) if isinstance(note, str) else ""


def node_id(name: str) -> str:
    return "n_" + re.sub(r"\W", "_", name)


def own_label(proj: str | Path) -> str:
    """The name of the project's own code in the assumption groups: the directory that holds
    the project (the repository's directory for a .code-proof/flight, or a pre-rename .antony/flight
    or .lhl project)."""
    p = Path(proj).resolve()
    if p.name == "flight" and p.parent.name in (".code-proof", ".antony"):
        return p.parent.parent.name or "own code"
    return (p.parent.name if p.name == ".lhl" else p.name) or "own code"


def counts(
    fns: list[dict[str, Any]],
    props: list[dict[str, Any]],
    pins: list[dict[str, Any]],
    assumptions: list[dict[str, Any]],
    state: dict[str, str],
    done_tr: set[str],
    open_d: list[tuple[str, ...]],
    label: str = "own code",
    primary: str | None = None,
) -> dict[str, Any]:
    """The counts STATUS.md, STATUS.json and the history record. The keys before `headline`
    keep their meaning across versions (every entry, whatever its scope); `headline` is the
    primary track's when there is one (with every track in `headline.tracks`)."""

    def done(items: list[dict[str, Any]]) -> int:
        return sum(state[i["name"]] == "proved" for i in items)

    t = trust.analyse(pins, props, fns, assumptions, state, label, primary, done_tr)
    return {
        "functions": len(fns),
        "translated": len(done_tr),
        "fn_proved": done(fns),
        "props": len(props),
        "props_proved": done(props),
        "pinned": len(pins),
        "pinned_proved": done(pins),
        "assumptions": len(assumptions),
        "open_decisions": len(open_d),
        "headline": t["headline"],
        "props_in_scope": t["props"],
        "fns_in_scope": t["fns"],
        "assumption_statuses": t["assumption_statuses"],
        "assumptions_unreferenced": t["unreferenced"],
    }


def summary(c: dict[str, Any]) -> str:
    hd: dict[str, Any] = c.get("headline") or {
        "total": c["pinned"],
        "proved": c["pinned_proved"],
        "clean": None,
    }
    tr = f" (track {hd['track']})" if hd.get("track") else ""
    comp = hd.get("completion")
    head = ""
    if comp:
        head = (
            f"**{hd.get('track') or 'all tracks'}: {comp['percent']}% complete** "
            f"({comp['done']}/{comp['total']} obligations: "
            + ", ".join(
                f"{x['label']} {x['done']}/{x['total']}" for x in comp["parts"] if x["total"]
            )
            + f"; {comp['clean']} of {comp['parts'][0]['total']} pinned statements clean) · "
        )
    head += f"**pinned statements proved{tr}:** {hd['proved']}/{hd['total']}"
    if hd.get("clean") is not None:
        agent = hd.get("trusting_agent", 0)
        head += (
            f" ({hd['percent']}%): {hd['clean']} on reviewed, enforced or proved assumptions "
            f"only, {hd['trusting']} on agent-reviewed, unreviewed or unknown ones "
            f"({hd['trusting_assumptions']} assumptions)"
            + (f", of which {agent} on agent-reviewed ones only" if agent else "")
            + f", {hd['open']} not proved"
        )
        if hd["out_of_scope"]:
            head += f"; {hd['out_of_scope']} out of scope, not counted"
    others = [x for x in hd.get("tracks", []) if not x["primary"]]
    if others:
        head += " · **other tracks:** " + ", ".join(
            f"{x['label']} {x['proved']}/{x['total']}" for x in others
        )
    ps, fs = c.get("props_in_scope"), c.get("fns_in_scope")
    pr = (ps["proved"], ps["total"]) if ps else (c["props_proved"], c["props"])
    fp = (fs["proved"], fs["total"]) if fs else (c["fn_proved"], c["functions"])
    mid = f"**helper lemmas ([[prop]]) proved:** {pr[0]}/{pr[1]} · " if c["props"] else ""
    ast = c.get("assumption_statuses")
    asm = f"**assumptions:** {c['assumptions']}"
    if ast and c["assumptions"]:
        asm += (
            " ("
            + ", ".join(f"{ast[s]} {s}" for s in trust.STATUSES if ast[s])
            + f"; {c['assumptions_unreferenced']} referenced by no obligation)"
        )
    return (
        head
        + " · "
        + mid
        + f"**function = model proved:** {fp[0]}/{fp[1]} · "
        + f"**Survey:** {c['functions']} functions, {c['pinned']} pinned · "
        f"**translated:** {c['translated']}/{c['functions']} · " + asm + " · "
        f"**open decisions:** {c['open_decisions']}"
    )


def trust_md(t: dict[str, Any]) -> list[str]:
    """The assumption groups as a STATUS.md table."""
    cols = ["reviewed", "enforced", "proved", "agent-reviewed", "unreviewed", "unknown"]
    lines = [
        "## Assumptions by group",
        "",
        "Review status normalised (trust.py): reviewed by a named human, agent-reviewed "
        "by an agent only; unreferenced: named by no obligation's `assumes`.",
        "",
        "| group | count | " + " | ".join(cols) + " | unreferenced | out of scope |",
        "|---|---|" + "---|" * len(cols) + "---|---|",
    ]
    for g in t["groups"]:
        lines.append(
            f"| {g['label']} | {g['count']} | "
            + " | ".join(str(g["statuses"][s]) for s in cols)
            + f" | {g['unreferenced']} | {g['out_of_scope']} |"
        )
    return [*lines, ""]


def graph(
    fns: list[dict[str, Any]],
    props: list[dict[str, Any]],
    pins: list[dict[str, Any]],
    assumptions: list[dict[str, Any]],
    state: dict[str, str],
) -> list[str]:
    """The Mermaid proof graph section of STATUS.md."""
    lines = ["## Proof graph", "", "```mermaid", "flowchart TD"]
    for p in pins:
        lines.append(f'  {node_id(p["name"])}[["{label(p["name"])}"]]')
    for p in props:
        lines.append(f'  {node_id(p["name"])}(["{label(p["name"])}"])')
    for f in fns:
        lines.append(f'  {node_id(f["name"])}["{label(f["name"])}"]')
    for a in assumptions:
        lines.append(f'  {node_id(a["name"])}{{{{"{label(a["name"])}"}}}}')
    for it in pins + props:
        for r in it.get("needs", []) + it.get("uses", []):
            lines.append(f"  {node_id(it['name'])} --> {node_id(r)}")
    for f in fns:
        for r in f.get("calls", []):
            lines.append(f"  {node_id(f['name'])} --> {node_id(r)}")
    for it in pins + props + fns:
        for r in it.get("assumes", []):
            lines.append(f"  {node_id(it['name'])} -.-> {node_id(r)}")
    for key, (_, fill, color) in STATES.items():
        lines.append(f"  classDef {key} fill:{fill},color:{color},stroke:#333")
    for it in pins + props + fns + assumptions:
        lines.append(f"  class {node_id(it['name'])} {state[it['name']]}")
    lines += [
        "```",
        "",
        "Legend: "
        + ", ".join(f"{label} ({fill})" for label, fill, _ in STATES.values())
        + "; double border = pinned, rounded = model-level property, hexagon = assumption.",
        "",
    ]
    return lines


def render(
    fns: list[dict[str, Any]],
    props: list[dict[str, Any]],
    pins: list[dict[str, Any]],
    assumptions: list[dict[str, Any]],
    state: dict[str, str],
    extra: dict[str, list[str]],
    open_d: list[tuple[str, ...]],
    done_tr: set[str],
    c: dict[str, Any],
    label: str = "own code",
    primary: str | None = None,
) -> str:
    t = trust.analyse(pins, props, fns, assumptions, state, label, primary)
    lines = [
        "# STATUS",
        "",
        "Generated by `scripts/status.py` from Lean (`#print axioms`); do not edit.",
        "",
        summary(c),
        "",
    ]
    if open_d:
        lines += ["## Open decisions (DECISIONS.md)", ""]
        lines += [f"- **{d}** {q}" for d, q in open_d]
        lines.append("")
    if assumptions:
        lines += trust_md(t)
    nodes = len(pins) + len(props) + len(fns) + len(assumptions)
    if nodes > MAX_GRAPH_NODES:
        lines += [
            "## Proof graph",
            "",
            f"Omitted: {nodes} nodes are more than a Mermaid graph can show "
            f"(limit {MAX_GRAPH_NODES}); the table below has every node, and a compacted "
            "contract-seam graph can be generated from STATUS.json "
            "(references/progress-visuals.md).",
            "",
        ]
    else:
        lines += graph(fns, props, pins, assumptions, state)
    tracks = c.get("headline", {}).get("tracks", [])
    if tracks:
        lines += [
            "## Pinned statements by track",
            "",
            "| track | proved | on settled assumptions | on agent-reviewed only | "
            "on other unsettled | not proved | out of scope |",
            "|---|---|---|---|---|---|---|",
        ]
        for x in tracks:
            lines.append(
                f"| {x['label']}{' (headline)' if x['primary'] else ''} | "
                f"{x['proved']}/{x['total']} | {x['clean']} | {x['trusting_agent']} | "
                f"{x['trusting'] - x['trusting_agent']} | {x['open']} | "
                f"{x['out_of_scope']} |"
            )
        lines.append("")
    lines += [
        "## Obligations",
        "",
        "| kind | name | theorem | translated | state |",
        "|---|---|---|---|---|",
    ]
    for kind, items in (
        ("pinned", pins),
        ("prop", props),
        ("fn", fns),
        ("assumption", assumptions),
    ):
        for it in items:
            s = STATES[state[it["name"]]][0]
            if kind == "assumption":
                v = t["assumptions"][it["name"]]
                s += f", {v['status']}" + (
                    "" if v["referenced"] else ", referenced by no obligation"
                )
            elif kind == "pinned" and t["pinned"][it["name"]]["trust"] == "trusting":
                k = len(t["pinned"][it["name"]]["unsettled"])
                what = (
                    "agent-reviewed"
                    if t["pinned"][it["name"]]["agent_only"]
                    else "agent-reviewed, unreviewed or unknown"
                )
                s += f", rests on {k} {what} assumption{'s' if k > 1 else ''}"
            if trust.scope(it) == "out":
                s += " (out of scope)"
            if tracks and kind != "assumption":
                s += f" [{trust.track_label(trust.track(it))}]"
            if it.get("from_challenge"):
                s += " (challenge only, not in obligations.toml)"
            if extra.get(it["name"]):
                s += ": " + ", ".join(extra[it["name"]])
            if note := scope_note(it):
                s += "; scope: " + note.replace("|", "\\|")
            tr = ("yes" if it["name"] in done_tr else "no") if kind == "fn" else ""
            th = "<br>".join(f"`{t}`" for t in it["theorems"])
            lines.append(f"| {kind} | {it['name']} | {th} | {tr} | {s} |")
    return "\n".join(lines) + "\n"


def status_json(
    fns: list[dict[str, Any]],
    props: list[dict[str, Any]],
    pins: list[dict[str, Any]],
    assumptions: list[dict[str, Any]],
    state: dict[str, str],
    extra: dict[str, list[str]],
    done_tr: set[str],
    open_d: list[tuple[str, ...]],
    c: dict[str, Any],
    now: str,
    probe_s: float | None = None,
    label: str = "own code",
    primary: str | None = None,
) -> dict[str, Any]:
    t = trust.analyse(pins, props, fns, assumptions, state, label, primary)
    items: list[dict[str, Any]] = []
    for kind, group in (
        ("pinned", pins),
        ("prop", props),
        ("fn", fns),
        ("assumption", assumptions),
    ):
        for it in group:
            e: dict[str, Any] = {
                "kind": kind,
                "name": it["name"],
                "theorems": it["theorems"],
                "state": state[it["name"]],
                "extra_axioms": extra.get(it["name"], []),
                "scope": trust.scope(it),
            }
            if kind != "assumption" and trust.track(it) != trust.DEFAULT_TRACK:
                e["track"] = trust.track(it)
            if kind == "fn":
                e["translated"] = it["name"] in done_tr
            if kind == "pinned":
                e["trust"] = t["pinned"][it["name"]]["trust"]
                e["unsettled_assumptions"] = len(t["pinned"][it["name"]]["unsettled"])
                e["agent_only"] = t["pinned"][it["name"]]["agent_only"]
            if kind == "assumption":
                v = t["assumptions"][it["name"]]
                e.update(
                    status=v["status"],
                    status_detail=v["detail"],
                    group=v["group"],
                    referenced=v["referenced"],
                )
                if it.get("covered_by"):
                    e["covered_by"] = it["covered_by"]
            if it.get("from_challenge"):
                e["from_challenge"] = True
            if note := scope_note(it):
                e["scope_note"] = note
            items.append(e)
    groups = [
        {k: g[k] for k in ("id", "label", "count", "statuses", "unreferenced", "out_of_scope")}
        for g in t["groups"]
    ]
    return {
        "generated": now,
        "probe_seconds": probe_s,
        "summary": c,
        "items": items,
        "assumption_groups": groups,
        "open_decisions": [{"id": d, "question": q} for d, q in open_d],
    }


def append_history(
    proj: Path,
    state: dict[str, str],
    c: dict[str, Any],
    now: str,
    probe_s: float | None = None,
    translated: set[str] | None = None,
    settled: set[str] | None = None,
) -> None:
    """One line of status-history.jsonl: the time, the proved obligations, the translated
    functions and the settled assumptions (so the completion can be drawn over time), and
    the counts."""
    line: dict[str, Any] = {
        "t": now,
        "proved": sorted(n for n, s in state.items() if s == "proved"),
    }
    if translated is not None:
        line["translated"] = sorted(translated)
    if settled is not None:
        line["settled"] = sorted(settled)
    line.update(counts=c, probe_seconds=probe_s)
    with open(proj / "status-history.jsonl", "a") as h:
        h.write(json.dumps(line, separators=(",", ":")) + "\n")


def plain(md: str) -> str:
    return md.replace("**", "").replace(" · ", ", ")


def main() -> None:
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    if len(args) != 1:
        fail(2, "usage: status.py PROJECT_DIR [--no-lean]")
    proj = Path(args[0])
    ob = load(proj)
    imports, fns, props, pins, assumptions = ob.imports, ob.fns, ob.props, ob.pins, ob.assumptions
    primary = ob.primary
    if ob.challenge:
        print(
            f"status: {len(ob.challenge)} challenge statement(s) not in obligations.toml, tracked "
            f"from pinned/Pinned/Challenge.lean (add [[pinned]] entries for their `uses`)",
            file=sys.stderr,
        )
    unrecorded = [a["name"] for a in assumptions if trust.own_status(a)[2] == "unrecorded"]
    if unrecorded:
        print(
            f"status: {len(unrecorded)} assumption(s) say reviewed without reviewed_by, "
            f"reviewed_on and review_evidence, counted as unreviewed (first: {unrecorded[0]})",
            file=sys.stderr,
        )
    items = pins + props + fns
    no_lean = "--no-lean" in sys.argv
    probe_s = None
    # A survey (step 3) may name theorems before any exist: with no `imports` yet, nothing is
    # probed, but STATUS.md and STATUS.json are still written (every theorem "unchecked"), also
    # for the starter obligations.toml with nothing in it yet.
    if not items or no_lean or not imports:
        res = {t: ("unchecked", []) for it in items for t in it["theorems"]}
    else:
        t0 = time.monotonic()
        res = probe(proj, imports, sorted({t for it in items for t in it["theorems"]}))
        probe_s = round(time.monotonic() - t0, 1)
    state = {it["name"]: worst([res[t][0] for t in it["theorems"]]) for it in items}
    state.update({a["name"]: "assumption" for a in assumptions})
    extra = {it["name"]: sorted({a for t in it["theorems"] for a in res[t][1]}) for it in items}
    open_d = decisions(proj)
    done_tr = translated(proj, fns, ob.dirs)
    label = own_label(proj)
    c = counts(fns, props, pins, assumptions, state, done_tr, open_d, label, primary)
    if no_lean:
        # Proved counts need the probe; keep STATUS.md (the last probe's result) as it is.
        print(
            f"STATUS survey: {len(fns)} functions, {len(pins)} pinned, translated: "
            f"{len(done_tr)}/{len(fns)}, open decisions: {len(open_d)} (no probe)"
        )
        last = proj / "STATUS.md"
        prev = (
            next((x for x in last.read_text().splitlines() if "proved:**" in x), None)
            if last.exists()
            else None
        )
        print(f"  last probe ({last}): {plain(prev) if prev else 'none yet'}")
    else:
        now = datetime.now(UTC).isoformat(timespec="seconds")
        (proj / "STATUS.md").write_text(
            render(fns, props, pins, assumptions, state, extra, open_d, done_tr, c, label, primary)
        )
        (proj / "STATUS.json").write_text(
            json.dumps(
                status_json(
                    fns,
                    props,
                    pins,
                    assumptions,
                    state,
                    extra,
                    done_tr,
                    open_d,
                    c,
                    now,
                    probe_s,
                    label,
                    primary,
                ),
                indent=1,
            )
            + "\n"
        )
        if items and probe_s is not None:
            settled = trust.settled_names(trust.normalise(assumptions))
            append_history(proj, state, c, now, probe_s, done_tr, settled)
        took = f" (Lean probe {probe_s}s)" if probe_s is not None else ""
        print(f"STATUS {plain(summary(c))}{took} -> {proj / 'STATUS.md'}")
        if probe_s is not None and probe_s > SLOW_PROBE_S:
            print(
                f"status: the probe took {probe_s}s for {len(items)} obligations; see "
                f"references/proofs.md, 'A slow status probe'",
                file=sys.stderr,
            )
    for d, q in open_d:
        print(f"  OPEN {d} {q}")


if __name__ == "__main__":
    main()
