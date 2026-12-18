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

"""Read and check a project's obligations.toml for status.py and progress reporting.

`load(proj)` returns an `Obligations`: the entries of each kind as the dicts of the file, with
`theorems` (always a list) and the references `calls`, `uses`, `needs` and `assumes` (always
lists); the headline's track (`[headline] primary`, checked to be the `track` of a
[[pinned]]); the pinned statements of pinned/Pinned/Challenge.lean that no [[pinned]] names,
appended to `pins` as entries with `from_challenge` (and listed in `challenge`), so the pinned
count matches what pin-check.sh checks; and every problem found, in `errors`.

It never stops on a problem: status.py stops at the first error (exit 2), the UI shows them all
and draws the rest. An entry with a problem is kept where it can be: a bad `theorem` leaves
`theorems` empty, and a reference to an entry that does not exist stays, so that trust.analyse
counts it as an unresolved premise and never calls a statement resting on it clean. Entries
without a name, and the second of two with the same name, are dropped.

Standard library only; Python 3.11 or later (tomllib).
"""

import re
import tomllib
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import trust
from lean_scan import strip_comments

KINDS = ("pinned", "prop", "fn", "assumption")
REFS = ("calls", "uses", "needs", "assumes")
# (kind, key, the kind it names)
REF_KINDS = (
    ("fn", "calls", "fn"),
    ("fn", "assumes", "assumption"),
    ("prop", "uses", "fn"),
    ("prop", "needs", "prop"),
    ("prop", "assumes", "assumption"),
    ("pinned", "uses", "fn"),
    ("pinned", "needs", "prop"),
    ("pinned", "assumes", "assumption"),
)
CHALLENGE = Path("pinned") / "Pinned" / "Challenge.lean"
# `theorem Pinned.X` (inside `namespace <proved-in>`), or `theorem X` inside `namespace Pinned`.
_CHALLENGE_THEOREM = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|public|nonrec)[ \t]+)*"
    r"theorem[ \t]+(Pinned\.)?([A-Za-z0-9_.'!?]+)",
    re.M,
)
_PINNED_NAMESPACE = re.compile(r"^[ \t]*namespace[ \t]+Pinned[ \t]*$", re.M)


@dataclass
class Obligations:
    """The entries of obligations.toml, checked; see the module docstring."""

    path: Path
    data: dict[str, Any] = field(default_factory=dict)
    imports: list[str] = field(default_factory=list)
    fns: list[dict[str, Any]] = field(default_factory=list)
    props: list[dict[str, Any]] = field(default_factory=list)
    pins: list[dict[str, Any]] = field(default_factory=list)
    assumptions: list[dict[str, Any]] = field(default_factory=list)
    dirs: list[str] = field(default_factory=lambda: ["Translated"])
    primary: str | None = None
    challenge: list[dict[str, Any]] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)

    def of(self, kind: str) -> list[dict[str, Any]]:
        """The entries of one kind: "pinned", "prop", "fn" or "assumption"."""
        return {
            "pinned": self.pins,
            "prop": self.props,
            "fn": self.fns,
            "assumption": self.assumptions,
        }[kind]


def as_list(value: object) -> list[Any]:
    """A reference field as a list: a single name is a list of one."""
    if value is None:
        return []
    if isinstance(value, str):
        return [value]
    return list(value) if isinstance(value, list) else [value]


def load(proj: Path) -> Obligations:
    """Read PROJ/obligations.toml and the challenge; never raises on bad input."""
    path = proj / "obligations.toml"
    ob = Obligations(path)
    err = ob.errors.append
    if not path.is_file():
        err(f"{path} missing; write it in step 3 (template: obligations.toml)")
        return ob
    try:
        ob.data = tomllib.loads(path.read_text())
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as e:
        err(f"{path}: {e}")
        return ob
    data = ob.data
    imports = data.get("imports", [])
    if isinstance(imports, list) and all(isinstance(i, str) for i in imports):
        ob.imports = imports
    else:
        err("obligations.toml: `imports` must list the modules that declare the theorems")
    names: set[str] = set()
    # Assumptions first: their names are what `assumes` refers to.
    for kind in ("assumption", "fn", "prop", "pinned"):
        raw = data.get(kind, [])
        kept = ob.of(kind)
        for it in raw if isinstance(raw, list) else []:
            if not isinstance(it, dict):
                err(f"obligations.toml: [[{kind}]] must be a table: {it}")
                continue
            name = it.get("name")
            if not isinstance(name, str) or not name:
                err(f"obligations.toml: every [[{kind}]] needs `name`: {it}")
                continue
            if name in names:
                err(f"obligations.toml: duplicate name {name}")
                continue
            names.add(name)
            kept.append(it)
            for key in REFS:
                refs = as_list(it.get(key))
                bad = [r for r in refs if not isinstance(r, str)]
                if bad:
                    err(f"obligations.toml: {kind} {name}: `{key}` must list names: {bad}")
                it[key] = [r for r in refs if isinstance(r, str)]
            if kind == "assumption":
                it["theorems"] = []
                continue
            th = it.get("theorem")
            th = [th] if isinstance(th, str) else th
            if not isinstance(th, list) or not th or not all(isinstance(t, str) and t for t in th):
                err(
                    f"obligations.toml: every [[{kind}]] needs `theorem` (a name, or a list of "
                    f"names, one per configuration): {it}"
                )
                th = []
            it["theorems"] = th
    known = {kind: {it["name"] for it in ob.of(kind)} for kind in KINDS}
    for kind, key, target in REF_KINDS:
        for it in ob.of(kind):
            for r in it[key]:
                if r not in known[target]:
                    err(
                        f"obligations.toml: {kind} {it['name']} {key} {r}, which is not a "
                        f"[[{target}]]"
                    )
    for kind in KINDS:
        for it in ob.of(kind):
            if it.get("scope", "in") not in trust.SCOPES:
                err(f'obligations.toml: {kind} {it["name"]}: scope must be "in" or "out"')
            if "track" in it and not (isinstance(it["track"], str) and it["track"].strip()):
                err(f"obligations.toml: {kind} {it['name']}: track must be a non-empty string")
            if "scope_note" in it and not is_note(it["scope_note"]):
                err(f"obligations.toml: {kind} {it['name']}: scope_note must be one line of text")
            if "estimate_h" in it and not is_hours(it["estimate_h"]):
                err(f"obligations.toml: {kind} {it['name']}: estimate_h must be hours (>= 0)")
    head = data.get("headline", {})
    primary = head.get("primary") if isinstance(head, dict) else None
    if not isinstance(head, dict) or (
        primary is not None and not (isinstance(primary, str) and primary.strip())
    ):
        err("obligations.toml: [headline] primary must name a track (a `track` of [[pinned]])")
    elif isinstance(primary, str):
        if primary.strip() in {trust.track(p) for p in ob.pins}:
            ob.primary = primary.strip()
        else:
            err(
                f'obligations.toml: [headline] primary = "{primary.strip()}", but no [[pinned]] '
                f'has track = "{primary.strip()}"; the headline counts every pinned statement'
            )
    by_a = {a["name"]: a for a in ob.assumptions}
    for a in ob.assumptions:
        err_review(a, by_a, err)
    dirs = data.get("translated_dirs", ["Translated"])
    if isinstance(dirs, list) and all(isinstance(d, str) and d for d in dirs):
        ob.dirs = dirs
    else:
        err("obligations.toml: `translated_dirs` must list directories (relative to it)")
    ob.challenge = challenge_pins(proj, ob.pins)
    ob.pins = ob.pins + ob.challenge
    return ob


def is_hours(value: object) -> bool:
    """An `estimate_h`: a number of hours, not negative (a bool is no number)."""
    return isinstance(value, (int, float)) and not isinstance(value, bool) and value >= 0


def is_note(value: object) -> bool:
    """A `scope_note`: a non-empty string on one line."""
    return (
        isinstance(value, str) and bool(value.strip()) and "\n" not in value and "\r" not in value
    )


def err_review(
    a: dict[str, Any], by_a: dict[str, dict[str, Any]], err: Callable[[str], None]
) -> None:
    """The review fields of an [[assumption]] that are malformed (not the ones missing)."""
    name = a["name"]
    if "status_detail" in a and a.get("status") not in trust.STATUSES:
        err(
            f"obligations.toml: assumption {name} has status_detail, so `status` must be one of "
            f"{', '.join(trust.STATUSES)}"
        )
    cov = a.get("covered_by")
    if cov is not None and not (isinstance(cov, str) and trust.covered_name(cov, by_a)):
        err(f"obligations.toml: assumption {name} covered_by {cov}, which is not a [[assumption]]")
    for key in ("reviewed_by", "review_evidence"):
        if key in a and not (isinstance(a[key], str) and a[key].strip()):
            err(f"obligations.toml: assumption {name}: `{key}` must be a non-empty string")
    if "reviewed_on" in a and trust.review_date(a["reviewed_on"]) is None:
        err(f"obligations.toml: assumption {name}: `reviewed_on` must be a date (YYYY-MM-DD)")


def challenge_pins(proj: Path, pins: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Pinned entries for the challenge statements that obligations.toml does not name (by
    `theorem`, the `-- proved-in:` namespace plus the name, or by name). Comments are blanked
    first, so the template's commented examples are not statements."""
    path = proj / CHALLENGE
    try:
        text = path.read_text(errors="replace")
    except OSError:
        return []
    ns = re.search(r"^-- proved-in: *([A-Za-z0-9_.]+)", text, re.M)
    if not ns:
        return []
    code = strip_comments(text)
    in_pinned = bool(_PINNED_NAMESPACE.search(code))
    names = [n for prefix, n in _CHALLENGE_THEOREM.findall(code) if prefix or in_pinned]
    known = {t for p in pins for t in p["theorems"]} | {p["name"] for p in pins}
    out: list[dict[str, Any]] = []
    for n in names:
        t = f"{ns.group(1)}.{n}"
        if t not in known and n not in known:
            out.append(
                {"name": n, "theorem": t, "theorems": [t], "from_challenge": True}
                | {key: [] for key in REFS}
            )
    return out
