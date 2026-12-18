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

"""What the proofs trust: assumption review status, assumption groups, scope, and the headline.

Used by scripts/status.py (STATUS.md, STATUS.json, history) so headline and trust counts stay
the same way. Standard library only; entries are the dicts of obligations.toml.

Review status of an [[assumption]], one of STATUSES. Only an explicit status counts:
- `status` is one of STATUSES, word for word (`status_detail` may keep the original text).
  "reviewed" is a named human's review and counts only with `reviewed_by` (who),
  `reviewed_on` (a date) and `review_evidence` (what they checked); without all three it is
  unreviewed. A review by an agent (a fresh-agent review, a coordinator's approval, a review
  file) is "agent-reviewed": progress, but it does not settle an assumption;
- else, when `covered_by` names another [[assumption]] (the TRUST.md row that covers this
  contract), that entry's status, by the same rule;
- else unknown. Free text in `status` ("never reviewed", "approved plan", "not completely
  enforced") is never read for a status: it stays as the detail, and the status is unknown.

Scope: any entry may say `scope = "out"` (default "in"). Out-of-scope pinned statements do not
count in the headline.

Tracks: a [[pinned]], [[prop]] or [[fn]] may say `track = "<name>"`; untagged entries form the
default track (DEFAULT_TRACK, shown as "untagged"). obligations.toml's `[headline] primary =
"<name>"` makes the headline that track's; every track then gets a line of its own
(`headline["tracks"]`). Without either field the headline is every in-scope pinned statement.

Headline: the share of in-scope pinned statements that Lean proves, split by what the proof
rests on: every assumption in its closure (needs, uses, calls, assumes) reviewed, enforced or
proved ("clean"), or some agent-reviewed, unreviewed or unknown ("trusting"; those resting on
agent-reviewed ones only are counted apart as well); the rest are open. A name in the closure
that is no entry (an unresolved premise) is unknown, so its statement is never clean.

Completion (when the caller passes the translated functions): the share of a track's
obligations that are done, every obligation counting once whatever its kind. A track's
obligations are its in-scope pinned statements, the in-scope helper lemmas and functions tagged
with it or reached from those statements (needs, uses, calls), and the assumptions all of these
rest on (closure_assumptions). Done: a pinned statement, helper lemma or function = model
theorem proved; a function translated (a second obligation per function); an assumption
settled (reviewed with its record, enforced or proved). Without a primary track the headline's
completion counts every in-scope entry. A proved statement is not a done one: the clean count
(proved on settled assumptions only) is reported beside it.
"""

import re
from collections.abc import Iterable, Mapping
from datetime import date, datetime
from typing import Any

STATUSES = ("unreviewed", "agent-reviewed", "reviewed", "enforced", "proved", "unknown")
SETTLED = frozenset({"reviewed", "enforced", "proved"})
SCOPES = ("in", "out")

REVIEW_RECORD = ("reviewed_by", "reviewed_on", "review_evidence")


def review_date(value: object) -> date | None:
    """`reviewed_on` as a date: a TOML date, or a "YYYY-MM-DD" string; else None."""
    if isinstance(value, date) and not isinstance(value, datetime):
        return value
    if isinstance(value, datetime):
        return value.date()
    if isinstance(value, str):
        try:
            return date.fromisoformat(value.strip())
        except ValueError:
            return None
    return None


def missing_review_record(a: Mapping[str, Any]) -> list[str]:
    """The fields of REVIEW_RECORD that a "reviewed" entry lacks (or holds empty)."""
    out = []
    for key in REVIEW_RECORD:
        v = a.get(key)
        ok = (
            review_date(v) is not None if key == "reviewed_on" else isinstance(v, str) and v.strip()
        )
        if not ok:
            out.append(key)
    return out


def own_status(a: Mapping[str, Any]) -> tuple[str, str, str]:
    """(status, detail, how) from the entry alone. how: "explicit" (one of STATUSES),
    "unrecorded" ("reviewed" without its review record: unreviewed), "text" (free text:
    unknown, the text kept as the detail) or "none" (no status: unknown)."""
    st = a.get("status")
    detail = a.get("status_detail")
    text = detail if isinstance(detail, str) else st if isinstance(st, str) else ""
    if isinstance(st, str) and st in STATUSES:
        if st == "reviewed" and (missing := missing_review_record(a)):
            note = f"reviewed, but no {', '.join(missing)}: counted as unreviewed"
            return "unreviewed", f"{note} ({text})" if text != st else note, "unrecorded"
        return st, text, "explicit"
    if isinstance(st, str) and st.strip():
        return "unknown", text, "text"
    return "unknown", text, "none"


def normalise(assumptions: list[dict[str, Any]]) -> dict[str, dict[str, str]]:
    """name -> {"status", "detail", "how"} for every assumption; how is that of own_status,
    or "covered" (the status of the `covered_by` entry, when the entry has no explicit one)."""
    by = {a["name"]: a for a in assumptions}
    out: dict[str, dict[str, str]] = {}
    for a in assumptions:
        st, detail, how = own_status(a)
        cov = a.get("covered_by")
        if how in ("text", "none") and isinstance(cov, str) and (c := covered_name(cov, by)):
            row = by[c]
            rst, rdetail, _ = own_status(row)
            st, how = rst, "covered"
            detail = (
                f"{detail}; covered by {row['name']}: {rdetail}"
                if detail
                else f"covered by {row['name']}: {rdetail}"
            )
        out[a["name"]] = {"status": st, "detail": detail, "how": how}
    return out


def covered_name(cov: str, by: Mapping[str, object]) -> str | None:
    """The entry `covered_by` names: its name, or "TRUST: " + it."""
    if cov in by:
        return cov
    if f"TRUST: {cov}" in by:
        return f"TRUST: {cov}"
    return None


def scope(it: Mapping[str, Any]) -> str:
    return "out" if it.get("scope") == "out" else "in"


# ---- groups -------------------------------------------------------------------------------

# id, label; the order they are shown in. "own" is the project's own code.
GROUPS = [
    ("own", "own code"),
    ("thrift", "Thrift"),
    ("rocksdb", "RocksDB"),
    ("folly", "folly"),
    ("std", "std"),
    ("other", "other libraries"),
    ("trust", "TRUST rows"),
    ("model", "models"),
]
_LIBS = [
    ("thrift", re.compile(r"^(?:apache::thrift|thrift)(?:::|$)")),
    ("rocksdb", re.compile(r"^(?:rocksdb|\w+::\w*rocksdb\w*)(?:::|$)", re.I)),
    ("folly", re.compile(r"^folly(?:::|$)")),
    ("std", re.compile(r"^(?:std|__gnu_cxx|__cxxabiv1)(?:::|$)")),
]
OWN_SHARE = 0.10  # a namespace is the project's own when it names this share of the contracts


def is_trust_row(a: Mapping[str, Any]) -> bool:
    return bool(re.match(r"TRUST(?:\.md)?\s*:", a["name"]))


def namespace(name: str, depth: int = 2) -> str:
    """The leading namespace components of a qualified name (`a::b::C::f` -> `a::b`)."""
    parts = re.split(r"::", re.split(r"[<(@ ]", name, maxsplit=1)[0])
    return "::".join(parts[:depth]) if len(parts) > 1 else ""


def own_namespaces(assumptions: list[dict[str, Any]]) -> list[str]:
    """The project's own namespaces when obligations.toml does not say: the two-component
    namespaces outside the known libraries that each name at least OWN_SHARE of the
    per-function contracts."""
    contracts = [
        a
        for a in assumptions
        if not is_trust_row(a) and a.get("kind") != "model" and not a.get("group")
    ]
    counts: dict[str, int] = {}
    for a in contracts:
        ns = namespace(a["name"])
        if ns and not any(p.search(a["name"]) for _, p in _LIBS):
            counts[ns] = counts.get(ns, 0) + 1
    return sorted(ns for ns, n in counts.items() if n >= OWN_SHARE * max(1, len(contracts)))


def group_of(a: Mapping[str, Any], own: Iterable[str] = ()) -> str:
    """The group id of an assumption: its `group` field, models, TRUST rows, the project's
    own namespaces, a known library, else other libraries."""
    g: object = a.get("group")
    if isinstance(g, str) and g.strip():
        g = g.strip()
        known = {gid: gid for gid, _ in GROUPS} | {lab.lower(): gid for gid, lab in GROUPS}
        return known.get(g.lower(), g)
    if a.get("kind") == "model":
        return "model"
    if is_trust_row(a):
        return "trust"
    name = a["name"]
    if any(name == ns or name.startswith(ns + "::") for ns in own):
        return "own"
    for gid, pat in _LIBS:
        if pat.search(name):
            return gid
    return "other"


def group_labels(groups_seen: Iterable[str], own_label: str = "own code") -> dict[str, str]:
    """id -> label, in display order: the built-in groups, then custom `group` values."""
    labels = {gid: lab for gid, lab in GROUPS}
    labels["own"] = own_label
    order = (
        [gid for gid, _ in GROUPS[:6]]
        + sorted(g for g in groups_seen if g not in labels)
        + ["trust", "model"]
    )
    return {g: labels.get(g, g) for g in order}


# ---- the graph ----------------------------------------------------------------------------


def _refs(it: Mapping[str, Any], key: str) -> list[str]:
    v = it.get(key) or []
    return [v] if isinstance(v, str) else list(v)


def closure_assumptions(
    by_name: Mapping[str, Mapping[str, Any]], root: str, cache: dict[str, set[str]] | None = None
) -> set[str]:
    """The assumptions a node rests on: those its closure (needs, uses, calls) assumes, and
    the names it reaches that are not entries at all (unresolved premises: never settled)."""
    if cache is not None and root in cache:
        return cache[root]
    seen: set[str] = set()
    todo = [root]
    out: set[str] = set()
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        if n not in by_name:
            if n != root:
                out.add(n)
            continue
        seen.add(n)
        it = by_name[n]
        out.update(_refs(it, "assumes"))
        todo += _refs(it, "needs") + _refs(it, "uses") + _refs(it, "calls")
    if cache is not None:
        cache[root] = out
    return out


def referenced(items: list[dict[str, Any]], assumptions: list[dict[str, Any]]) -> set[str]:
    """The assumptions some obligation names in `assumes`, and the rows that cover those."""
    names = {a["name"] for a in assumptions}
    by = {a["name"]: a for a in assumptions}
    refs = {r for it in items for r in _refs(it, "assumes") if r in names}
    for r in list(refs):
        cov = by[r].get("covered_by")
        c = covered_name(cov, by) if isinstance(cov, str) else None
        if c:
            refs.add(c)
    return refs


DEFAULT_TRACK = ""
DEFAULT_TRACK_LABEL = "untagged"


def track(it: Mapping[str, Any]) -> str:
    """The track of an entry: its `track`, else the default track."""
    t: object = it.get("track")
    return t.strip() if isinstance(t, str) and t.strip() else DEFAULT_TRACK


def track_label(name: str) -> str:
    return name or DEFAULT_TRACK_LABEL


def uses_tracks(items: Iterable[Mapping[str, Any]], primary: str | None = None) -> bool:
    return bool(primary) or any(track(it) != DEFAULT_TRACK for it in items)


def headline_of(
    pins: list[dict[str, Any]], pinned: Mapping[str, Mapping[str, Any]]
) -> dict[str, Any]:
    """The three states (and the agent-reviewed share) of a set of pinned statements."""
    inscope = [p for p in pins if scope(p) == "in"]
    trusting_union = sorted(
        {
            a
            for p in inscope
            for a in pinned[p["name"]]["unsettled"]
            if pinned[p["name"]]["trust"] == "trusting"
        }
    )
    n = len(inscope)
    clean = sum(pinned[p["name"]]["trust"] == "clean" for p in inscope)
    trusting = sum(pinned[p["name"]]["trust"] == "trusting" for p in inscope)
    agent = sum(
        pinned[p["name"]]["trust"] == "trusting" and pinned[p["name"]]["agent_only"]
        for p in inscope
    )
    return {
        "total": n,
        "proved": clean + trusting,
        "clean": clean,
        "trusting": trusting,
        "trusting_agent": agent,
        "open": n - clean - trusting,
        "out_of_scope": len(pins) - n,
        "percent": round(100 * (clean + trusting) / n, 1) if n else 0.0,
        "trusting_assumptions": len(trusting_union),
    }


# ---- completion ---------------------------------------------------------------------------

# key, label: the obligations a completion counts, in the order they are shown
PARTS = (
    ("pinned", "pinned statements proved"),
    ("props", "helper lemmas proved"),
    ("fns", "function = model proved"),
    ("translated", "functions translated"),
    ("assumptions", "assumptions settled"),
)


def track_members(
    pins: list[dict[str, Any]],
    props: list[dict[str, Any]],
    fns: list[dict[str, Any]],
    by_name: Mapping[str, Mapping[str, Any]],
    name: str | None,
    cache: dict[str, set[str]] | None = None,
) -> dict[str, list[str]]:
    """The obligations the completion of track NAME counts, by kind: "pinned", "prop", "fn"
    and "assumption" (see the module docstring). NAME None: every in-scope entry."""
    mine = [p for p in pins if scope(p) == "in" and (name is None or track(p) == name)]
    lemmas = {x["name"] for xs in (props, fns) for x in xs}
    reached: set[str] = set()
    todo = [r for p in mine for k in ("needs", "uses", "calls") for r in _refs(p, k)]
    while todo:
        n = todo.pop()
        if n in reached or n not in lemmas:
            continue
        reached.add(n)
        it = by_name[n]
        todo += _refs(it, "needs") + _refs(it, "uses") + _refs(it, "calls")
    out: dict[str, list[str]] = {"pinned": [p["name"] for p in mine]}
    for k, xs in (("prop", props), ("fn", fns)):
        out[k] = [
            x["name"]
            for x in xs
            if scope(x) == "in" and (name is None or track(x) == name or x["name"] in reached)
        ]
    under: set[str] = set()
    for n in out["pinned"] + out["prop"] + out["fn"]:
        under |= closure_assumptions(by_name, n, cache)
    out["assumption"] = sorted(under)
    return out


def completion_done(
    members: Mapping[str, list[str]],
    proved: set[str],
    translated: set[str],
    settled: set[str],
) -> dict[str, int]:
    """The done obligations of each part of PARTS."""
    return {
        "pinned": sum(n in proved for n in members["pinned"]),
        "props": sum(n in proved for n in members["prop"]),
        "fns": sum(n in proved for n in members["fn"]),
        "translated": sum(n in translated for n in members["fn"]),
        "assumptions": sum(n in settled for n in members["assumption"]),
    }


def settled_names(per_a: Mapping[str, Mapping[str, Any]]) -> set[str]:
    """The settled assumptions: reviewed (with the record), enforced or proved."""
    return {n for n, v in per_a.items() if v["status"] in SETTLED}


def completion(
    members: Mapping[str, list[str]],
    proved: set[str],
    translated: set[str],
    per_a: Mapping[str, Mapping[str, Any]],
    pinned: Mapping[str, Mapping[str, Any]],
) -> dict[str, Any]:
    """A track's completion: done, total, percent, its PARTS (key, label, done, total), the
    clean pinned statements, and the review statuses of its assumptions (an unresolved premise
    counts as "unresolved")."""
    done = completion_done(members, proved, translated, settled_names(per_a))
    totals = {
        "pinned": len(members["pinned"]),
        "props": len(members["prop"]),
        "fns": len(members["fn"]),
        "translated": len(members["fn"]),
        "assumptions": len(members["assumption"]),
    }
    statuses: dict[str, int] = {}
    for a in members["assumption"]:
        s = per_a[a]["status"] if a in per_a else "unresolved"
        statuses[s] = statuses.get(s, 0) + 1
    d, n = sum(done.values()), sum(totals.values())
    return {
        "done": d,
        "total": n,
        "percent": round(100 * d / n, 1) if n else 0.0,
        "parts": [
            {"key": k, "label": lab, "done": done[k], "total": totals[k]} for k, lab in PARTS
        ],
        "clean": sum(pinned[p]["trust"] == "clean" for p in members["pinned"]),
        "assumption_statuses": statuses,
    }


def analyse(
    pins: list[dict[str, Any]],
    props: list[dict[str, Any]],
    fns: list[dict[str, Any]],
    assumptions: list[dict[str, Any]],
    state: Mapping[str, str],
    own_label: str = "own code",
    primary: str | None = None,
    translated: Iterable[str] | None = None,
) -> dict[str, Any]:
    """Everything status.py and the UI show about trust. state: name -> Lean state; primary:
    the track the headline counts (None: every pinned statement); translated: the translated
    functions, which adds "completion" to the headline and to each track's line.
    Returns {"headline", "pinned" (name -> trust of each pinned), "props", "fns",
    "assumptions" (name -> status, detail, how, group, scope, referenced), "groups", "own"}.
    When tracks are used, the headline also has "track" (the primary track, or None) and
    "tracks" (one headline per track, the primary first, then by name, untagged last), and
    "props" and "fns" have "by_track"."""
    items = pins + props + fns
    by_name = {it["name"]: it for it in items + assumptions}
    norm = normalise(assumptions)
    own = own_namespaces(assumptions)
    refs = referenced(items, assumptions)
    per_a: dict[str, dict[str, Any]] = {}
    for a in assumptions:
        per_a[a["name"]] = dict(
            norm[a["name"]], group=group_of(a, own), scope=scope(a), referenced=a["name"] in refs
        )
    labels = group_labels({v["group"] for v in per_a.values()}, own_label)
    groups: list[dict[str, Any]] = []
    for gid, lab in labels.items():
        members = [n for n, v in per_a.items() if v["group"] == gid]
        if not members:
            continue
        st = {s: 0 for s in STATUSES}
        for n in members:
            st[per_a[n]["status"]] += 1
        groups.append(
            {
                "id": gid,
                "label": lab,
                "count": len(members),
                "statuses": st,
                "unreferenced": sum(not per_a[n]["referenced"] for n in members),
                "out_of_scope": sum(per_a[n]["scope"] == "out" for n in members),
                "members": members,
            }
        )

    cache: dict[str, set[str]] = {}
    pinned: dict[str, dict[str, Any]] = {}
    for p in pins:
        under = closure_assumptions(by_name, p["name"], cache)
        # An unresolved premise (a name that is no assumption) is never settled.
        weak = sorted(a for a in under if a not in per_a or per_a[a]["status"] not in SETTLED)
        proved = state.get(p["name"]) == "proved"
        pinned[p["name"]] = {
            "scope": scope(p),
            "trust": "open" if not proved else "trusting" if weak else "clean",
            "assumptions": len(under),
            "unsettled": weak,
            "unresolved": sorted(a for a in under if a not in per_a),
            "agent_only": bool(weak)
            and all(a in per_a and per_a[a]["status"] == "agent-reviewed" for a in weak),
        }
    tracked = uses_tracks(items, primary)
    primary = primary or None
    headline = headline_of([p for p in pins if primary is None or track(p) == primary], pinned)
    if tracked:
        names = sorted(
            {track(p) for p in pins} | ({primary} if primary else set()),
            key=lambda t: (t != primary, t == DEFAULT_TRACK, t),
        )
        headline["track"] = primary
        headline["tracks"] = [
            dict(
                headline_of([p for p in pins if track(p) == t], pinned),
                track=t,
                label=track_label(t),
                primary=t == primary,
            )
            for t in names
        ]
    if translated is not None:
        done_tr = set(translated)
        proved = {n for n, s in state.items() if s == "proved"}

        def of(name: str | None) -> dict[str, Any]:
            members = track_members(pins, props, fns, by_name, name, cache)
            return completion(members, proved, done_tr, per_a, pinned)

        headline["completion"] = of(primary)
        for x in headline.get("tracks", []):
            x["completion"] = of(x["track"])

    def level(xs: list[dict[str, Any]]) -> dict[str, Any]:
        ins = [x for x in xs if scope(x) == "in"]
        out: dict[str, Any] = {
            "total": len(ins),
            "proved": sum(state.get(x["name"]) == "proved" for x in ins),
            "out_of_scope": len(xs) - len(ins),
            "out_of_scope_proved": sum(
                state.get(x["name"]) == "proved" for x in xs if scope(x) == "out"
            ),
        }
        if tracked:
            by = {}
            for x in ins:
                e = by.setdefault(
                    track(x),
                    {"track": track(x), "label": track_label(track(x)), "total": 0, "proved": 0},
                )
                e["total"] += 1
                e["proved"] += state.get(x["name"]) == "proved"
            out["by_track"] = sorted(
                by.values(),
                key=lambda e: (e["track"] != primary, e["track"] == DEFAULT_TRACK, e["track"]),
            )
        return out

    st_all = {s: 0 for s in STATUSES}
    for v in per_a.values():
        st_all[v["status"]] += 1
    return {
        "headline": headline,
        "pinned": pinned,
        "props": level(props),
        "fns": level(fns),
        "assumptions": per_a,
        "groups": groups,
        "own": own,
        "assumption_statuses": st_all,
        "unreferenced": sum(not v["referenced"] for v in per_a.values()),
    }


def group_summary(
    names: Iterable[str], per_a: Mapping[str, Mapping[str, Any]], labels: Mapping[str, str]
) -> str:
    """ "9 own code, 3 folly; 0 reviewed, 1 enforced, 11 unreviewed or unknown" for a set of
    assumption names (the ◆N badge's tooltip and STATUS.md)."""
    by_g: dict[str, int] = {}
    st = {s: 0 for s in STATUSES}
    for n in names:
        v = per_a.get(n)
        if v is None:
            continue
        by_g[v["group"]] = by_g.get(v["group"], 0) + 1
        st[v["status"]] += 1
    parts = [f"{by_g[g]} {lab}" for g, lab in labels.items() if by_g.get(g)]
    settled = ", ".join(
        f"{st[s]} {s}" for s in ("reviewed", "enforced", "proved") if st[s] or s == "reviewed"
    )
    agent = f", {st['agent-reviewed']} agent-reviewed" if st["agent-reviewed"] else ""
    weak = st["unreviewed"] + st["unknown"]
    return ", ".join(parts) + f"; {settled}{agent}, {weak} unreviewed or unknown"
