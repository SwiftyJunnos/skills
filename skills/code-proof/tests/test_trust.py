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

"""skills/code-proof/scripts/trust.py: review status, assumption groups, scope and the headline.

FREE_TEXT are review statuses in the forms a large project's TRUST.md used (one per row kind,
reworded): free text, which never counts as a status. Set LHL_TRUST_PROJECT to a project
directory to also check its own obligations.toml.
"""

import os
import sys
import tomllib
import unittest
from datetime import date
from pathlib import Path
from typing import Any

SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
sys.path.insert(0, str(SCRIPTS))
import trust  # noqa: E402 (importable only after the sys.path insert)

FREE_TEXT = [
    "A",
    (
        "A (an obligation of step 3: program order under one fencing token; discharged by the "
        "composition lemma pending decision 3)"
    ),
    "A (construction state, as the answer premises)",
    "A (functional check pending)",
    'A (TODO-translate "relay census")',
    "A (boundary, documented; modelling considered)",
    "A (checker planned)",
    "A (classifications reviewed per entry)",
    "A (cross-invocation state: to be discharged by composition)",
    "A (each with its discharge named)",
    "A (interface)",
    "A (known violation V-3)",
    "A (named hypothesis, pending decision 16)",
    "A (owner row)",
    "A (reviewed exception)",
    'A (reviewed exception, extended once; rests on "Allocation does not fail")',
    (
        'A (reviewed exception; rests on "Allocation does not fail"; to enforce: a checker, '
        "TODO-translate)"
    ),
    "A (reviewed exceptions, unreviewed by a human)",
    "A (unreviewed)",
    "A (unreviewed; classification in TODO-translate.md)",
    "A, accepted (owner)",
    "A, accepted (owner); proof planned",
    (
        "A, explicit, and weaker than the premise it replaces. To be discharged by "
        "translating the client's request path"
    ),
    "A, partly enforced: the classifier runs in check.sh in report-only mode; 467 items open",
    (
        "A, unenforced premise of non-pinned theorems, pending a decision (the statement "
        "notes, decision 3)"
    ),
    (
        "A: CODE (discharged by a later swap), INIT (by translating the constructor), JOB "
        "(live-checked)"
    ),
    "B (client boundary); used by a theorem now derivable from the store model (scratch): a lemma",
    "E",
    "E (63 + 1) + A (16 + 3, rows below)",
    "E (census), unreviewed",
    "E (checked; concurrency not established)",
    "E (config check)",
    "E (pending the frontend pin)",
    "E for (a)-(c); A for (1)-(3)",
    "L (library models, differentially tested)",
    "L (library), B (client)",
    (
        "L, library rule, enforced by test (2026-10-29). TODO: replace by translating the "
        "serializer and decoder"
    ),
    "T, open",
    "Step now a theorem over the store model (scratch): a lemma (answer ok), step_of_bind_unknown",
    "accepted (owner)",
    "approved (lead, decisions 39 and 45, option (a)), unreviewed",
    "approved plan (lead, 2026-11-07), unreviewed; the hypotheses below are named",
    "assumed",
    "assumption (lead ruling: runtime-input tools by name), unreviewed",
    "assumption pending triage",
    "assumption, reviewed by reading",
    "assumption, unchecked",
    "assumption, unchecked (fairness); false under the production configuration",
    (
        "assumption, unchecked; inherits the store glue's refutation for schedules with a "
        "concurrent migration"
    ),
    "assumption, unchecked; refuted by counterexample 3 for schedules with a concurrent migration",
    "built, unreviewed (scratch tree, not pinned): A, awaiting review of the store model",
    "claimed (pinned)",
    "claimed (pinned, restated)",
    "clock bound enforced; decoder intervals assumptions (as before)",
    "code-enforceable (config) + reading",
    "draft",
    "enforced (E)",
    "environment assumption (clock skew, stable flags), unchecked; unreviewed",
    "environment boundary, unchecked; unreviewed",
    "environment contract",
    (
        "environment timing assumption plus a latency bound that nothing in the code "
        "enforces, unchecked;"
    ),
    "fixed (protocol modules); other modules pending integration",
    "flag premise (cleanup off, its default); unreviewed",
    "hypothesis (open)",
    "in the pin; no claimed theorem uses it yet (P once used)",
    (
        "kill-switch conditions, stated in the theorem names ((a)-(d)); (e) a mode-flag "
        "premise; unreviewed"
    ),
    "n/a (witness)",
    "named hypothesis (lead ruling 4), unreviewed",
    "named hypothesis, TODO-translate (lead ruling 3), unreviewed",
    "named obligations (the bootstrap fact)",
    "no trust (over-approximation); the interleaving condition enforced",
    (
        "now a consequence of the store model (scratch): (R1) a lemma step_log; (R2) a lemma "
        "step_mono"
    ),
    "obligation of C1-C3",
    "open",
    "open (composition across designated calls)",
    "open (decision 1)",
    'open; named premise (i) "the job does not run again once the tasks run" stands',
    "owner-owned",
    "pending (3.1/3.4)",
    "proved (both halves, the read side, the composition per attempt and the retry loop)",
    "proved under the premise; premise checker-enforced; overlay contracts trusted",
    "proved under the premises (whole module); false when the client factory fails (finding)",
    "proved; the clock premise enforced",
    "replaced (2026-10-21): a theorem proves the step from the translation; what remains is",
    "representation premise (lead, 2026-11-08), unreviewed",
    "resolved",
    "resolved (removed)",
    "reviewed (owner, 2026-10-14)",
    "reviewed (owner, 2026-10-14) (scope corrected 2026-10-14)",
    "reviewed exception",
    "scope assumption (API maintainers, 2026-11-12); still open with them; unreviewed",
    "scope assumption, known violated (counterexample 1, replayed); unreviewed",
    "structural model premise; unreviewed",
    'superseded (no live premise); see the row "client return and reported result"',
    (
        "trusted model assumption, narrowed to the three rows below; known violated "
        "(replayed); unreviewed"
    ),
    "trusted model fact, unchecked; unreviewed",
    (
        "trusted premise, discharged for point locks; known violated for range locks "
        "(replayed); unreviewed"
    ),
    "unreviewed (A)",
    "unreviewed (A: (c) on opt builds; P: (c) on debug builds; E: out_nonnull)",
    "unreviewed (A: 1, 2; P: 3, 4)",
    "unreviewed (A: noClo, ptr, table, sync, args; P: rusage)",
    "unreviewed (E + O)",
    "unreviewed (E)",
    "unreviewed (O)",
    "unreviewed (workaround)",
    "unreviewed; OPEN premises (4)-(5)",
]


def node(name: str, **kw: Any) -> dict[str, Any]:
    return dict({"name": name}, **kw)


RECORD = {"reviewed_by": "Ada Lovelace", "reviewed_on": "2026-10-14", "review_evidence": "x.lean"}


class Status(unittest.TestCase):
    def test_explicit_statuses(self) -> None:
        for st in ("unreviewed", "enforced", "proved", "unknown"):
            self.assertEqual(trust.own_status({"status": st}), (st, st, "explicit"))
        self.assertEqual(
            trust.own_status({"status": "enforced", "status_detail": "E (a checker)"}),
            ("enforced", "E (a checker)", "explicit"),
        )

    def test_free_text_is_unknown(self) -> None:
        negations = ["never reviewed", "not completely enforced", "cannot be proved"]
        approvals = ["approved plan", "reviewed by an agent", "coordinator approved", "Reviewed"]
        for text in negations + approvals + FREE_TEXT:
            with self.subTest(text=text):
                self.assertEqual(trust.own_status({"status": text}), ("unknown", text, "text"))

    def test_missing_status_is_unknown(self) -> None:
        self.assertEqual(trust.own_status({}), ("unknown", "", "none"))
        self.assertEqual(trust.own_status({"status": "  "}), ("unknown", "  ", "none"))

    def test_reviewed_needs_who_when_and_evidence(self) -> None:
        st, detail, how = trust.own_status({"status": "reviewed"})
        self.assertEqual((st, how), ("unreviewed", "unrecorded"))
        self.assertIn("no reviewed_by, reviewed_on, review_evidence", detail)
        for key in RECORD:
            partial = dict(RECORD, status="reviewed")
            del partial[key]
            with self.subTest(missing=key):
                self.assertEqual(trust.own_status(partial)[0], "unreviewed")
        full = dict(RECORD, status="reviewed", status_detail="reviewed (owner)")
        self.assertEqual(trust.own_status(full), ("reviewed", "reviewed (owner)", "explicit"))
        self.assertEqual(
            trust.own_status(dict(full, reviewed_on=date(2026, 10, 14)))[0], "reviewed"
        )  # a TOML date
        for bad in ("14/10/2026", "", 20261014):
            with self.subTest(reviewed_on=bad):
                self.assertEqual(trust.own_status(dict(full, reviewed_on=bad))[0], "unreviewed")
        self.assertEqual(trust.own_status(dict(full, reviewed_by=" "))[0], "unreviewed")

    def test_agent_reviewed(self) -> None:
        self.assertEqual(
            trust.own_status({"status": "agent-reviewed", "status_detail": "reviews/x.md"}),
            ("agent-reviewed", "reviews/x.md", "explicit"),
        )
        self.assertNotIn("agent-reviewed", trust.SETTLED)
        # An agent's or a coordinator's review in free text is no status at all.
        for text in (
            "fresh-agent review: reviews/overlay-1a2b.md approve",
            "reviewed by a fresh agent (2026-11-18)",
            "A (agent review, reviews/x.md)",
            "reviewed (owner, 2026-11-18) after a fresh-agent review",
            "accepted by the lead",
            "Agent-reviewed",
        ):
            with self.subTest(text=text):
                self.assertEqual(trust.own_status({"status": text})[0], "unknown")

    def test_free_text_never_clean(self) -> None:
        texts = ["never reviewed", "not completely enforced", "cannot be proved", "approved plan"]
        assumptions = [node(f"a{i}", status=t) for i, t in enumerate(texts)]
        pins = [node(f"p{i}", assumes=[f"a{i}"]) for i in range(len(texts))]
        t = trust.analyse(pins, [], [], assumptions, {p["name"]: "proved" for p in pins})
        self.assertEqual((t["headline"]["clean"], t["headline"]["trusting"]), (0, len(texts)))
        self.assertEqual(t["assumptions"]["a0"]["detail"], "never reviewed")

    def test_explicit_status_and_covered_by(self) -> None:
        rows = [
            node("TRUST: env", status="reviewed", status_detail="reviewed (owner)", **RECORD),
            node("TRUST: bare", status="reviewed"),
            node("f", status="assumed", covered_by="TRUST: env"),
            node("g", status="unreviewed", status_detail="unreviewed (A)", covered_by="env"),
            node("h", status="assumed"),
            node("k", status="enforced", covered_by="TRUST: env"),
            node("m", covered_by="bare"),
        ]
        n = trust.normalise(rows)
        self.assertEqual(
            n["TRUST: env"], {"status": "reviewed", "detail": "reviewed (owner)", "how": "explicit"}
        )
        self.assertEqual(n["f"]["status"], "reviewed")  # inherits the row's
        self.assertEqual(n["f"]["how"], "covered")
        self.assertIn("covered by TRUST: env", n["f"]["detail"])
        self.assertEqual(n["g"]["status"], "unreviewed")  # its own explicit status wins
        self.assertEqual(n["h"]["status"], "unknown")
        self.assertEqual(n["k"]["status"], "enforced")
        self.assertEqual(n["m"]["status"], "unreviewed")  # the row's "reviewed" has no record
        n = trust.normalise(
            [node("x", status="agent-reviewed", status_detail="reviews/x.md approve")]
        )
        self.assertEqual((n["x"]["status"], n["x"]["how"]), ("agent-reviewed", "explicit"))


class Groups(unittest.TestCase):
    def test_groups(self) -> None:
        a = [
            node("acme::svc::Shard::open"),
            node("acme::svc::Txn::commit"),
            node("acme::core::Log::put"),
            node("acme::core::Log::get"),
            node("apache::thrift::Serializer::read"),
            node("rocksdb::DB::Get"),
            node("acme::kv_rocksdb::openRocksDB"),
            node("folly::IOBuf::copy"),
            node("std::make_shared<acme::svc::X>"),
            node("fmt::format"),
            node("TRACE_POINT"),
            node("TRUST: Concurrency", kind="contract"),
            node("TRUST: Store model", kind="model"),
            node("other::lib::f", group="Thrift"),
            node("x::y", group="vendored"),
        ]
        own = trust.own_namespaces(a)
        self.assertEqual(own, ["acme::core", "acme::svc"])
        g = {x["name"]: trust.group_of(x, own) for x in a}
        self.assertEqual(g["acme::svc::Shard::open"], "own")
        self.assertEqual(g["apache::thrift::Serializer::read"], "thrift")
        self.assertEqual(g["rocksdb::DB::Get"], "rocksdb")
        self.assertEqual(g["acme::kv_rocksdb::openRocksDB"], "rocksdb")
        self.assertEqual(g["folly::IOBuf::copy"], "folly")
        self.assertEqual(g["std::make_shared<acme::svc::X>"], "std")
        self.assertEqual(g["fmt::format"], "other")
        self.assertEqual(g["TRACE_POINT"], "other")
        self.assertEqual(g["TRUST: Concurrency"], "trust")
        self.assertEqual(g["TRUST: Store model"], "model")
        self.assertEqual(g["other::lib::f"], "thrift")  # an explicit group, by label
        self.assertEqual(g["x::y"], "vendored")  # a group of its own
        labels = trust.group_labels(set(g.values()), "acme")
        self.assertEqual(list(labels)[:6], ["own", "thrift", "rocksdb", "folly", "std", "other"])
        self.assertEqual(list(labels)[-3:], ["vendored", "trust", "model"])
        self.assertEqual(labels["own"], "acme")


class Headline(unittest.TestCase):
    def setUp(self) -> None:
        self.assumptions = [
            node("acme::a::f", status="reviewed", **RECORD),
            node("acme::a::g", status="assumed"),
            node("folly::h", status="enforced", status_detail="enforced (E)"),
            node("TRUST: row", status="unreviewed", status_detail="unreviewed (A)"),
            node("acme::a::unused", status="assumed"),
            node("acme::a::covered", status="assumed", covered_by="TRUST: row2"),
            node("TRUST: row2", status="reviewed", status_detail="reviewed (owner)", **RECORD),
        ]
        self.fns = [
            node("f1", assumes=["acme::a::f", "folly::h"]),
            node("f2", assumes=["acme::a::g"]),
            node("f3", calls=["f1"], assumes=["acme::a::covered"]),
            node("f4", assumes=["TRUST: row"], scope="out"),
        ]
        self.props = [node("q1", uses=["f2"])]
        self.pins = [
            node("clean", uses=["f3"]),
            node("weak", needs=["q1"]),
            node("open", uses=["f1"]),
            node("outside", uses=["f4"], scope="out"),
        ]
        self.state = {
            "clean": "proved",
            "weak": "proved",
            "open": "sorry",
            "outside": "proved",
            "f1": "proved",
            "f2": "proved",
            "f3": "missing",
            "f4": "proved",
            "q1": "proved",
        }

    def test_states(self) -> None:
        t = trust.analyse(self.pins, self.props, self.fns, self.assumptions, self.state, "acme")
        self.assertEqual(
            t["headline"],
            {
                "total": 3,
                "proved": 2,
                "clean": 1,
                "trusting": 1,
                "open": 1,
                "out_of_scope": 1,
                "percent": 66.7,
                "trusting_assumptions": 1,
                "trusting_agent": 0,
            },
        )
        self.assertEqual(t["pinned"]["weak"]["unsettled"], ["acme::a::g"])
        self.assertEqual(
            t["pinned"]["clean"]["trust"], "clean"
        )  # f3 -> f1: reviewed, enforced, covered
        self.assertEqual(t["pinned"]["outside"]["scope"], "out")
        self.assertEqual(
            t["fns"], {"total": 3, "proved": 2, "out_of_scope": 1, "out_of_scope_proved": 1}
        )
        self.assertFalse(t["assumptions"]["acme::a::unused"]["referenced"])
        self.assertTrue(
            t["assumptions"]["TRUST: row2"]["referenced"]
        )  # covers a referenced contract
        self.assertEqual(t["unreferenced"], 1)
        own = next(g for g in t["groups"] if g["id"] == "own")
        self.assertEqual((own["label"], own["count"], own["unreferenced"]), ("acme", 4, 1))
        self.assertEqual(
            own["statuses"],
            {
                "unreviewed": 0,
                "agent-reviewed": 0,
                "reviewed": 2,
                "enforced": 0,
                "proved": 0,
                "unknown": 2,
            },
        )

    def test_agent_reviewed_is_not_settled(self) -> None:
        self.assumptions[1]["status"] = "agent-reviewed"  # acme::a::g, under "weak"
        t = trust.analyse(self.pins, self.props, self.fns, self.assumptions, self.state, "acme")
        self.assertEqual(t["pinned"]["weak"]["trust"], "trusting")
        self.assertTrue(t["pinned"]["weak"]["agent_only"])
        self.assertEqual((t["headline"]["trusting"], t["headline"]["trusting_agent"]), (1, 1))
        self.assertEqual(t["assumption_statuses"]["agent-reviewed"], 1)
        labels = {g["id"]: g["label"] for g in t["groups"]}
        s = trust.group_summary(["acme::a::f", "acme::a::g"], t["assumptions"], labels)
        self.assertEqual(s, "2 acme; 1 reviewed, 1 agent-reviewed, 0 unreviewed or unknown")
        # an unresolved premise beside agent-reviewed ones is not agent-only
        self.pins[1]["assumes"] = ["nope"]
        t = trust.analyse(self.pins, self.props, self.fns, self.assumptions, self.state, "acme")
        self.assertFalse(t["pinned"]["weak"]["agent_only"])

    def test_tracks(self) -> None:
        self.pins[0]["track"] = "main"  # clean
        self.pins[1]["track"] = "main"  # weak: trusting
        self.pins[3]["track"] = "main"  # outside: out of scope
        self.pins.append(node("old", uses=["f1"], track="earlier work"))
        self.state["old"] = "proved"
        self.props[0]["track"] = "main"
        t = trust.analyse(
            self.pins, self.props, self.fns, self.assumptions, self.state, "acme", "main"
        )
        hd = t["headline"]
        self.assertEqual(
            (
                hd["track"],
                hd["total"],
                hd["proved"],
                hd["clean"],
                hd["trusting"],
                hd["open"],
                hd["out_of_scope"],
            ),
            ("main", 2, 2, 1, 1, 0, 1),
        )
        self.assertEqual(
            [(x["label"], x["proved"], x["total"], x["primary"]) for x in hd["tracks"]],
            [("main", 2, 2, True), ("earlier work", 1, 1, False), ("untagged", 0, 1, False)],
        )
        self.assertEqual(
            [(x["label"], x["proved"], x["total"]) for x in t["props"]["by_track"]],
            [("main", 1, 1)],
        )
        # without a primary track the headline is every pinned statement, with a line per track
        t = trust.analyse(self.pins, self.props, self.fns, self.assumptions, self.state, "acme")
        self.assertEqual((t["headline"]["track"], t["headline"]["total"]), (None, 4))
        self.assertEqual(len(t["headline"]["tracks"]), 3)

    def test_completion(self) -> None:
        t = trust.analyse(self.pins, self.props, self.fns, self.assumptions, self.state, "acme")
        self.assertNotIn("completion", t["headline"])  # only when told what is translated
        t = trust.analyse(
            self.pins, self.props, self.fns, self.assumptions, self.state, "acme", None, {"f1"}
        )
        c = t["headline"]["completion"]
        # 3 pinned (outside is out of scope), q1, f1-f3 (f4 is out of scope) proved and
        # translated, and the 4 assumptions under them (acme::a::g is not settled)
        self.assertEqual(
            [(x["key"], x["done"], x["total"]) for x in c["parts"]],
            [
                ("pinned", 2, 3),
                ("props", 1, 1),
                ("fns", 2, 3),
                ("translated", 1, 3),
                ("assumptions", 3, 4),
            ],
        )
        self.assertEqual((c["done"], c["total"], c["percent"]), (9, 14, 64.3))
        self.assertEqual(c["clean"], 1)  # weak is proved, not clean
        self.assertEqual(c["assumption_statuses"], {"reviewed": 2, "enforced": 1, "unknown": 1})
        self.pins[1]["assumes"] = ["nope"]  # an unresolved premise is never done
        t = trust.analyse(
            self.pins, self.props, self.fns, self.assumptions, self.state, "acme", None, set()
        )
        c = t["headline"]["completion"]
        self.assertEqual((c["parts"][-1]["done"], c["parts"][-1]["total"]), (3, 5))
        self.assertEqual(c["assumption_statuses"]["unresolved"], 1)

    def test_completion_by_track(self) -> None:
        for i in (0, 1, 3):  # clean, weak and outside (out of scope)
            self.pins[i]["track"] = "main"
        self.pins.append(node("old", uses=["f1"], track="earlier work"))
        self.state["old"] = "proved"
        self.fns.append(node("f5", track="main"))  # tagged, reached by no statement
        t = trust.analyse(
            self.pins, self.props, self.fns, self.assumptions, self.state, "acme", "main", {"f1"}
        )
        hd = t["headline"]
        by_name = {x["name"]: x for x in self.pins + self.props + self.fns + self.assumptions}
        members = trust.track_members(self.pins, self.props, self.fns, by_name, "main")
        # q1 and f1-f3 are untagged but reached from main's statements (needs, uses, calls)
        self.assertEqual(
            {k: sorted(v) for k, v in members.items()},
            {
                "pinned": ["clean", "weak"],
                "prop": ["q1"],
                "fn": ["f1", "f2", "f3", "f5"],
                "assumption": ["acme::a::covered", "acme::a::f", "acme::a::g", "folly::h"],
            },
        )
        self.assertEqual((hd["completion"]["done"], hd["completion"]["total"]), (9, 15))
        old = next(x for x in hd["tracks"] if x["track"] == "earlier work")["completion"]
        self.assertEqual((old["done"], old["total"], old["percent"]), (5, 5, 100.0))

    def test_without_new_fields(self) -> None:
        for x in self.pins + self.fns:
            x.pop("scope", None)
        for a in self.assumptions:
            a.pop("covered_by", None)
            a.pop("status_detail", None)
        t = trust.analyse(self.pins, self.props, self.fns, self.assumptions, self.state)
        self.assertEqual(t["headline"]["total"], 4)
        self.assertNotIn("tracks", t["headline"])
        self.assertNotIn("by_track", t["fns"])
        self.assertEqual(t["headline"]["out_of_scope"], 0)
        self.assertEqual(
            t["pinned"]["clean"]["trust"], "trusting"
        )  # the covered contract is unknown now

    def test_summary_text(self) -> None:
        t = trust.analyse(self.pins, self.props, self.fns, self.assumptions, self.state, "acme")
        labels = {g["id"]: g["label"] for g in t["groups"]}
        s = trust.group_summary(["acme::a::f", "acme::a::g", "folly::h"], t["assumptions"], labels)
        self.assertEqual(s, "2 acme, 1 folly; 1 reviewed, 1 enforced, 1 unreviewed or unknown")


@unittest.skipUnless(
    os.environ.get("LHL_TRUST_PROJECT"), "set LHL_TRUST_PROJECT to check a project"
)
class RealProject(unittest.TestCase):
    def test_every_status_maps(self) -> None:
        d = tomllib.loads((Path(os.environ["LHL_TRUST_PROJECT"]) / "obligations.toml").read_text())
        for a in d.get("assumption", []):
            st, _, how = trust.own_status(a)
            self.assertIn(st, trust.STATUSES)
            if how == "explicit":
                self.assertEqual(st, a["status"])
            else:
                self.assertNotIn(st, trust.SETTLED, a)


if __name__ == "__main__":
    unittest.main()
