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

"""`scope_note` on obligations.toml entries: checked by obligations.py, rendered by status.py.

No Lean and no network: the probe's states are given, as status.py would compute them.
Run: python3 skills/code-proof/tests/test_scope_note.py
"""

import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
sys.path.insert(0, str(SCRIPTS))
import obligations  # noqa: E402
import status  # noqa: E402

LEDGER = """
imports = ["P"]

[[fn]]
name = "f"
theorem = "P.f_eq"

[[prop]]
name = "lemma_a"
theorem = "P.lemma_a"
uses = ["f"]
scope_note = "old-base translation (abc123)"

[[pinned]]
name = "main"
theorem = "P.main"
needs = ["lemma_a"]

[[pinned]]
name = "side"
theorem = "P.side"
scope_note = "LP64 | ILP32 builds"
"""


def load(text: str) -> obligations.Obligations:
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / "obligations.toml").write_text(text)
        return obligations.load(Path(d))


def render(ob: obligations.Obligations) -> tuple[str, dict[str, Any]]:
    items = ob.pins + ob.props + ob.fns
    state = {it["name"]: "proved" for it in items}
    extra: dict[str, list[str]] = {}
    c = status.counts(ob.fns, ob.props, ob.pins, ob.assumptions, state, set(), [])
    md = status.render(ob.fns, ob.props, ob.pins, ob.assumptions, state, extra, [], set(), c)
    js = status.status_json(
        ob.fns, ob.props, ob.pins, ob.assumptions, state, extra, set(), [], c, "now"
    )
    return md, js


def row(md: str, kind: str, name: str) -> str:
    return next(x for x in md.splitlines() if x.startswith(f"| {kind} | {name} |"))


class ScopeNoteTest(unittest.TestCase):
    def test_rendered_as_row_suffix(self) -> None:
        ob = load(LEDGER)
        self.assertEqual(ob.errors, [])
        md, _ = render(ob)
        self.assertEqual(
            row(md, "prop", "lemma_a"),
            "| prop | lemma_a | `P.lemma_a` |  | proved; scope: old-base translation (abc123) |",
        )

    def test_pipe_escaped_in_table(self) -> None:
        md, _ = render(load(LEDGER))
        self.assertTrue(row(md, "pinned", "side").endswith("; scope: LP64 \\| ILP32 builds |"))

    def test_rows_without_note_unchanged(self) -> None:
        plain = load(LEDGER.replace('scope_note = "old-base translation (abc123)"\n', ""))
        noted = load(LEDGER)
        md_plain, _ = render(plain)
        md_noted, _ = render(noted)
        for kind, name in (("pinned", "main"), ("fn", "f")):
            self.assertEqual(row(md_noted, kind, name), row(md_plain, kind, name))
            self.assertNotIn("scope:", row(md_noted, kind, name))
        self.assertEqual(
            row(md_plain, "prop", "lemma_a"),
            "| prop | lemma_a | `P.lemma_a` |  | proved |",
        )

    def test_no_note_no_change_anywhere(self) -> None:
        bare = LEDGER.replace('scope_note = "old-base translation (abc123)"\n', "")
        bare = bare.replace('scope_note = "LP64 | ILP32 builds"\n', "")
        md, js = render(load(bare))
        self.assertNotIn("scope:", md)
        self.assertFalse(any("scope_note" in e for e in js["items"]))

    def test_counts_unchanged(self) -> None:
        bare = LEDGER.replace('scope_note = "old-base translation (abc123)"\n', "")
        _, js_bare = render(load(bare))
        _, js_noted = render(load(LEDGER))
        self.assertEqual(js_bare["summary"], js_noted["summary"])

    def test_status_json_item(self) -> None:
        _, js = render(load(LEDGER))
        by = {e["name"]: e for e in js["items"]}
        self.assertEqual(by["lemma_a"]["scope_note"], "old-base translation (abc123)")
        self.assertEqual(by["side"]["scope_note"], "LP64 | ILP32 builds")
        self.assertNotIn("scope_note", by["main"])
        self.assertEqual(by["lemma_a"]["scope"], "in")

    def test_malformed_rejected(self) -> None:
        for bad in ('""', '"   "', '"""a\nb"""', "3", '["a"]'):
            ob = load(LEDGER.replace('"old-base translation (abc123)"', bad))
            self.assertEqual(
                ob.errors,
                ["obligations.toml: prop lemma_a: scope_note must be one line of text"],
                bad,
            )


if __name__ == "__main__":
    unittest.main()
