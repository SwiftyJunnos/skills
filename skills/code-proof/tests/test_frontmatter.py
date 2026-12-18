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

"""SKILL.md's frontmatter must parse in every harness.

Run: python3 skills/code-proof/tests/test_frontmatter.py

Harnesses read it as YAML. The description is a plain scalar, so it must not hold ": " or " #"
(YAML reads a mapping or a comment there), nor start with a character YAML treats specially; and
Agent Skills caps it at 1024 characters. No YAML library needed: the rules are checked directly.
"""

import re
import unittest
from pathlib import Path

SKILL = Path(__file__).resolve().parent.parent / "SKILL.md"


def frontmatter() -> dict[str, str]:
    text = SKILL.read_text()
    m = re.match(r"---\n(.*?)\n---\n", text, re.S)
    assert m, "SKILL.md has no frontmatter"
    fields = {}
    for line in m.group(1).splitlines():
        key, sep, value = line.partition(": ")
        assert sep and re.fullmatch(r"[a-z][a-z-]*", key), (
            f"not a simple 'key: value' line: {line!r}"
        )
        fields[key] = value
    return fields


class Frontmatter(unittest.TestCase):
    def test_name(self) -> None:
        self.assertEqual(frontmatter()["name"], "code-proof")

    def test_description_is_a_valid_plain_scalar(self) -> None:
        d = frontmatter()["description"]
        self.assertLessEqual(len(d), 1024)
        self.assertNotIn(": ", d, "': ' starts a YAML mapping inside the plain scalar")
        self.assertNotIn(" #", d, "' #' starts a YAML comment")
        self.assertFalse(d.endswith(":"))
        self.assertNotIn(
            d[0], "!&*>|'\"%@`{[,?-:#", "a plain scalar cannot start with this character"
        )


if __name__ == "__main__":
    unittest.main()
