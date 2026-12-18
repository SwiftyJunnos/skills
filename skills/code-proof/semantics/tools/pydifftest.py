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

"""Differential test of the Python slice against the pinned CPython.

    pydifftest.py [--frontend PY2LHL] [--jobs N] PROGRAM.py ...

`tools/langdriver.py --lang Python`: the language-neutral driver with
Python's hooks (`Languages/Python/Conformance/oracle/hooks.py`). Each program
carries its cases on lines `# lhl-case: FUNC ARGS_JSON` (JSON arrays are lists;
`{"tuple": [...]}` is a tuple); a program whose first line is
`# expect-reject: REASON` must be rejected for REASON. The oracle is
`Languages/Python/Conformance/oracle/oracle.py` under the pinned interpreter. A
case is dropped only when both sides fail to decide it alike: Lean `RESOURCE`
against a CPython MemoryError or value, Lean `FUEL` against an oracle `TIMEOUT`.
Verdicts and exit code: `tools/langdriver.py`.
"""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import langdriver  # noqa: E402

if __name__ == "__main__":
    langdriver.main(["--lang", "Python", *sys.argv[1:]])
