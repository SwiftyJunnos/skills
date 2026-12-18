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

"""List the tracked `.lean` files that are not modules of Lean's module system.

    module_check.py [FILE...]

A file is a module when the first line of its header that is neither blank nor inside a
comment (`--` to the end of the line; `/- ... -/`, which nests, doc comments included) is
exactly `module`; a comment separates tokens, as Lean reads it (`mod/- -/ule` is not
`module`). A `module` line anywhere else (later in the file, inside a comment) does
not count. Without arguments, checks `git ls-files '*.lean'`. Prints each file that is not a
module and exits 1 if there is one. Standard library only.
"""

from __future__ import annotations

import subprocess
import sys


def first_code_line(text: str) -> str:
    """The first line of `text` with anything outside comments, stripped of them."""
    depth = 0
    i, n = 0, len(text)
    line: list[str] = []
    while i < n:
        if text.startswith("/-", i):
            if depth == 0:
                line.append(" ")  # a comment separates tokens, as Lean reads it
            depth += 1
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth > 0:
            i += 1
        elif text.startswith("--", i):
            line.append(" ")
            while i < n and text[i] != "\n":
                i += 1
        elif text[i] == "\n":
            if "".join(line).strip():
                return "".join(line).strip()
            line = []
            i += 1
        else:
            line.append(text[i])
            i += 1
    return "".join(line).strip()


def is_module(text: str) -> bool:
    return first_code_line(text) == "module"


def main() -> None:
    files = sys.argv[1:] or [
        f
        for f in subprocess.run(
            ["git", "ls-files", "-z", "*.lean"], capture_output=True, text=True, check=True
        ).stdout.split("\0")
        if f
    ]
    bad = [f for f in files if not is_module(open(f, encoding="utf-8").read())]
    for f in bad:
        print(f)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
