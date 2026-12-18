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

"""Sharding a gate's program list across CI jobs. Shard I/N keeps the programs
whose name (the last two path components, so a list under a fresh temporary
directory shards the same in every run) hashes to I-1 mod N: the N shards
partition the list, so a gate passes on the whole list exactly when it passes on
every shard, and adding a program moves no other one to another shard (each
shard's results store stays warm).

    shard.py I/N PATH ...    prints the shard's paths, sorted, one per line

Used by `ci/check.sh` and the `--shard` options of the drivers. Only the
canonical form `I/N` (decimal, no sign, spaces or leading zeros, 1 <= I <= N)
is accepted. Standard library only."""

from __future__ import annotations

import hashlib
import os
import re
import sys

SPEC = re.compile(r"([1-9][0-9]*)/([1-9][0-9]*)")


def parse(spec: str | None) -> tuple[int, int]:
    """`I/N` as (I, N); None or empty is the whole list, 1/1."""
    if not spec:
        return 1, 1
    m = SPEC.fullmatch(spec)
    if m is None:
        raise SystemExit(f"shard: {spec!r} is not I/N")
    i, n = int(m.group(1)), int(m.group(2))
    if i > n:
        raise SystemExit(f"shard: {spec!r} needs I <= N")
    return i, n


def index(path: str, n: int) -> int:
    """The shard (0-based) of `path` among n."""
    name = "/".join(os.path.normpath(path).split(os.sep)[-2:])
    return int.from_bytes(hashlib.sha256(name.encode()).digest()[:8], "big") % n


def select(items: list[str], spec: str | None) -> list[str]:
    i, n = parse(spec)
    return sorted(p for p in items if index(p, n) == i - 1)


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("usage: shard.py I/N PATH ...")
    for p in select(sys.argv[2:], sys.argv[1]):
        print(p)
