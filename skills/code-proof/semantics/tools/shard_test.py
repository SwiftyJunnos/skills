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

"""tools/shard.py: for every N, the shards 1/N..N/N partition the list (each
item in exactly one shard), roughly balanced, independent of the input order
and of the directory above a program's last two path components; adding a
program moves no other; and only canonical specs are accepted. Standard
library only."""

import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import shard  # noqa: E402

items = [f"/tmp/a/gen/int{i % 3}/p{i:04d}.cpp" for i in range(600)]
shuffled = random.Random(0).sample(items, len(items))
for n in range(1, 12):
    parts = [shard.select(shuffled, f"{i}/{n}") for i in range(1, n + 1)]
    assert sorted(p for part in parts for p in part) == sorted(items), n
    assert max(map(len, parts)) <= 1.5 * len(items) / n + 5, (n, list(map(len, parts)))
    moved = [shard.select([p.replace("/tmp/a/", "/tmp/b/") for p in items], f"{i}/{n}") for i in range(1, n + 1)]
    assert [[p.replace("/tmp/b/", "/tmp/a/") for p in part] for part in moved] == parts, n
    grown = [shard.select(items + ["/tmp/a/gen/int0/new.cpp"], f"{i}/{n}") for i in range(1, n + 1)]
    assert [[p for p in g if not p.endswith("new.cpp")] for g in grown] == parts, n
assert shard.select(items, None) == sorted(items)
for bad in ("0/3", "4/3", "x/3", "3", "1/0", "01/6", " 1/6", "+1/6", "1/6 ", "1 / 6"):
    try:
        shard.parse(bad)
    except SystemExit:
        continue
    sys.exit(f"shard_test: {bad!r} accepted")
out = subprocess.run(
    [sys.executable, os.path.join(HERE, "shard.py"), "2/3", *shuffled],
    capture_output=True, text=True, check=True,
).stdout.split()
assert out == shard.select(items, "2/3")

print("shard_test: ok")
