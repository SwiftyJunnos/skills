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

"""Fetch corpora pinned in corpora/manifest.toml into $LEANSEM_CORPORA.

Usage: ci/fetch-corpora.py NAME...   (e.g. cpython)

Each NAME is a table of the manifest: `repository` on GitHub, `commit` (a tag or a
commit), `paths` (files, or directories ending in `/`). It is checked out shallow and
sparse into $LEANSEM_CORPORA/NAME (default corpora/fetched/NAME), only those paths.
Re-running at the same commit does nothing. Needs git and network; standard library only.
"""

from __future__ import annotations

import os
import subprocess
import sys
import tomllib
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def git(cwd: str, *args: str) -> str:
    return subprocess.run(
        ["git", *args], cwd=cwd, check=True, text=True, capture_output=True
    ).stdout.strip()


def fetch(name: str, entry: dict, dest_root: str) -> None:
    dest = os.path.join(dest_root, name)
    stamp = os.path.join(dest, ".fetched-commit")
    if os.path.exists(stamp) and Path(stamp).read_text().strip() == entry["commit"]:
        print(f"fetch-corpora: {name} at {entry['commit']} (already)")
        return
    os.makedirs(dest, exist_ok=True)
    if not os.path.isdir(os.path.join(dest, ".git")):
        git(dest, "init", "-q")
        git(dest, "remote", "add", "origin", f"https://github.com/{entry['repository']}")
    git(dest, "sparse-checkout", "set", "--no-cone", *["/" + p for p in entry["paths"]])
    git(dest, "fetch", "-q", "--depth", "1", "origin", entry["commit"])
    git(dest, "checkout", "-q", "--force", "FETCH_HEAD")
    with open(stamp, "w") as f:
        f.write(entry["commit"] + "\n")
    print(f"fetch-corpora: {name} at {entry['commit']} ({entry['repository']})")


def main() -> None:
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    with open(os.path.join(ROOT, "corpora", "manifest.toml"), "rb") as f:
        manifest = tomllib.load(f)
    dest_root = os.environ.get("LEANSEM_CORPORA") or os.path.join(ROOT, "corpora", "fetched")
    for name in sys.argv[1:]:
        entry = manifest.get(name)
        if not isinstance(entry, dict) or not {"repository", "commit", "paths"} <= entry.keys():
            sys.exit(
                f"fetch-corpora: no corpus {name!r} with repository, commit and paths "
                "in corpora/manifest.toml"
            )
        fetch(name, entry, dest_root)


if __name__ == "__main__":
    main()
