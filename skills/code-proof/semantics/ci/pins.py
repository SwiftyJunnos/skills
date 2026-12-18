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

"""Write CI step outputs from the pin files, so the workflow has one source of truth.

    ci/pins.py <Lang>   ->  oracle_version=..., and per corpus used by <Lang>:
                            <name>_repository, <name>_commit, <name>_paths (newline-separated)
"""

import os
import sys
import tomllib

lang = sys.argv[1]
with open(f"Languages/{lang}/oracle.toml", "rb") as f:
    oracle = tomllib.load(f)
with open("corpora/manifest.toml", "rb") as f:
    corpora = tomllib.load(f)
# A compiler pin's `version`; a pin of an instruction set has `isa_version` instead.
lines = [f"oracle_version={oracle.get('version', oracle.get('isa_version'))}"]
used = [n for n, c in corpora.items() if lang in c.get("langs", [])]
lines.append(f"corpora={' '.join(used)}")
for name in used:
    c = corpora[name]
    lines += [f"{name}_repository={c['repository']}", f"{name}_commit={c['commit']}"]
    lines += [f"{name}_paths<<EOF", *c["paths"], "EOF"]
with open(os.environ.get("GITHUB_OUTPUT", "/dev/stdout"), "a") as out:
    out.write("\n".join(lines) + "\n")
