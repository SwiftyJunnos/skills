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

"""The AST node kinds of the pinned compiler, by program: the concrete nodes of
`include/swift/AST/{Expr,Stmt,Decl,Pattern}Nodes.def` at the pinned commit, with
the `_kind` name `lib/AST/ASTDumper.cpp` prints for each in the JSON dump.

The sources are `$LEANSEM_SWIFT_SRC/<path>` if set, else fetched from
raw.githubusercontent.com at `upstream_commit` (honouring the proxy variables);
each is checked against `oracle.toml`'s `node_defs_sha256` before use. Standard
library only."""

from __future__ import annotations

import hashlib
import os
import re
import urllib.request

import toolchain

CATS = ("Expr", "Stmt", "Decl", "Pattern")


def source(rel: str) -> str:
    base = os.environ.get("LEANSEM_SWIFT_SRC")
    if base:
        data = open(os.path.join(base, rel), "rb").read()
    else:
        url = (f"https://raw.githubusercontent.com/{toolchain.PIN['upstream_repo']}/"
               f"{toolchain.PIN['upstream_commit']}/{rel}")
        with urllib.request.urlopen(url, timeout=120) as r:
            data = r.read()
    want = toolchain.PIN["node_defs_sha256"][rel]
    got = hashlib.sha256(data).hexdigest()
    if got != want:
        raise RuntimeError(f"{rel} has sha256 {got}, not the pinned {want}")
    return data.decode()


def nodes() -> dict[str, tuple[str, str]]:
    """`{json _kind: (category, Node name)}` of every concrete AST node."""
    dumper = source("lib/AST/ASTDumper.cpp")
    names: dict[tuple[str, str], str] = {}
    # `void visitFooExpr(FooExpr *E, Label label) { printCommon(E, "foo_expr", ...`:
    # the first string literal of the visitor's body, which must be closed before
    # the next visitor (an empty body, as `visitOpaqueStmt`, prints nothing).
    for m in re.finditer(r"void visit(\w+?)(Expr|Stmt|Decl|Pattern)\s*\([^)]*\)\s*\{(\})?", dumper):
        if m.group(3):
            names.setdefault((m.group(2), m.group(1)), "")
            continue
        body = dumper[m.end():]
        stop = re.search(r"\n\s*void visit", body)
        s = re.search(r'"([a-z_]+)\s*"', body[:stop.start() if stop else 600])
        if s:
            names.setdefault((m.group(2), m.group(1)), s.group(1))
    out: dict[str, tuple[str, str]] = {}
    for cat in CATS:
        for line in source(f"include/swift/AST/{cat}Nodes.def").splitlines():
            mm = re.match(r"\s*([A-Z_]+)\((\w+),", line)
            # Abstract classes (ABSTRACT_EXPR, ABSTRACT_STMT, ABSTRACT_DECL,
            # ABSTRACT_CONTEXT_DECL) expand to nothing; ABSTRACT_FUNCTION_DECL is
            # concrete (it expands to GENERIC_VALUE_DECL: func, accessor, init,
            # deinit). Ranges and LAST_* name nodes listed elsewhere.
            if not mm or mm.group(1) in ("ABSTRACT_EXPR", "ABSTRACT_STMT", "ABSTRACT_DECL", "ABSTRACT_CONTEXT_DECL") \
                    or mm.group(1).startswith("LAST") or mm.group(1).endswith("_RANGE"):
                continue
            kind = names.get((cat, mm.group(2)))
            if kind is None:
                raise RuntimeError(f"no dump name for {cat} {mm.group(2)}")
            # A node the dumper prints nothing for (OpaqueStmt) is listed by its
            # .def name; it never appears in a dump.
            out[kind or f"<{cat}.{mm.group(2)}>"] = (cat, mm.group(2))
    return out


if __name__ == "__main__":
    for k, (c, n) in sorted(nodes().items(), key=lambda x: (x[1], x[0])):
        print(c, n, k)
