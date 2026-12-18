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

"""Generate random Python programs in the slice (corpus 1: values, sequences, aliasing).

    genpy.py --seed N --count K --out DIR

Each program defines one function `f(a, b, c)` over the whole slice: unbounded
ints (edge values favoured: 0, ±1, ±2**63, ±2**64), bools, None, strs, lists and
tuples; + - * (including sequence concatenation and repetition), unary - + not,
comparisons, and/or, if-expressions; indexing and step-1 slicing with negative,
out-of-range and None bounds; len and min; tuple unpacking; list aliasing and
in-place `+=`; if, while with break/continue, early return and raise. Every
local is bound up front and ends up in the returned tuple, so every value the
body computes is observable (or the exception class, or the early return). A program
carries 6 `# lhl-case:` lines with random arguments (`tools/pydifftest.py`).

Generation is type-directed: each local has a coarse type (int, str, list,
tuple, any), and most operations are chosen to be well typed, so most cases run
to a value; a fraction (`ILL_TYPED`) is not, so `TypeError` paths are exercised
too. Arguments are drawn per program as one of a few type profiles. Loops are
bounded by a counter, so every program terminates.

Hold-out: a program whose SHA-256 is 0 mod 5 is held out. It is written to
DIR/holdout/, never run during development; only its hash is listed in
DIR/holdout/hashes.txt. Standard library only.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import random

EDGE_INTS = [0, 1, -1, 2, -2, 3, 7, -7, 2**63 - 1, -(2**63), 2**64, -(2**64) + 1]
BIN = ["+", "-", "*"]
CMP = ["<", "<=", ">", ">=", "==", "!="]
EXC = ["ValueError", "TypeError", "IndexError"]
ILL_TYPED = 0.15
TYPES = ["int", "str", "list", "tuple"]


class Gen:
    def __init__(self, rng: random.Random) -> None:
        self.r = rng
        self.ty: dict[str, str] = {}  # local -> coarse type ("any" once unsure)

    # -- values -------------------------------------------------------------
    def int_lit(self) -> int:
        return self.r.choice(EDGE_INTS) if self.r.random() < 0.3 else self.r.randint(-6, 6)

    def small_int(self) -> int:
        return self.r.choice([0, 1, 2, 3, -1, -2, 5, 100, -100]) if self.r.random() < 0.8 else self.int_lit()

    def str_lit(self) -> str:
        return "".join(self.r.choice("abcxyz") for _ in range(self.r.randint(0, 4)))

    def elem_lit(self, depth: int) -> str:
        k = self.r.randint(0, 6 if depth < 2 else 3)
        if k <= 1:
            return str(self.int_lit())
        if k == 2:
            return json.dumps(self.str_lit())
        if k == 3:
            return self.r.choice(["True", "False", "None"])
        return self.lit(self.r.choice(["list", "tuple"]), depth + 1)

    def lit(self, t: str, depth: int = 0) -> str:
        if t == "int":
            return str(self.int_lit())
        if t == "str":
            return json.dumps(self.str_lit())
        elts = [self.elem_lit(depth) for _ in range(self.r.randint(0, 4))]
        if t == "list":
            return "[" + ", ".join(elts) + "]"
        return "(" + ", ".join(elts) + ("," if len(elts) == 1 else "") + ")"

    def arg_elem(self, depth: int) -> object:
        k = self.r.randint(0, 6 if depth < 2 else 3)
        if k <= 1:
            return self.int_lit()
        if k == 2:
            return self.str_lit()
        if k == 3:
            return self.r.choice([True, False, None])
        return self.arg_value(self.r.choice(["list", "tuple"]), depth + 1)

    def arg_value(self, t: str, depth: int = 0) -> object:
        """A case argument of type `t`, as `tools/pydifftest.py` reads it."""
        if t == "int":
            return self.int_lit() if self.r.random() < 0.9 else self.r.choice([True, False])
        if t == "str":
            return self.str_lit()
        elts = [self.arg_elem(depth) for _ in range(self.r.randint(0, 5))]
        return elts if t == "list" else {"tuple": elts}

    # -- expressions, by type ------------------------------------------------------
    def of(self, t: str) -> list[str]:
        return [x for x, u in self.ty.items() if u == t]

    def var_of(self, t: str) -> str | None:
        xs = self.of(t)
        return self.r.choice(xs) if xs else None

    def any_var(self) -> str:
        return self.r.choice(list(self.ty))

    def ill(self) -> bool:
        return self.r.random() < ILL_TYPED

    def seq_type(self) -> str:
        return self.r.choice(["str", "list", "tuple"])

    def expr(self, t: str, depth: int) -> str:
        """An expression of type `t` (int, str, list, tuple), or of any type with
        probability ILL_TYPED at each operator."""
        if depth <= 0 or self.r.random() < 0.25:
            v = self.var_of(t)
            return v if v and self.r.random() < 0.7 else self.lit(t, 1)
        d = depth - 1
        if self.ill():
            return self.any_expr(d)
        if t == "int":
            k = self.r.randint(0, 7)
            if k <= 1:
                return f"({self.expr('int', d)} {self.r.choice(BIN)} {self.expr('int', d)})"
            if k == 2:
                return f"(-{self.expr('int', d)})"
            if k == 3:
                return f"len({self.expr(self.seq_type(), d)})"
            if k == 4:
                n = self.r.randint(1, 3)
                if n == 1:
                    return f"min({self.expr(self.r.choice(['list', 'tuple']), d)})"
                return "min(" + ", ".join(self.expr("int", d) for _ in range(n)) + ")"
            if k == 5:
                return f"({self.expr('int', d)} if {self.cond(d)} else {self.expr('int', d)})"
            if k == 6:
                return f"{self.expr('tuple', d)}[{self.index()}]"
            if self.r.random() < 0.5:
                return f"({self.expr('int', d)} {self.r.choice(['and', 'or'])} {self.expr('int', d)})"
            return f"g({self.expr('int', d)}, {self.expr('int', d)})"
        # sequences
        k = self.r.randint(0, 6)
        if k <= 1:
            return f"({self.expr(t, d)} + {self.expr(t, d)})"
        if k == 2:
            n = self.r.choice([self.small_int(), self.small_int(), f"len({self.expr(t, 0)})"])
            return f"({self.expr(t, d)} * {n})" if self.r.random() < 0.5 else f"({n} * {self.expr(t, d)})"
        if k == 3:
            lo = self.r.choice(["", self.index(), "None"])
            hi = self.r.choice(["", self.index(), "None"])
            return f"{self.expr(t, d)}[{lo}:{hi}]"
        if k == 4:
            return f"({self.expr(t, d)} if {self.cond(d)} else {self.expr(t, d)})"
        if k == 5 and t == "list":
            return "[" + ", ".join(self.any_expr(d) for _ in range(self.r.randint(0, 3))) + "]"
        if k == 5 and t == "tuple":
            elts = [self.any_expr(d) for _ in range(self.r.randint(0, 3))]
            return "(" + ", ".join(elts) + ("," if len(elts) == 1 else "") + ")"
        return f"({self.expr(t, d)} {self.r.choice(['and', 'or'])} {self.expr(t, d)})"

    def any_expr(self, depth: int) -> str:
        k = self.r.randint(0, 5)
        if k == 0:
            return self.any_var()
        if k == 1:
            return self.cond(depth)
        if k == 2:
            return self.r.choice(["None", "True", "False"])
        return self.expr(self.r.choice(TYPES), depth)

    def cond(self, depth: int) -> str:
        d = max(depth - 1, 0)
        k = self.r.randint(0, 5)
        if k <= 1:
            t = self.r.choice(TYPES)
            if self.r.random() < 0.2:  # equality across types never raises
                u = self.r.choice(TYPES)
                return f"({self.expr(t, d)} {self.r.choice(['==', '!='])} {self.expr(u, d)})"
            return f"({self.expr(t, d)} {self.r.choice(CMP)} {self.expr(t, d)})"
        if k == 2:
            xs = self.of("list")
            if len(xs) >= 2 and self.r.random() < 0.4:  # list identity
                return f"({self.r.choice(xs)} is {'not ' if self.r.random() < 0.5 else ''}{self.r.choice(xs)})"
            return f"({self.any_expr(d)} is {'not ' if self.r.random() < 0.5 else ''}None)"
        if k == 3:
            return f"(not {self.any_expr(d)})"
        if k == 4:
            return f"({self.cond(d)} {self.r.choice(['and', 'or'])} {self.cond(d)})"
        return self.any_expr(d)

    def index(self) -> str:
        return str(self.r.choice([0, 1, -1, 2, -2, 3, 5, -5, 100]))

    # -- statements -------------------------------------------------------------
    def fresh(self, t: str) -> str:
        name = f"v{len(self.ty)}"
        self.ty[name] = t
        return name

    def assign_target(self, t: str) -> str:
        if self.r.random() < 0.5:
            return self.fresh(t)
        x = self.any_var()
        if self.ty[x] != t:
            self.ty[x] = "any"
        return x

    def stmt(self, depth: int, ind: str, in_loop: bool) -> list[str]:
        k = self.r.randint(0, 11)
        t = self.r.choice(TYPES)
        if k <= 3:
            e = self.expr(t, 2)
            return [f"{ind}{self.assign_target(t)} = {e}"]
        if k == 4:
            x = self.var_of(t) or self.any_var()
            return [f"{ind}{x} += {self.expr(t if self.ty[x] != 'list' else self.r.choice(['list', 'tuple', 'str']), 2)}"]
        if k == 5:
            x = self.var_of("list")
            if x is None:
                return [f"{ind}{self.fresh('list')} = {self.lit('list')}"]
            if self.r.random() < 0.3:  # a slice copies: += on it leaves x alone
                y = self.fresh("list")
                return [f"{ind}{y} = {x}[{self.r.choice(['', self.index()])}:]",
                        f"{ind}{y} += {self.expr('list', 1)}"]
            y = self.fresh("list")
            # aliasing: y is x, so += on y extends x too
            return [f"{ind}{y} = {x}", f"{ind}{y} += {self.expr(self.r.choice(['list', 'tuple', 'str']), 1)}"]
        if k == 6:
            p, q = self.fresh("any"), self.fresh("any")
            src = self.r.choice([f"({self.any_expr(1)}, {self.any_expr(1)})",
                                 self.expr(self.seq_type(), 2)])
            return [f"{ind}{p}, {q} = {src}"]
        if k == 7 and depth > 0:
            out = [f"{ind}if {self.cond(2)}:"] + self.block(depth - 1, ind + "    ", in_loop)
            if self.r.random() < 0.5:
                out += [f"{ind}else:"] + self.block(depth - 1, ind + "    ", in_loop)
            return out
        if k == 8 and depth > 0:
            i = self.fresh("int")
            body = self.block(depth - 1, ind + "    ", True)
            return [f"{ind}{i} = 0", f"{ind}while {i} < {self.r.randint(0, 4)}:", f"{ind}    {i} += 1"] + body
        if k == 9 and in_loop:
            return [f"{ind}if {self.cond(1)}:", f"{ind}    {self.r.choice(['break', 'continue'])}"]
        if k == 10:
            return [f"{ind}if {self.cond(1)}:", f"{ind}    raise {self.r.choice(EXC)}({self.any_expr(0)})"]
        if k == 11:
            return [f"{ind}if {self.cond(1)}:", f"{ind}    return {self.any_expr(1)}"]
        return [f"{ind}{self.fresh(t)} = {self.expr(t, 1)}"]

    def block(self, depth: int, ind: str, in_loop: bool) -> list[str]:
        out: list[str] = []
        for _ in range(self.r.randint(1, 3)):
            out += self.stmt(depth, ind, in_loop)
        return out

    def program(self, name: str) -> str:
        params = [self.r.choice(TYPES) for _ in range(3)]
        self.ty = {"a": params[0], "b": params[1], "c": params[2]}
        for i in range(self.r.randint(1, 3)):  # a few locals to start from
            self.ty[f"v{3 + i}"] = self.r.choice(TYPES)
        start = dict(self.ty)
        body = self.block(2, "    ", False)
        # Every local is bound up front with a value of its starting type, so the
        # final return reads all of them: every value the body computes is observed.
        locals_ = [x for x in self.ty if x not in ("a", "b", "c")]
        pre = [f"    {x} = {self.lit(start.get(x, self.ty[x]) if self.ty[x] != 'any' else 'int', 1)}"
               for x in locals_]
        ret = "    return (" + ", ".join(["a", "b", "c"] + locals_) + ",)"
        cases = "".join(
            f"# lhl-case: f {json.dumps([self.arg_value(t) for t in params])}\n" for _ in range(6)
        )
        return (
            f'"""Generated by genpy.py ({name})."""\n\n\n'
            "def g(x, y):\n    if x:\n        return y\n    return x\n\n\n"
            "def f(a, b, c):\n" + "\n".join(pre + body + [ret]) + "\n\n" + cases
        )


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, required=True)
    ap.add_argument("--count", type=int, required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    os.makedirs(os.path.join(a.out, "holdout"), exist_ok=True)
    held = []
    for i in range(a.count):
        name = f"py_{a.seed}_{i}"
        text = Gen(random.Random(f"{a.seed}:{i}")).program(name)
        h = hashlib.sha256(text.encode()).hexdigest()
        sub = "holdout" if int(h, 16) % 5 == 0 else "."
        if sub == "holdout":
            held.append(h)
        with open(os.path.join(a.out, sub, f"{name}.py"), "w") as f:
            f.write(text)
    with open(os.path.join(a.out, "holdout", "hashes.txt"), "a") as f:
        f.writelines(h + "\n" for h in held)


if __name__ == "__main__":
    main()
