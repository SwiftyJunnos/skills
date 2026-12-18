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

"""Static types for the JavaScript slice, and the Lean rendering of `js2lhl`'s IR.

A type is a set of kinds (`undef`, `null`, `bool`, `num`, `arr`), or a tuple
type `("tup", [T, ...])` for an array literal whose elements are known (it is
also of kind `arr`). The interpreter is `stuck` exactly at a coercion: an
operand of `+ - < <= > >=` or unary `-` that is not a Number, a `Math.min`
argument that is not a Number, an index key that is not a Number on an array, a
`slice` bound that is neither a Number nor `undefined`. The checker rejects
(exit 3) every program in which such a position is not statically a Number
(`undefined` allowed for a `slice` bound), so an accepted program never reaches
one, given arguments inside its functions' signatures.

Parameter types are inferred from uses: each parameter starts with every kind
and a coercion position on it (directly, or through `let`/`const` copies and the
signatures of callees) removes the kinds it cannot take; a parameter used both
where a Number is needed and where `null` is tested keeps only what the tests
allow (`x === null`, `x !== null`, `x === undefined`, `x !== undefined` narrow
the tested binding in the branches of `if`, `while` and `?:`, and of `&&`/`||`).
Inference iterates to a fixpoint over the call graph, callees first; then the
whole program is checked once more with the final signatures, and every call
site's argument types must lie inside the callee's signature. The signatures
are emitted (`Func.sig`) and `Js.run` checks a call from outside against them.

Locals are flow-typed: an assignment replaces a binding's type; at a join (after
`if`, around a loop until a fixpoint) the types are united.
"""

from __future__ import annotations

import json

ALL = frozenset({"undef", "null", "bool", "num", "arr"})
NUM = frozenset({"num"})


class TypeReject(Exception):
    pass


def kinds(t) -> frozenset:
    return frozenset({"arr"}) if isinstance(t, tuple) else t


def join(a, b):
    # `never` (no value) is the unit.
    if not isinstance(a, tuple) and not a:
        return b
    if not isinstance(b, tuple) and not b:
        return a
    if isinstance(a, tuple) and isinstance(b, tuple) and len(a[1]) == len(b[1]):
        return ("tup", [join(x, y) for x, y in zip(a[1], b[1])])
    return kinds(a) | kinds(b)


def show(t) -> str:
    if isinstance(t, tuple):
        return "[" + ", ".join(show(x) for x in t[1]) + "]"
    return "|".join(sorted(t)) or "never"


def lean_str(s: str) -> str:
    return json.dumps(s, ensure_ascii=False)


# -- rendering ---------------------------------------------------------------

def render_val(v: tuple) -> str:
    if v[0] == "undef":
        return ".undef"
    if v[0] == "null":
        return ".null"
    if v[0] == "bool":
        return f"(.bool {'true' if v[1] else 'false'})"
    return f"(.num ({v[1]}))"


def render_expr(e: tuple) -> str:  # noqa: C901
    k = e[0]
    if k == "const":
        return f"(.const {render_val(e[1])})"
    if k == "var":
        return f"(.var {e[1]})"
    if k == "bin":
        return f"(.bin .{e[1]} {render_expr(e[2])} {render_expr(e[3])})"
    if k == "un":
        return f"(.un .{e[1]} {render_expr(e[2])})"
    if k in ("and", "or"):
        return f"(.{k} {render_expr(e[1])} {render_expr(e[2])})"
    if k == "cond":
        return f"(.cond {render_expr(e[1])} {render_expr(e[2])} {render_expr(e[3])})"
    if k == "mkArr":
        return "(.mkArr [" + ", ".join(render_expr(x) for x in e[1]) + "])"
    if k == "index":
        return f"(.index {render_expr(e[1])} {render_expr(e[2])})"
    if k == "length":
        return f"(.length {render_expr(e[1])})"
    if k in ("slice", "concat"):
        return f"(.{k} {render_expr(e[1])} [" + ", ".join(render_expr(x) for x in e[2]) + "])"
    if k == "push":
        items = ", ".join(f"({'true' if sp else 'false'}, {render_expr(a)})" for sp, a in e[2])
        return f"(.push {render_expr(e[1])} [{items}])"
    if k == "min":
        return "(.min [" + ", ".join(render_expr(x) for x in e[1]) + "])"
    if k == "call":
        return f"(.call {lean_str(e[1])} [" + ", ".join(render_expr(x) for x in e[2]) + "])"
    raise AssertionError(k)


def render_stmt(s: tuple) -> str:  # noqa: C901
    k = s[0]
    if k == "skip":
        return ".skip"
    if k == "expr":
        return f"(.expr {render_expr(s[1])})"
    if k == "decl":
        return f"(.decl {s[1]} {render_expr(s[2])})"
    if k == "assign":
        return f"(.assign {s[1]} {render_expr(s[2])})"
    if k == "destr":
        return f"(.destr {'true' if s[1] else 'false'} {s[2]} {render_expr(s[3])})"
    if k == "block":
        return f"(.block {s[1]} [" + ", ".join(render_stmt(x) for x in s[2]) + "])"
    if k == "ite":
        return f"(.ite {render_expr(s[1])} {render_stmt(s[2])} {render_stmt(s[3])})"
    if k == "while":
        return f"(.while {render_expr(s[1])} {render_stmt(s[2])} {render_stmt(s[3])})"
    if k == "brk":
        return ".brk"
    if k == "cont":
        return ".cont"
    if k == "ret":
        return "(.ret none)" if s[1] is None else f"(.ret (some {render_expr(s[1])}))"
    if k == "throw":
        return f"(.throw {lean_str(s[1])})"
    raise AssertionError(k)


def render_sig(sig: list) -> str:
    return "[" + ", ".join("[" + ", ".join(f".{k}" for k in sorted(ks)) + "]" for ks in sig) + "]"


# -- checking ----------------------------------------------------------------

class Typer:
    """Types one function body. `env`: slot -> type of the initialised bindings
    (an uninitialised one is absent; its read is a ReferenceError, not a
    coercion, so it types as `never`). `origin`: slot -> the parameter whose value
    the binding still holds (a copy), for demands. `sigs`/`rets`: the callees'
    signatures and result types."""

    def __init__(self, params: list[int], sig: list, sigs: dict, rets: dict, infer: bool):
        self.params = params
        self.sig = [frozenset(k) for k in sig]
        self.sigs, self.rets, self.infer = sigs, rets, infer
        self.demand = {p: ALL for p in params}
        self.ret = frozenset()

    # A coercion position needs `need` kinds; on failure, either narrow the
    # parameter it came from (inference) or reject.
    def require(self, e: tuple, t, need: frozenset, what: str, ln, env: dict, origin: dict) -> None:
        if kinds(t) <= need:
            return
        if self.infer:
            # The parameters this value may still be (through copies, `?:`, `&&`,
            # `||`): each may hold `need`, or a kind excluded here by narrowing.
            for p in self.origins(e, origin):
                self.demand[p] &= need | (ALL - kinds(t))
            # `p.length` needs `p` an array (`null`/`undefined` throw first).
            if e[0] == "length" and "num" in need:
                for p in self.origins(e[1], origin):
                    self.demand[p] &= frozenset({"arr", "null", "undef"}) | (ALL - kinds(self.expr(e[1], env, origin)))
            # Inference only records demands; the check pass, with the inferred
            # signature, decides.
            return
        want = {NUM: "a Number", frozenset({"num", "undef"}): "a Number",
                frozenset({"arr"}): "an array"}.get(need, show(need))
        raise TypeReject(f"line {ln}: {what} of type {show(t)}, not statically {want} "
                         "(a coercion outside the slice)")

    def expr(self, e: tuple, env: dict, origin: dict):  # noqa: C901
        k = e[0]
        if k == "const":
            return frozenset({e[1][0]})
        if k == "var":
            return env.get(e[1], frozenset())
        if k == "bin":
            a, b = self.expr(e[2], env, origin), self.expr(e[3], env, origin)
            if e[1] in ("seq", "sne"):
                return frozenset({"bool"})
            op = {"add": "+", "sub": "-", "lt": "<", "le": "<=", "gt": ">", "ge": ">="}[e[1]]
            self.require(e[2], a, NUM, f"operand of {op}", e[4], env, origin)
            self.require(e[3], b, NUM, f"operand of {op}", e[4], env, origin)
            return NUM if e[1] in ("add", "sub") else frozenset({"bool"})
        if k == "un":
            a = self.expr(e[2], env, origin)
            if e[1] == "neg":
                self.require(e[2], a, NUM, "operand of unary -", e[3], env, origin)
                return NUM
            return frozenset({"bool"})
        if k in ("and", "or"):
            a = self.expr(e[1], env, origin)
            te, fe = self.narrow(e[1], env)
            b = self.expr(e[2], te if k == "and" else fe, origin)
            return join(a, b)
        if k == "cond":
            self.expr(e[1], env, origin)
            te, fe = self.narrow(e[1], env)
            return join(self.expr(e[2], te, origin), self.expr(e[3], fe, origin))
        if k == "mkArr":
            return ("tup", [self.expr(x, env, origin) for x in e[1]])
        if k == "index":
            # Only an array indexed by a Number: on any other receiver V8 converts
            # the key (ToPropertyKey, which can recurse or throw) and looks it up
            # on a prototype; none of that is modelled.
            o, i = self.expr(e[1], env, origin), self.expr(e[2], env, origin)
            self.require(e[1], o, frozenset({"arr"}), "indexed value", e[3], env, origin)
            self.require(e[2], i, NUM, "array index", e[3], env, origin)
            # An array element is any value (arguments and pushes are not tracked).
            if isinstance(o, tuple) and e[2][0] == "const" and e[2][1][0] == "num" and e[2][1][1] < len(o[1]):
                return o[1][e[2][1][1]]
            return ALL
        if k == "length":
            # An array's length is a Number; a boolean's or Number's `undefined`;
            # `null` and `undefined` throw TypeError.
            o = kinds(self.expr(e[1], env, origin))
            return (NUM if "arr" in o else frozenset()) | \
                (frozenset({"undef"}) if o & {"bool", "num"} else frozenset())
        if k in ("slice", "concat"):
            self.expr(e[1], env, origin)
            for a in e[2]:
                t = self.expr(a, env, origin)
                if k == "slice":
                    self.require(a, t, frozenset({"num", "undef"}), "slice bound", e[3], env, origin)
            return frozenset({"arr"})
        if k == "push":
            self.expr(e[1], env, origin)
            for _, a in e[2]:
                self.expr(a, env, origin)
            return NUM
        if k == "min":
            for a in e[1]:
                self.require(a, self.expr(a, env, origin), NUM, "Math.min argument", e[2], env, origin)
            return NUM
        if k == "call":
            sig = self.sigs[e[1]]
            for i, need in enumerate(sig):
                if i < len(e[2]):
                    a = e[2][i]
                    self.require(a, self.expr(a, env, origin), need, f"argument {i + 1} of {e[1]}", e[3], env, origin)
                elif "undef" not in need:
                    if self.infer:
                        continue
                    raise TypeReject(f"line {e[3]}: call of {e[1]} without argument {i + 1}, "
                                     f"which must be of type {show(need)}")
            for a in e[2][len(sig):]:
                self.expr(a, env, origin)
            return self.rets.get(e[1], ALL)
        raise AssertionError(k)

    def narrow(self, c: tuple, env: dict) -> tuple[dict, dict]:
        """The environments where `c` is true and where it is false: a strict
        (in)equality of a binding with `null` or `undefined` narrows it."""
        if c[0] == "bin" and c[1] in ("seq", "sne"):
            v, lit = (c[2], c[3]) if c[2][0] == "var" else (c[3], c[2])
            if v[0] == "var" and lit[0] == "const" and lit[1][0] in ("null", "undef") and v[1] in env:
                t, kk = kinds(env[v[1]]), lit[1][0]
                yes, no = dict(env), dict(env)
                yes[v[1]] = t & {kk}
                no[v[1]] = env[v[1]] if kk not in t else t - {kk}
                return (yes, no) if c[1] == "seq" else (no, yes)
        if c[0] == "un" and c[1] == "not":
            t, f = self.narrow(c[2], env)
            return f, t
        return env, env

    @staticmethod
    def origins(e: tuple, origin: dict) -> frozenset:
        """The parameters whose value `e` may be (inference only)."""
        if e[0] == "var":
            return origin.get(e[1], frozenset())
        if e[0] in ("and", "or"):
            return Typer.origins(e[1], origin) | Typer.origins(e[2], origin)
        if e[0] == "cond":
            return Typer.origins(e[2], origin) | Typer.origins(e[3], origin)
        return frozenset()

    def assign(self, slot: int, t, env: dict, origin: dict, e: tuple) -> None:
        env[slot] = t
        o = self.origins(e, origin)
        if o:
            origin[slot] = o
        else:
            origin.pop(slot, None)

    def stmt(self, s: tuple, env: dict, origin: dict) -> dict | None:  # noqa: C901
        """The environment after `s`, or None if `s` never completes normally."""
        k = s[0]
        if k in ("skip",):
            return env
        if k == "expr":
            self.expr(s[1], env, origin)
            return env
        if k in ("decl", "assign"):
            t = self.expr(s[2], env, origin)
            env = dict(env)
            self.assign(s[1], t, env, origin, s[2])
            return env
        if k == "destr":
            t = self.expr(s[3], env, origin)
            env = dict(env)
            # Elements of an array literal never change (no element assignment in
            # the slice); `push` may append, so beyond the literal any value.
            for i, x in enumerate(s[2]):
                env[x] = t[1][i] if isinstance(t, tuple) and i < len(t[1]) else ALL
                origin.pop(x, None)
            return env
        if k == "block":
            env = {x: t for x, t in env.items() if x not in s[1]}
            for x in s[1]:
                origin.pop(x, None)
            for c in s[2]:
                env = self.stmt(c, env, origin)
                if env is None:
                    return None
            return env
        if k == "ite":
            self.expr(s[1], env, origin)
            te, fe = self.narrow(s[1], env)
            a, b = self.stmt(s[2], te, dict(origin)), self.stmt(s[3], fe, dict(origin))
            return self.join_env(a, b)
        if k == "while":
            head = env
            for _ in range(20):
                self.expr(s[1], head, origin)
                te, fe = self.narrow(s[1], head)
                self.loop_exits = getattr(self, "loop_exits", [])
                saved = self.loop_exits
                self.loop_exits = []
                body = self.stmt(s[2], te, dict(origin))
                conts = [body] + [x for kind, x in self.loop_exits if kind == "cont"]
                brks = [x for kind, x in self.loop_exits if kind == "brk"]
                self.loop_exits = saved
                after = None
                for c in conts:
                    after = self.join_env(after, c)
                if after is not None:
                    after = self.stmt(s[3], after, dict(origin))
                new = self.join_env(head, after)
                if new == head:
                    out = fe
                    for b in brks:
                        out = self.join_env(out, b)
                    return out
                head = new
            # Types only grow at the loop head (joins), over a finite lattice
            # except tuple nesting; give up rather than guess.
            raise TypeReject("loop types do not settle within 20 iterations")
        if k in ("brk", "cont"):
            self.loop_exits.append((k, env))
            return None
        if k == "ret":
            if s[1] is not None:
                self.ret = join(self.ret, self.expr(s[1], env, origin))
            else:
                self.ret = join(self.ret, frozenset({"undef"}))
            return None
        if k == "throw":
            return None
        raise AssertionError(k)

    @staticmethod
    def join_env(a: dict | None, b: dict | None) -> dict | None:
        if a is None:
            return b
        if b is None:
            return a
        # A binding initialised on one path only is uninitialised after the join
        # (reading it is a ReferenceError there; the types of the other path are kept).
        return {x: join(a[x], b[x]) if x in b else a[x] for x in a} | {x: b[x] for x in b if x not in a}

    def run(self, body: tuple) -> None:
        env = {p: k for p, k in zip(self.params, self.sig)}
        origin = {p: frozenset({p}) for p in self.params}
        self.loop_exits = []
        end = self.stmt(body, env, origin)
        if end is not None:
            self.ret = join(self.ret, frozenset({"undef"}))


def check_program(funcs: list[tuple[str, list[int], tuple]], order: list[str]) -> dict:
    """Per function, callees first (`order`): infer the signature (demands),
    then check the body with exactly that signature (soundness rests on this
    check alone) and record the result type. Returns name -> signature."""
    byname = {f: (ps, b) for f, ps, b in funcs}
    sigs: dict = {}
    rets: dict = {}
    for f in order:
        ps, body = byname[f]
        t = Typer(ps, [ALL] * len(ps), sigs, rets, infer=True)
        t.run(body)
        sig = [t.demand[p] for p in ps]
        for i, d in enumerate(sig):
            if not d:
                raise TypeReject(f"parameter {i + 1} of {f} has no type that avoids every coercion")
        c = Typer(ps, sig, sigs, rets, infer=False)
        c.run(body)
        sigs[f], rets[f] = sig, c.ret
    return sigs
