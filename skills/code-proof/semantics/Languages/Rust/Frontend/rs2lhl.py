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

"""Translate Rust functions, as Charon's structured LLBC (JSON, no
deduplication), into a Lean module over the shared core (`Core/`).

    rs2lhl.py --llbc FILE.llbc --module NS --func PATH [--func PATH ...]

The reach set of each `--func` (user functions, closures, globals and
promoted constants with bodies) is translated; calls to the standard library
(no body in the LLBC) become library calls, each listed in `RUST_LIBRARY`;
everything else is refused with its source position (C1). References are
values (a shared borrow reads the place; a mutable borrow is only accepted as
the argument of a listed mutator). Integer `as` casts wrap; integer
arithmetic is refused for now. Standard library only.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import traceback
from typing import Any

# The emitter shared with the other frontends (`Core/Frontend/lean_module.py`).
sys.path.insert(
    0,
    os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "Core", "Frontend"
    ),
)
import lean_module  # noqa: E402

Node = Any


class Reject(Exception):
    pass


INT_KINDS = {
    ("Signed", "I8"): "i8",
    ("Signed", "I16"): "i16",
    ("Signed", "I32"): "i32",
    ("Signed", "I64"): "i64",
    ("Signed", "I128"): "i128",
    ("Signed", "Isize"): "i64",
    ("Unsigned", "U8"): "u8",
    ("Unsigned", "U16"): "u16",
    ("Unsigned", "U32"): "u32",
    ("Unsigned", "U64"): "u64",
    ("Unsigned", "U128"): "u128",
    ("Unsigned", "Usize"): "u64",
}

# Standard-library functions with a model, by Charon name (impl blocks as
# `<Impl>`): how a call is emitted. "mutator" calls take `&mut` of their first
# argument and write the model's result back to that place.
RUST_LIBRARY = {
    "alloc::collections::btree::map::<Impl>::new": "btree_new",
    "alloc::collections::btree::map::<Impl>::get": "pure:rust::btreemap::get",
    "alloc::collections::btree::map::<Impl>::insert": "mutator:rust::btreemap::insert",
    "core::array::<Impl>::into_iter": "pure:rust::slice_iter::new",
    "core::slice::iter::<Impl>::next": "iter_next",
    "core::option::<Impl>::map_or": "map_or",
    "core::f64::<Impl>::max": "pure:rust::f64::max",
    "std::f64::<Impl>::ceil": "pure:rust::f64::ceil",
    "core::ops::arith::<Impl>::mul": "pure:rust::f64::mul",
}


def name_of(item: Node) -> str:
    parts = []
    for e in item["item_meta"]["name"]:
        k, v = next(iter(e.items()))
        if k == "Ident":
            parts.append(v[0])
        elif k == "Builtin":
            parts.append(f"<{v[0]}>")
        else:
            parts.append("<Impl>")
    return "::".join(parts)


def untag(t: Node) -> Node:
    return t["Untagged"] if isinstance(t, dict) and "Untagged" in t else t


class Translator:
    def __init__(self, llbc: Node) -> None:
        self.c = llbc["translated"]
        self.funs = {i: f for i, f in enumerate(self.c["fun_decls"]) if f}
        self.globals = {i: g for i, g in enumerate(self.c["global_decls"]) if g}
        self.types = {i: t for i, t in enumerate(self.c["type_decls"]) if t}
        self.done: dict[int, str] = {}
        self.queue: list[int] = []
        self.line = 0
        self.hidden = 1000

    # -- names, types ---------------------------------------------------
    def fun_key(self, fid: int) -> str:
        return name_of(self.funs[fid])

    def adt_name(self, aid: int) -> str:
        return name_of(self.types[aid])

    def ty(self, t: Node) -> str:
        t = untag(t)
        if "Scalar" in t:
            s = t["Scalar"]
            if s == "Bool":
                return ".bool"
            if "Integer" in s:
                ((sign, w),) = s["Integer"].items()
                return f"(.int .{INT_KINDS[(sign, w)]})"
            if "Float" in s and s["Float"] == "F64":
                return ".f64"
        if "Ref" in t:
            return self.ty(t["Ref"][1])
        if "Array" in t:
            return f"(.seq {self.ty(t['Array'][0])})"
        if "Adt" in t:
            adt = t["Adt"]
            gen = [self.ty(x) for x in adt["generics"]["types"]]
            aid = adt["id"]
            if isinstance(aid, dict):
                raise Reject(f"type {json.dumps(aid)[:80]}")
            n = self.adt_name(aid)
            if n == "alloc::collections::btree::map::BTreeMap":
                return f"(.omap {gen[0]} {gen[1]})"
            if n == "core::option::Option":
                return f"(.opt {gen[0]})"
            return f"(.record {json.dumps(n)})"
        raise Reject(f"type {json.dumps(t)[:120]}")

    def is_f64(self, t: Node) -> bool:
        t = untag(t)
        if "Ref" in t:
            return self.is_f64(t["Ref"][1])
        return t.get("Scalar") == {"Float": "F64"}

    def int_kind(self, scalar: Node) -> str | None:
        if isinstance(scalar, dict) and "Integer" in scalar:
            ((sign, w),) = scalar["Integer"].items()
            return INT_KINDS[(sign, w)]
        return None

    # -- places, operands, rvalues ----------------------------------------
    def place(self, p: Node) -> str:
        k = p["kind"]
        if "Local" in k:
            return f"(.var {k['Local']})"
        base, proj = k["Projection"]
        if proj == "Deref":
            return self.deref(base) or self.place(base)
        if "Field" in proj:
            variant, fid = proj["Field"]
            if variant is not None:
                raise Reject("assignment into an enum payload")
            return f"(.field {self.place(base)} {fid})"
        raise Reject(f"place projection {json.dumps(proj)[:120]}")

    def read(self, p: Node) -> str:
        k = p["kind"]
        if "Local" in k:
            return f"(.var {k['Local']})"
        if "Global" in k:
            # A `static` or promoted constant: its initializer's value.
            return f"(.call {json.dumps(self.global_fun(k['Global']['id']))} [])"
        base, proj = k["Projection"]
        if proj == "Deref":
            return self.deref(base) or self.read(base)
        if "Field" in proj:
            variant, fid = proj["Field"]
            if variant is None:
                return f"(.field {self.read(base)} {fid})"
            if self.is_option(base["ty"]) and variant == 1 and fid == 0:
                # `(o as Some).0`, reached only under a match on Some.
                return f'(.lib "std::optional::operator*" [{self.read(base)}])'
            raise Reject(
                f"enum payload {variant}.{fid} of {json.dumps(untag(base['ty']))[:80]}"
            )
        raise Reject(f"read of projection {json.dumps(proj)[:120]}")

    def deref(self, base: Node) -> str | None:
        """`*r` for a local `r` assigned a borrow `&p` / `&mut p` in this body:
        the place `p` itself. Sound for shared borrows because the borrow
        checker forbids mutating `p` while `r` is live."""
        k = base["kind"]
        if "Local" in k and k["Local"] in getattr(self, "borrows", {}):
            return self.borrows[k["Local"]]
        return None

    def is_option(self, t: Node) -> bool:
        t = untag(t)
        if "Ref" in t:
            return self.is_option(t["Ref"][1])
        adt = t.get("Adt")
        return (
            bool(adt)
            and isinstance(adt["id"], int)
            and self.adt_name(adt["id"]) == "core::option::Option"
        )

    def operand(self, o: Node) -> str:
        if "Copy" in o:
            return self.read(o["Copy"])
        if "Move" in o:
            return self.read(o["Move"])
        if "Const" in o:
            return self.const(o["Const"])
        raise Reject(f"operand {json.dumps(o)[:120]}")

    def const(self, c: Node) -> str:
        """`{"Untagged": [value, type]}`."""
        value, _ty = untag(c)
        if "Integer" in value:
            return self.scalar_lit(value)
        if "Float" in value:
            f = value["Float"]
            if f.get("ty") != "F64":
                raise Reject(f"float literal {f}")
            return f"(.lit (.f64 {float_bits(f['value'])}))"
        if "Bool" in value:
            return f"(.lit (.bool {'true' if value['Bool'] else 'false'}))"
        if value == {"Adt": [None, []]}:
            return '(.mkRecord "tuple" [])'
        raise Reject(f"constant {json.dumps(value)[:160]}")

    def global_fun(self, gid: int) -> str:
        """The initializer of global `gid`: its value is a call of it."""
        value = untag(self.globals[gid]["value"])
        call = value[0].get("Call") if isinstance(value, list) else None
        if not call or "Fun" not in call[0]["kind"] or call[1]:
            raise Reject(f"global {gid} whose value is not a call of its initializer")
        init = call[0]["kind"]["Fun"]
        self.require(init)
        return self.fun_key(init)

    def rvalue(self, r: Node, dest_ty: Node) -> str:  # noqa: C901
        ((k, v),) = r.items()
        if k == "Use":
            return self.operand(v[0])
        if k == "Ref":
            place = v["place"] if isinstance(v, dict) else v[0]
            return self.read(place)
        if k == "UnaryOp":
            op, a = v
            if "Cast" in op and "Scalar" in op["Cast"]:
                src, dst = op["Cast"]["Scalar"]
                sk, dk = self.int_kind(src), self.int_kind(dst)
                if sk and dk:
                    return f"(.conv .{dk} {self.operand(a)})"
                if sk and dst == {"Float": "F64"}:
                    return f'(.lib "rust::f64::from_i64" [{self.operand(a)}])'
                if src == {"Float": "F64"} and dk == "i64":
                    return f'(.lib "rust::f64::to_i64" [{self.operand(a)}])'
            raise Reject(f"unary {json.dumps(op)[:120]}")
        if k == "BinaryOp":
            op, a, b = v
            opname = op if isinstance(op, str) else next(iter(op))
            if self.is_f64(dest_ty) and opname == "Mul":
                return f'(.lib "rust::f64::mul" [{self.operand(a)}, {self.operand(b)}])'
            if opname in ("Gt", "Lt"):
                ta = operand_ty(a)
                if self.is_f64(ta):
                    f = "gt" if opname == "Gt" else "lt"
                    return f'(.lib "rust::f64::{f}" [{self.operand(a)}, {self.operand(b)}])'
            raise Reject(
                f"binary operation {opname} (integer arithmetic not yet in the slice)"
            )
        if k == "Discriminant":
            return f'(.lib "rust::option::discriminant" [{self.read(v)}])'
        if k == "Aggregate":
            kind, ops = v
            args = ", ".join(self.operand(o) for o in ops)
            if "Array" in kind:
                return f"(.mkSeq {self.ty(kind['Array'][0])} [{args}])"
            if "Adt" in kind:
                tref, variant = kind["Adt"][0], kind["Adt"][1]
                if tref.get("builtin") == "Tuple":
                    return f'(.mkRecord "tuple" [{args}])'
                name = self.adt_name(tref["id"])
                if name == "core::option::Option":
                    if variant == 1 and len(ops) == 1:
                        return f"(.mkOpt {self.ty(untag(dest_ty)['Adt']['generics']['types'][0])} {args})"
                    raise Reject("Option aggregate other than Some(x)")
                if variant is not None:
                    raise Reject(f"enum aggregate {name}")
                return f"(.mkRecord {json.dumps(name)} [{args}])"
            if "Closure" in kind:
                return f'(.mkRecord "closure" [{args}])'
            raise Reject(f"aggregate {json.dumps(kind)[:120]}")
        raise Reject(f"rvalue {k}")

    # -- statements -------------------------------------------------------
    def block(self, b: Node) -> str:
        out = [s for s in (self.stmt(s) for s in b["statements"]) if s is not None]
        return "(.block [" + ", ".join(out) + "])"

    def stmt(self, s: Node) -> str | None:  # noqa: C901
        self.line = (
            s["span"]["Untagged"]["data"]["beg"]["line"]
            if "Untagged" in s["span"]
            else self.line
        )
        k = s["kind"]
        if isinstance(k, str):
            if k == "Return":
                return "(.ret (some (.var 0)))"
            if k in ("Nop", "UnwindResume", "UnwindTerminate"):
                return None
            if k == "UndefinedBehavior":
                return '(.eval (.lib "rust::undefined_behavior" []))'
            raise Reject(f"statement {k}")
        ((kind, v),) = k.items()
        if kind in ("StorageLive", "StorageDead", "Drop", "Borrowck"):
            return None
        if kind == "Assign":
            place, rv = v
            return f"(.assign {self.place(place)} {self.rvalue(rv, place['ty'])})"
        if kind == "Call":
            return self.call(v["call"])
        if kind == "Switch":
            return self.switch(v)
        if kind == "Loop":
            return f"(.loop (.lit (.bool true)) {self.block(v)} .skip)"
        if kind == "Break":
            if v != 0:
                raise Reject("break out of a nested loop")
            return ".brk"
        if kind == "Continue":
            if v != 0:
                raise Reject("continue of an outer loop")
            return ".cont"
        raise Reject(f"statement {kind}")

    def switch(self, v: Node) -> str:
        """`switch scrutinee { lit => branches[i], ..., _ => branches[fallback] }`."""
        data, blocks = v["data"], v["branches"]
        scr = data["scrutinee"]
        if "Value" not in scr:
            raise Reject(f"switch on {json.dumps(scr)[:100]}")
        s = self.operand(scr["Value"])
        out = (
            self.block(blocks[data["fallback"]])
            if data.get("fallback") is not None
            else "(.block [])"
        )
        for lit, idx in reversed(data["branches"]):
            out = f"(.ite (.cmp .eq {s} {self.scalar_lit(untag(lit)[0])}) {self.block(blocks[idx])} {out})"
        return out

    def scalar_lit(self, val: Node) -> str:
        if "Integer" in val:
            val = val["Integer"]
        if "Bool" in val:
            return f"(.lit (.bool {'true' if val['Bool'] else 'false'}))"
        ((sign, payload),) = val.items()
        w, n = payload
        return f"(.lit (.int .{INT_KINDS[(sign, w)]} {lean_int(int(n))}))"

    def call(self, call: Node) -> str:
        func = call["func"]
        if "Regular" not in func or "Fun" not in func["Regular"]["kind"]:
            raise Reject(f"call of {json.dumps(func)[:120]}")
        fid = func["Regular"]["kind"]["Fun"]
        args = call["args"]
        dest = self.place(call["dest"])
        f = self.funs[fid]
        name = name_of(f)
        if isinstance(f.get("body"), dict):
            self.require(fid)
            return f"(.assign {dest} (.call {json.dumps(name)} [{', '.join(self.operand(a) for a in args)}]))"
        how = RUST_LIBRARY.get(name)
        if how is None:
            raise Reject(f"library function {name} has no model")
        if how == "btree_new":
            gen = func["Regular"]["generics"]["types"]
            return f"(.assign {dest} (.lit (.omap {self.ty(gen[0])} {self.ty(gen[1])} [])))"
        if how.startswith("pure:"):
            lib = how[5:]
            return f'(.assign {dest} (.lib "{lib}" [{", ".join(self.operand(a) for a in args)}]))'
        if how.startswith("mutator:"):
            lib = how[8:]
            target = self.borrowed(args[0])
            rest = ", ".join(self.operand(a) for a in args[1:])
            return f'(.block [(.mutate {target} "{lib}" [{rest}]), (.assign {dest} (.lit .unit))])'
        if how == "iter_next":
            target = self.borrowed(args[0])
            h = self.fresh()
            return (
                f'(.block [(.decl {h} (.lib "rust::slice_iter::next" [{self.read_place_str(target)}])), '
                f"(.assign {target} (.field (.var {h}) 0)), (.assign {dest} (.field (.var {h}) 1))])"
            )
        if how == "map_or":
            opt, default, clo = args
            fn = self.closure_call_once(clo)
            o = self.operand(opt)
            return (
                f'(.ite (.lib "std::optional::has_value" [{o}]) '
                f"(.assign {dest} (.call {json.dumps(fn)} [{self.operand(clo)}, "
                f'(.mkRecord "tuple" [(.lib "std::optional::operator*" [{o}])])])) '
                f"(.assign {dest} {self.operand(default)}))"
            )
        raise Reject(f"library form {how}")

    def borrowed(self, a: Node) -> str:
        """The place a `&mut` argument borrows: the local holding the borrow
        was assigned `&mut p` earlier in the body."""
        local = (a.get("Move") or a.get("Copy"))["kind"]
        if "Local" not in local:
            raise Reject("mutable borrow through a projection")
        lid = local["Local"]
        if lid not in self.borrows:
            raise Reject(f"mutable borrow _{lid} not traced to a place")
        return self.borrows[lid]

    def read_place_str(self, place: str) -> str:
        return place  # places and reads share the syntax for locals and fields

    def closure_call_once(self, clo: Node) -> str:
        """The `call_once` of the closure passed to `map_or`: the function
        named `<path>::<Impl>::call_once` next to the closure type
        `<path>::<Closure>`."""
        ty = untag(operand_ty(clo))
        cid = ty.get("Adt", {}).get("id")
        if not isinstance(cid, int) or not self.adt_name(cid).endswith("::<Closure>"):
            raise Reject("map_or with an argument that is not a closure")
        want = self.adt_name(cid).removesuffix("::<Closure>") + "::<Impl>::call_once"
        found = [
            i
            for i, f in self.funs.items()
            if name_of(f) == want and isinstance(f.get("body"), dict)
        ]
        if len(found) != 1:
            raise Reject(f"closure body {want}: {len(found)} candidates")
        self.require(found[0])
        return want

    def fresh(self) -> int:
        self.hidden += 1
        return self.hidden

    # -- functions --------------------------------------------------------
    def require(self, fid: int) -> None:
        if fid not in self.done and fid not in self.queue:
            self.queue.append(fid)

    def func(self, fid: int) -> str:
        f = self.funs[fid]
        name = name_of(f)
        body = f["body"]["Structured"]
        n_args = body["locals"]["arg_count"]
        self.borrows: dict[int, str] = {}
        self.trace_borrows(body["body"])
        stmts = self.block(body["body"])
        params = list(range(1, n_args + 1))
        return (
            f"  {{ name := {json.dumps(name)}, params := {params},\n"
            f"    body := {stmts} }}"
        )

    def trace_borrows(self, b: Node) -> None:
        for s in b["statements"]:
            k = s["kind"]
            if isinstance(k, dict) and "Assign" in k:
                place, rv = k["Assign"]
                if "Ref" in rv and "Local" in place["kind"]:
                    r = rv["Ref"]
                    target = self.place(r["place"] if isinstance(r, dict) else r[0])
                    lid = place["kind"]["Local"]
                    if self.borrows.get(lid, target) != target:
                        # Flow-insensitive: one place per borrowing local.
                        raise Reject(f"local _{lid} borrows two different places")
                    self.borrows[lid] = target
            if isinstance(k, dict):
                for v in k.values():
                    for blk in blocks_in(v):
                        self.trace_borrows(blk)

    def run(self, roots: list[str]) -> list[str]:
        for r in roots:
            ids = [i for i, f in self.funs.items() if name_of(f) == r]
            if not ids:
                raise Reject(f"no function {r}")
            self.require(ids[0])
        out = []
        while self.queue:
            fid = self.queue.pop(0)
            self.current = name_of(self.funs[fid])
            out.append(self.func(fid))
            self.done[fid] = self.current
        return out


def blocks_in(v: Node):
    if isinstance(v, dict):
        if "statements" in v:
            yield v
        else:
            for x in v.values():
                yield from blocks_in(x)
    elif isinstance(v, list):
        for x in v:
            yield from blocks_in(x)


def operand_ty(o: Node) -> Node:
    for k in ("Copy", "Move"):
        if k in o:
            return o[k]["ty"]
    return untag(o["Const"])[1]


def lean_int(z: int) -> str:
    return str(z) if z >= 0 else f"({z})"


def float_bits(value: str) -> int:
    import struct

    return struct.unpack("<Q", struct.pack("<d", float(value)))[0]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--llbc", required=True)
    ap.add_argument("--module", required=True)
    ap.add_argument("--func", action="append", required=True)
    a = ap.parse_args()
    t = Translator(json.load(open(a.llbc)))
    try:
        funcs = t.run(a.func)
    except (Reject, KeyError, IndexError, ValueError, StopIteration) as e:
        if os.environ.get("RS2LHL_DEBUG"):
            traceback.print_exc()
        print(f"REJECT line {t.line}: {type(e).__name__}: {e}", file=sys.stderr)
        sys.exit(3)
    print(lean_module.render(a.module, os.path.basename(a.llbc), "rs2lhl.py", funcs))


if __name__ == "__main__":
    main()
