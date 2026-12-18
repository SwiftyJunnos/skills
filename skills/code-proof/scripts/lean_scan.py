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

"""Find forbidden constructs in a Lake project's Lean sources, outside comments.

Usage: lean_scan.py PATTERN ROOT [--exclude PATH]...
  PATTERN  a Python regex (grep -E syntax works: \\b, |, groups)
  ROOT     the project; every *.lean below it except .lake/ directories is scanned
  PATH     a file to skip, relative to ROOT as `./a/B.lean` (the owner's challenge)
Prints one `file:line: match  | text` per hit; exit 0 if none, 1 if any.

Line comments (`--`) and block and doc comments (`/- -/`, `/-- -/`, `/-! -/`, nested) are
blanked before matching, so a doc comment that names `axiom` or `native_decide` is not a hit.
String, char and «name» literals are kept: a forbidden word inside one still counts. The
lexer follows Lean 4's (see `lex`), interpolated strings (`s!"{ "-/" }"`) included, so
no comment opener Lean reads as code is taken for one. `dbg_trace "..."` is interpolated
as a term and plain as a tactic: every combination of readings is scanned (up to 64; past
that the file is a hit) and their hits reported.
Interpolation syntax a project declares itself (`syntax ... interpolatedStr(term)`) is not
known here. `#print axioms` stays the real check.
"""

from __future__ import annotations  # run by python3 3.9 too: annotations stay strings

import os
import re
import sys


def strip_comments(src: str) -> str:
    """`src` with comments blanked (newlines kept); code and literals unchanged. Reads
    every `dbg_trace` string as a term's; `readings` gives the other readings too."""
    return _blank_comments(src, lex(src)[0])


def _blank_comments(src: str, spans: list[tuple[str, int, int]]) -> str:
    return "".join(
        src[a:b] if kind != "comment" else re.sub(r"[^\n]", " ", src[a:b]) for kind, a, b in spans
    )


# Lean 4's own lexer (`Lean.Parser.Basic`, `Init.Meta.Defs`), mirrored so that this scanner
# cannot be put out of step with it:
# - `/-` opens a block comment and the lexer skips the character after it unread, so a
#   comment opener is always three characters: `/-x`, `/--` and `/-!` alike. `/--/` and
#   `/-!/` are open comments, and `/-/-` nests once, not twice. Inside, `/-` nests, `-/`
#   closes.
# - An identifier starts at a letter (ASCII), `_` or a letter-like symbol and continues
#   with letters, digits, `_`, `'`, `!`, `?`, subscripts: `f'` and `foo!'` are names,
#   but in `!'"'` the `!` is a token and `'"'` a character literal.
# - `"` inside `{ }` of an interpolated string (`s!`, `m!`, `f!`, `throwError`, ...) belongs
#   to a Lean term, not to the string.
#: Stock syntax (Lean 4.35 core, Lake) whose string argument is `interpolatedStr(term)`, by
#: the tokens before the string: `kw "..."`, `trace[cls] "..."`, `kw ident "..."` and
#: `kw term ident "..."`. `throwErrorAt term "..."` is `_interpolates`' own case.
_INTERP_KEYWORDS = frozenset(
    {"s!", "m!", "f!", "println!", "reportIssue!", "reportDbgIssue!", "reportEMatchIssue!"}
    | {"throwError", "dbg_trace"}
)
_INTERP_TRACE = frozenset({"trace", "Macro.trace", "trace_goal"})
_INTERP_NAMED = frozenset({"throwNamedError", "logNamedError", "logNamedWarning"})
_INTERP_NAMED_AT = frozenset({"throwNamedErrorAt", "logNamedErrorAt", "logNamedWarningAt"})
_CLOSERS = {")": "(", "]": "[", "⟩": "⟨", "}": "{"}
_RAW_START = re.compile(r'r(#*)"')
_NUMBER = re.compile(
    r"0[xX][0-9a-fA-F_]*|0[bB][01_]*|0[oO][0-7_]*"
    r"|[0-9][0-9_]*(?:\.(?!\.)[0-9_]*)?(?:[eE][+-]?[0-9_]+)?"
)
_CHAR = re.compile(r"'(?:\\(?:[\\\"'rnt]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4})|[^\\])'", re.S)


def _letter_like(c: str) -> bool:
    v = ord(c)
    return (
        (0x3B1 <= v <= 0x3C9 and v != 0x3BB)
        or (0x391 <= v <= 0x3A9 and v not in (0x3A0, 0x3A3))
        or 0x3CA <= v <= 0x3FB
        or 0x1F00 <= v <= 0x1FFE
        or 0x2100 <= v <= 0x214F
        or 0x1D49C <= v <= 0x1D59F
        or (0xC0 <= v <= 0xFF and v not in (0xD7, 0xF7))
        or 0x100 <= v <= 0x17F
    )


def is_id_first(c: str) -> bool:
    return (c.isascii() and c.isalpha()) or c == "_" or _letter_like(c)


def is_id_rest(c: str) -> bool:
    v = ord(c)
    return (
        is_id_first(c)
        or (c.isascii() and c.isdigit())
        or c in "'!?"
        or 0x2080 <= v <= 0x2089
        or 0x2090 <= v <= 0x209C
        or 0x1D62 <= v <= 0x1D6A
        or v == 0x2C7C
    )


def _comment_end(src: str, i: int) -> int:
    """End of the block comment whose `/-` is at i."""
    n, j, depth = len(src), min(i + 3, len(src)), 1
    while j < n:
        if src.startswith("-/", j):
            depth, j = depth - 1, j + 2
            if not depth:
                return j
        elif src.startswith("/-", j):
            depth, j = depth + 1, j + 2
        else:
            j += 1
    return n


def _string_end(src: str, j: int, interpolated: bool) -> tuple[int, bool]:
    """Scan a string body from j (after `"` or a hole's `}`): (end, stopped at a `{`)."""
    while j < len(src):
        if src[j] == "\\":
            j += 2
        elif src[j] == '"':
            return j + 1, False
        elif interpolated and src[j] == "{":
            return j + 1, True
        else:
            j += 1
    return len(src), False


#: A token: (kind, text, start, end); kind `id` (a dotted name, `«»` parts included),
#: `lit` (a literal) or `sym` (one other character).
Token = tuple[str, str, int, int]


def _push(toks: list[Token], kind: str, text: str, a: int, b: int) -> None:
    """Append a token, gluing `foo` `.` `«a b»` into the one name `foo.«a b»`."""
    if toks and toks[-1][3] == a and toks[-1][0] == "id":
        prev = toks[-1][1]
        if (kind == "sym" and text == ".") or (kind == "id" and prev.endswith(".")):
            toks[-1] = ("id", prev + text, toks[-1][2], b)
            return
    toks.append((kind, text, a, b))


def _term_start(toks: list[Token], k: int) -> int:
    """Index of the first token of the `term:max` that ends at toks[k] (a name, a
    literal, or a bracketed group, with `[i]` suffixes), or -1."""
    while k >= 0:
        kind, text, _, _ = toks[k]
        if kind in ("id", "lit"):
            if k >= 2 and toks[k - 1][:2] == ("sym", ".") and toks[k - 1][3] == toks[k][2]:
                k -= 2  # `(stx, stx).1` / `(f x).field`: projection on the term before `.`
                continue
            return k
        if kind != "sym" or text not in _CLOSERS:
            return -1
        depth, j = 0, k
        while j >= 0:
            if toks[j][0] == "sym" and toks[j][1] in _CLOSERS:
                depth += 1
            elif toks[j][0] == "sym" and toks[j][1] in _CLOSERS.values():
                depth -= 1
                if not depth:
                    break
            j -= 1
        if j < 0:
            return -1
        if text == "]" and j and toks[j - 1][3] == toks[j][2] and toks[j - 1][0] != "sym":
            k = j - 1  # `stx[0]`: an index on the term before it
            continue
        if text == "]" and j and toks[j - 1][3] == toks[j][2] and toks[j - 1][1] in _CLOSERS:
            k = j - 1  # `(f x)[0]`
            continue
        return j
    return -1


def _interpolates(toks: list[Token], quote: int) -> str | None:
    """Whether the string at `quote` is `interpolatedStr`: "yes", "dbg_trace" (a term's
    interpolated string, a tactic's plain one), or None."""
    if not toks:
        return None
    kind, text, _, end = toks[-1]
    ids = [t[1] if t[0] == "id" else None for t in toks[-4:]]
    ids = [None] * (4 - len(ids)) + ids
    if kind == "id":
        if text in _INTERP_KEYWORDS:
            return "dbg_trace" if text == "dbg_trace" else "yes"
        if text == "v!" and end == quote:  # Lake's `v!`, no space before the string
            return "yes"
        if ids[2] in _INTERP_NAMED:
            return "yes"
        k = _term_start(toks, len(toks) - 2)
        if k > 0 and toks[k - 1][0] == "id" and toks[k - 1][1] in _INTERP_NAMED_AT:
            return "yes"
    if (
        (kind, text) == ("sym", "]")
        and ids[0] in _INTERP_TRACE
        and ids[2] is not None
        and toks[-3][:2] == ("sym", "[")
        and toks[-4][3] == toks[-3][2]
    ):
        return "yes"
    k = _term_start(toks, len(toks) - 1)
    if k > 0 and toks[k - 1][:2] == ("id", "throwErrorAt"):
        return "yes"
    return None


def lex(
    src: str, dbg_trace: dict[int, bool] | None = None
) -> tuple[list[tuple[str, int, int]], list[int]]:
    """Cover `src` with (kind, start, end) spans: `code`, `comment`, `string` (a string
    literal's text, quotes and hole braces included; a hole's term is `code`), `char` and
    `name` (`«...»`). Also returns where a `dbg_trace` string with a `{` starts: a term's
    `dbg_trace` takes an interpolated string, a tactic's a plain one. `dbg_trace` maps such
    a position to the reading taken (default: interpolated)."""
    spans: list[tuple[str, int, int]] = []
    ambiguous: list[int] = []
    holes: list[int] = []  # brace depth inside each open interpolation hole
    toks: list[Token] = []  # the code's tokens so far, comments and whitespace left out
    i, n = 0, len(src)

    def add(kind: str, a: int, b: int) -> None:
        if spans and spans[-1][0] == kind and spans[-1][2] == a:
            spans[-1] = (kind, spans[-1][1], b)
        else:
            spans.append((kind, a, b))

    while i < n:
        c = src[i]
        if src.startswith("/-", i):
            j = _comment_end(src, i)
            add("comment", i, j)
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            add("comment", i, j)
        elif c == '"':
            how = _interpolates(toks, i)
            interp = how is not None
            if how == "dbg_trace" and _string_end(src, i + 1, True)[1]:
                ambiguous.append(i)
                interp = (dbg_trace or {}).get(i, True)
            j, hole = _string_end(src, i + 1, interp)
            add("string", i, j)
            _push(toks, "lit", "0", i, j)
            if hole:
                holes.append(0)
                _push(toks, "sym", "{", j - 1, j)
        elif c == "'" and src[i + 1 : i + 2] != "'" and (m := _CHAR.match(src, i)):
            j = m.end()
            add("char", i, j)
            _push(toks, "lit", "0", i, j)
        elif c == "r" and (m := _RAW_START.match(src, i)):
            close = '"' + m.group(1)
            j = src.find(close, m.end())
            j = n if j < 0 else j + len(close)
            add("string", i, j)
            _push(toks, "lit", "0", i, j)
        elif c == "«":
            j = src.find("»", i)
            j = n if j < 0 else j + 1
            add("name", i, j)
            _push(toks, "id", src[i:j], i, j)
        elif c.isascii() and c.isdigit():
            m = _NUMBER.match(src, i)
            j = m.end() if m else i + 1
            add("code", i, j)
            _push(toks, "lit", src[i:j], i, j)
        elif is_id_first(c):
            j = i + 1
            while j < n:
                if is_id_rest(src[j]):
                    j += 1
                elif src[j] == "." and j + 1 < n and is_id_first(src[j + 1]):
                    j += 2
                else:
                    break
            add("code", i, j)
            _push(toks, "id", src[i:j], i, j)
        elif holes and c == "}" and not holes[-1]:
            holes.pop()
            _push(toks, "sym", "}", i, i + 1)
            j, hole = _string_end(src, i + 1, True)
            add("string", i, j)
            if hole:
                holes.append(0)
                _push(toks, "sym", "{", j - 1, j)
        else:
            if holes and c in "{}":
                holes[-1] += 1 if c == "{" else -1
            j = i + 1
            add("code", i, j)
            if not c.isspace():
                _push(toks, "sym", c, i, j)
        i = j
    return spans, ambiguous


def readings(src: str, limit: int = 64) -> list[str] | None:
    """`src` with comments blanked, once per way of reading its `dbg_trace` strings
    (each as a term's or a tactic's, independently); None past `limit` readings."""
    out: list[str] = []
    todo: list[dict[int, bool]] = [{}]
    while todo:
        chosen = todo.pop()
        spans, ambiguous = lex(src, chosen)
        out.append(_blank_comments(src, spans))
        if len(out) > limit:
            return None
        fixed = dict(chosen)
        for p in ambiguous:
            if p not in chosen:
                todo.append({**fixed, p: False})
                fixed[p] = True
    return out


def main() -> None:
    args, excl = [], set()
    it = iter(sys.argv[1:])
    for a in it:
        if a == "--exclude":
            excl.add(os.path.normpath(next(it, "")))
        else:
            args.append(a)
    if len(args) != 2:
        print(__doc__.strip().splitlines()[2], file=sys.stderr)
        sys.exit(2)
    pat, root = re.compile(args[0]), args[1]
    hits = 0
    for d, dirs, files in os.walk(root):
        dirs[:] = sorted(
            x
            for x in dirs
            if x != ".lake"
            and os.path.normpath(os.path.relpath(os.path.join(d, x), root)) not in excl
        )
        for f in sorted(files):
            if not f.endswith(".lean"):
                continue
            p = os.path.join(d, f)
            rel = os.path.normpath(os.path.relpath(p, root))
            if rel in excl:
                continue
            with open(p, encoding="utf-8", errors="replace") as fh:
                text = fh.read()
            raw = text.split("\n")
            seen = readings(text)
            if seen is None:
                hits += 1
                print(f"./{rel}:1: too many dbg_trace strings to read each way  | {raw[0]}")
                continue
            lines = [r.split("\n") for r in seen]
            for k in range(len(raw)):
                m = next((m for r in lines if (m := pat.search(r[k]))), None)
                if m:
                    hits += 1
                    print(f"./{rel}:{k + 1}: {m.group(0)}  | {raw[k].strip()}")
    sys.exit(1 if hits else 0)


if __name__ == "__main__":
    main()
