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

"""The language-neutral differential test: a language's frontend and Lean
interpreter against its pinned oracle, one program at a time.

    langdriver.py --lang L [--frontend FRONTEND] [--jobs N] PROGRAM ...
    langdriver.py --lang L --smoke        (the oracle's smoke test)
    langdriver.py --lang L --mix PROGRAM ...   (the oracle's outcome mix: OK / EXC / other)
    langdriver.py --lang L --shell        (the gate settings as bash assignments)

Everything language-specific is in the plug-in
`Languages/<L>/Conformance/oracle/hooks.py` (interface: `tools/README.md`,
"Adding a language"; a skeleton in `Languages/_template/`).

Each program carries its cases on lines `<COMMENT> lhl-case: FUNC ARGS_JSON`
(FUNC matching `[\\w.]+`, ARGS_JSON a JSON array whose meaning the hooks fix). A
program whose first line is `<COMMENT> expect-reject: REASON` must be rejected by
the frontend (exit 3) with one stderr line `REJECT <reason>` containing REASON,
word-bounded.

Per program: translate (`hooks.translate`; exit code 0 a translation, 3 a
rejection, anything else a crash: an `error`); run the cases under the oracle
(`hooks.run_oracle`, None for a whole-program timeout); run them under the Lean
interpreter (one `lake env lean` per program, of `hooks.lean_prepare` and one
`hooks.lean_case` line per case, in its own process group, killed after
`LEANSEM_LEAN_TIMEOUT` seconds); compare line by line, in the outcome format of
`tools/README.md`. Verdicts, one JSON line per program: `agree`, `diverge` (with
both outcomes), `rejected`, `unexpected-reject` (a program with cases rejected),
`reject-ok`, `reject-wrong`, `reject-missing`, `discarded` (no case decided),
`error` (a frontend crash, an output line count other than the case count, an
exception). After a whole-program oracle timeout each case is rerun alone (a
case that still times out is `TIMEOUT`). A case is dropped only
when `hooks.undecided(oracle, lean)` says both sides failed to decide it alike;
any other mismatch is a divergence. Optional `hooks.split_outcome(line)` splits
an oracle line into the part compared and a note (C: the builds' outcomes of an
`EXC ub` case); an `agree` row lists the notes (`oracle_notes`), a `diverge` row
shows the whole line. Exits 1 on `diverge`, `error`,
`reject-missing`, `reject-wrong` or `unexpected-reject`.

`LEANSEM_LEAN_DIR` points at a mutated copy of the semantics
(`tools/langmutate.py`). Every layer reads and writes the results store
(`tools/results.py`): the frontend by program, frontend identity, the shared
emitter `Core/Frontend/lean_module.py` and hooks; the
oracle by program, cases, oracle identity and hooks; the interpreter by the run
file and its import closure (`results.lean_inputs`).
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import json
import os
import re
import shlex
import signal
import subprocess
import sys
import tempfile
from types import ModuleType

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import results  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_DIR = os.environ.get("LEANSEM_LEAN_DIR", ROOT)
# A Lean run that takes longer is an error, never a hang (not cached).
LEAN_TIMEOUT = int(os.environ.get("LEANSEM_LEAN_TIMEOUT", "300"))
FAILING = ("diverge", "error", "reject-missing", "reject-wrong", "unexpected-reject")


def hooks_path(lang: str) -> str:
    return os.path.join(ROOT, "Languages", lang, "Conformance", "oracle", "hooks.py")


def load_hooks(lang: str) -> ModuleType:
    path = hooks_path(lang)
    if not os.path.exists(path):
        sys.exit(f"langdriver: no hooks for {lang}: {path}")
    return load_source(f"lhl_hooks_{lang}", path)


def load_source(name: str, path: str) -> ModuleType:
    """Execute `path` as a module from its source, never through a cached `.pyc`
    (an edit within the timestamp resolution of the cache would go unseen, and the
    hooks' hash keys the results)."""
    mod = ModuleType(name)
    mod.__file__ = path
    exec(compile(open(path).read(), path, "exec"), mod.__dict__)
    return mod


class Driver:
    def __init__(self, lang: str, frontend: str | None = None):
        self.lang = lang
        self.h = load_hooks(lang)
        self.frontend = frontend or os.environ.get("LEANSEM_FRONTEND") or os.path.join(ROOT, self.h.FRONTEND)
        # The hooks decide how each layer is run: their source is part of every key.
        hid = results.file_hash(hooks_path(lang))
        # Every frontend imports the shared emitter: the copy next to the frontend
        # (a mutated tree's own), whatever the hooks list.
        emitter = os.path.realpath(os.path.join(os.path.dirname(os.path.realpath(self.frontend)),
                                                "..", "..", "..", "Core", "Frontend", "lean_module.py"))
        self.fid = [hid, results.file_hash(emitter) if os.path.exists(emitter) else None,
                    self.h.frontend_identity(self.frontend)]
        self.oid = [hid, self.h.oracle_identity()]
        c = re.escape(self.h.COMMENT)
        self.case_re = re.compile(rf"^{c} lhl-case: ([\w.]+) (.*)$", re.M)
        self.reject_re = re.compile(rf"{c} expect-reject: (.*)")

    def cases_of(self, src: str) -> list[tuple[str, list]]:
        return [(m.group(1), json.loads(m.group(2))) for m in self.case_re.finditer(src)]

    def translate(self, path: str) -> dict:
        """The frontend's verdict on `path`: {rc, stdout, stderr}; a translation or
        a rejection is cached, anything else (a crash) is not."""
        k = results.key(f"langdriver-{self.lang}-frontend", open(path, "rb").read(), self.fid)
        hit = results.get("frontend", k)
        if hit is not None:
            return hit
        out = self.h.translate(path, self.frontend)
        out = {"rc": out["rc"], "stdout": out["stdout"], "stderr": out["stderr"][-4000:]}
        if out["rc"] in (0, 3):
            results.put("frontend", k, out)
        return out

    def run_oracle(self, path: str, cases: list) -> list[str] | None:
        """The oracle's outcome per case, or None on a timeout (not cached: a
        timeout is a property of the machine, not of the inputs)."""
        k = results.key(f"langdriver-{self.lang}-oracle", open(path, "rb").read(), cases, self.oid)
        hit = results.get("oracle", k)
        if hit is not None:
            return hit["outcomes"]
        out = self.h.run_oracle(path, cases)
        if out is not None:
            results.put("oracle", k, {"outcomes": out})
        return out

    def oracle_case(self, path: str, case: tuple) -> str:
        """One case's oracle outcome, run alone (after a whole-program timeout):
        its one line, or `TIMEOUT` if even the single case times out."""
        out = self.run_oracle(path, [case])
        if out is None:
            return "TIMEOUT"
        if len(out) != 1:
            raise RuntimeError(f"oracle printed {len(out)} lines for one case")
        return out[0]

    def lean_text(self, translation: str, cases: list) -> str:
        lines = [self.h.lean_prepare(translation)]
        lines += [self.h.lean_case(f, args) for f, args in cases]
        return "\n".join(lines) + "\n"

    def one(self, path: str) -> dict:
        src = open(path).read()
        rej = self.reject_re.match(src)
        t = self.translate(path)
        if t["rc"] not in (0, 3):
            # A crash, never a rejection: not even for a rejection program whose
            # reason happens to appear in the traceback.
            return {"program": path, "verdict": "error",
                    "message": f"frontend crashed (exit {t['rc']}): {t['stderr'].strip()[-2000:]}"}
        if t["rc"] == 3:
            msg = t["stderr"].strip()
            if rej:
                # The reason must appear, word-bounded, in the frontend's one
                # `REJECT <reason>` line; anything else in stderr never matches.
                reasons = re.findall(r"^REJECT (.*)$", t["stderr"], re.M)
                pat = r"(?<!\w)" + re.escape(rej.group(1).strip()) + r"(?!\w)"
                ok = len(reasons) == 1 and re.search(pat, reasons[0]) is not None
                return {"program": path, "verdict": "reject-ok" if ok else "reject-wrong", "message": msg}
            # A program with cases is meant to be accepted: rejecting it is a failure
            # (rejection programs carry `expect-reject:` instead).
            verdict = "unexpected-reject" if self.cases_of(src) else "rejected"
            return {"program": path, "verdict": verdict, "message": msg}
        if rej:
            return {"program": path, "verdict": "reject-missing"}
        cases = self.cases_of(src)
        if not cases:
            return {"program": path, "verdict": "error", "message": f"no {self.h.COMMENT} lhl-case lines"}
        want = self.run_oracle(path, cases)
        if want is None:
            # A whole-program timeout decides nothing by itself: each case runs
            # alone, so a slow case is that case's TIMEOUT and the others get
            # their real outcomes; then the normal per-case comparison, where a
            # TIMEOUT is dropped only against what `hooks.undecided` allows.
            want = [self.oracle_case(path, c) for c in cases]
        got = run_lean(self.lean_text(t["stdout"], cases))
        # One outcome line per case on each side, or nothing is compared: a short
        # or long output would shift or drop cases.
        if len(want) != len(cases) or len(got) != len(cases):
            return {"program": path, "verdict": "error",
                    "message": f"{len(cases)} cases, {len(want)} oracle lines, {len(got)} Lean lines"}
        # A case is discarded only when neither side decides it in the same way
        # (`hooks.undecided`). Any other undecided outcome on the Lean side is a
        # divergence: an interpreter that wrongly runs out of fuel or resources
        # must not pass.
        # An oracle line may carry a note (`hooks.split_outcome`): only its
        # compared part is compared; a diverging case shows the whole line, an
        # agreeing one keeps the note in the row (`oracle_notes`).
        split = [self.split(w) for w in want]
        kept = [(c, w, s, g) for c, w, (s, _), g in zip(cases, want, split, got) if not self.h.undecided(s, g)]
        diffs = [{"case": c, self.h.ORACLE_NAME: w, "lean": g} for c, w, s, g in kept if s != g]
        if diffs:
            return {"program": path, "verdict": "diverge", "diffs": diffs}
        if not kept:
            return {"program": path, "verdict": "discarded", "message": "no case decided", "cases": len(cases)}
        notes = [{"case": c, "note": n} for c, (_, n) in zip(cases, split) if n is not None]
        return {"program": path, "verdict": "agree", "cases": len(kept),
                **({"discarded_cases": len(cases) - len(kept)} if len(kept) < len(cases) else {}),
                **({"oracle_notes": notes} if notes else {})}

    def split(self, line: str) -> tuple[str, str | None]:
        """`hooks.split_outcome(line)` if the hooks define it: (the compared part,
        a note or None); else the whole line, no note."""
        f = getattr(self.h, "split_outcome", None)
        return f(line) if f else (line, None)

    def smoke(self) -> int:
        """Run `hooks.smoke_case()` under the oracle (uncached); 0 if it prints the
        expected line."""
        text, cases, want = self.h.smoke_case()
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "smoke" + self.h.EXT)
            open(p, "w").write(text)
            got = self.h.run_oracle(p, cases)
        if got != [want]:
            print(f"langdriver: {self.lang} oracle smoke test: got {got!r}, want {[want]!r}", file=sys.stderr)
            return 1
        return 0


def run_lean(text: str) -> list[str]:
    """The interpreter's outcome per case: one `lake env lean` run of `text`,
    keyed by the sources it reads (`results.lean_inputs`)."""
    k = results.key("langdriver-lean", text, results.lean_inputs(LEAN_DIR, text))
    hit = results.get("lean", k)
    if hit is not None:
        return hit["outcomes"]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, dir=LEAN_DIR) as w:
        w.write(text)
        p = w.name
    try:
        # Own process group: on a timeout the `lean` that `lake env` started dies too.
        proc = subprocess.Popen(["lake", "env", "lean", p], stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, text=True, cwd=LEAN_DIR,
                                start_new_session=True)
        try:
            stdout, stderr = proc.communicate(timeout=LEAN_TIMEOUT)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.communicate()
            raise RuntimeError(f"lean-timeout: run exceeded {LEAN_TIMEOUT} s")
    finally:
        os.unlink(p)
    if proc.returncode != 0:
        raise RuntimeError(f"lean failed:\n{stdout}\n{stderr}")
    out = stdout.splitlines()
    results.put("lean", k, {"outcomes": out})
    return out


def run_programs(paths: list[str], hooks: str, jobs: int = 1, frontend: str | None = None) -> list[dict]:
    """The verdict row of each program, in order, for the language `hooks` names
    (its `Languages/<hooks>/Conformance/oracle/hooks.py`). For suite runners
    (`Conformance/suite.py`): they extract programs, this judges them. An
    exception while judging one program is that program's `error` row."""
    d = Driver(hooks, frontend)

    def guarded(p: str) -> dict:
        try:
            return d.one(p)
        except Exception as e:  # noqa: BLE001
            return {"program": p, "verdict": "error", "message": str(e)[:2000]}

    with concurrent.futures.ThreadPoolExecutor(max(1, jobs)) as ex:
        return list(ex.map(guarded, paths))


def mix(paths: list[str], lang: str, jobs: int = 1) -> dict:
    """The oracle's outcome mix over the cases of the programs the frontend
    translates: how many cases end `OK`, `EXC` (and which classes) or otherwise
    (`TIMEOUT`; after a whole-program timeout each case is run alone). Read from the results store where present,
    computed (and stored) otherwise. A corpus that mostly raises tests the error
    paths, not the values."""
    d = Driver(lang)

    def of(p: str) -> list[str]:
        if d.translate(p)["rc"] != 0:
            return []
        cases = d.cases_of(open(p).read())
        if not cases:
            return []
        out = d.run_oracle(p, cases)
        out = out if out is not None else [d.oracle_case(p, c) for c in cases]
        return [d.split(x)[0] for x in out]

    with concurrent.futures.ThreadPoolExecutor(max(1, jobs)) as ex:
        lines = [x for xs in ex.map(of, paths) for x in xs]
    n = len(lines)
    ok = sum(x.startswith("OK ") for x in lines)
    exc = collections.Counter(x[4:] for x in lines if x.startswith("EXC "))
    other = n - ok - sum(exc.values())
    share = (lambda k: round(k / n, 4)) if n else (lambda k: 0.0)  # noqa: E731
    return {"programs": len(paths), "cases": n, "ok": ok, "exc": sum(exc.values()), "other": other,
            "ok_share": share(ok), "exc_share": share(sum(exc.values())), "other_share": share(other),
            "exc_classes": dict(exc.most_common())}


def shell_settings(lang: str) -> str:
    """The hooks' gate settings as bash assignments, for `lang_gates` in
    `ci/check.sh`: ext, unit_targets, gen_dev ("seed:count" of the generated dev
    corpus) and oracle_desc."""
    h = load_hooks(lang)
    q = shlex.quote
    arr = lambda xs: "(" + " ".join(q(str(x)) for x in xs) + ")"  # noqa: E731
    return "\n".join([f"ext={q(h.EXT)}", f"unit_targets={arr(h.UNIT_TARGETS)}",
                      f"gen_dev={arr(f'{s}:{n}' for s, n in h.GEN_DEV)}",
                      f"oracle_desc={q(h.oracle_description())}"])


def main(argv: list[str] | None = None) -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lang", required=True)
    ap.add_argument("--frontend")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--mix", action="store_true")
    ap.add_argument("--shell", action="store_true")
    ap.add_argument("programs", nargs="*")
    a = ap.parse_args(argv)
    if a.shell:
        print(shell_settings(a.lang))
        return
    if a.smoke:
        sys.exit(Driver(a.lang, a.frontend).smoke())
    if not a.programs:
        ap.error("no programs")
    if a.mix:
        print(json.dumps(mix(a.programs, a.lang, a.jobs)))
        return
    bad = False
    for r in run_programs(a.programs, a.lang, a.jobs, a.frontend):
        print(json.dumps(r), flush=True)
        bad |= r["verdict"] in FAILING
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
