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

"""Conformance of `c2lhl.py --byte-order big` (README "Byte order").

The oracle is the pinned clang for the big-endian target (`c2lhl.BIG_TARGET`): no
big-endian machine runs here, so each case is the pinned compiler's own evaluation of
the call, constant-folded at -O2 into `ret i64 <value>` of a function `lhl_case<i>`
(`long long lhl_case<i>(void) { return f(args); }`, internal linkage removed from the
program's functions so the call is folded, not kept); a case that does not fold to a
constant is an error, never agreement. The same fold for the little-endian twin target
(`armv7m-none-eabi`) is compared with the ordinary (little-endian) translation, which
checks the fold method against the run oracle the C gate already validates.

The Lean side: the translation (`--byte-order big`, resp. none), run by `C.runCase`
as `tools/langdriver.py` does (`hooks.lean_prepare`, `hooks.lean_case`).

    driver.py [PROGRAM.c ...]     (default: handwritten/*.c and reject/*.c here)

Programs carry `// lhl-case: FUNC [ARGS]` lines (integer arguments and result) or one
`// expect-reject: REASON` line (rejected under --byte-order big for that reason).
Prints one JSON line per program; exits 1 on any divergence or error."""
import glob, json, os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
C_DIR = os.path.dirname(os.path.dirname(HERE))
ROOT = os.path.dirname(os.path.dirname(C_DIR))
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, os.path.join(C_DIR, "Conformance", "oracle"))
sys.path.insert(0, os.path.join(C_DIR, "Frontend"))
import hooks  # noqa: E402
import langdriver  # noqa: E402
import toolchain  # noqa: E402

FE = os.path.join(C_DIR, "Frontend", "c2lhl.py")
TARGETS = {"big": "armebv7m-none-eabi", "little": "armv7m-none-eabi"}
CASE = re.compile(r"^// lhl-case: (\w+) (.*)$", re.M)
REJ = re.compile(r"^// expect-reject: (.*)$", re.M)


def fold(src: str, cases: list, target: str) -> list[str]:
    body = re.sub(r"\bstatic\s+(inline\s+)?(?=[^;=()]*\()", "", src)  # fold calls, keep them visible
    tu = body + "\n" + "".join(
        f"long long lhl_case{i}(void) {{ return (long long){f}({', '.join(f'({a}LL)' for a in args)}); }}\n"
        for i, (f, args) in enumerate(cases))
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "t.c")
        open(p, "w").write(tu)
        flags = [f for f in toolchain.lang_flags() if not f.startswith("--target=") and f != "-fsigned-char"]
        r = toolchain.run([f"--target={target}", "-ffreestanding", *flags, "-O2", "-S", "-emit-llvm",
                           "-Wno-everything", p, "-o", "-"])
    if r.returncode != 0:
        raise RuntimeError(f"oracle compile failed: {r.stderr[-500:]}")
    out = []
    for i in range(len(cases)):
        m = re.search(rf"define [^@]*i64 @lhl_case{i}\(\)[^{{]*\{{\s*ret i64 (-?\d+)\s*\}}", r.stdout)
        out.append(f"OK {m.group(1)}" if m else "NOFOLD")
    return out


def lean(path: str, order: str, cases: list) -> list[str]:
    args = [sys.executable, FE, "--src", path, "--module", "T"] + (["--byte-order", "big"] if order == "big" else [])
    t = subprocess.run(args, capture_output=True, text=True, timeout=600)
    if t.returncode != 0:
        raise RuntimeError(f"frontend ({order}) exit {t.returncode}: {t.stderr.strip()[-500:]}")
    text = "\n".join([hooks.lean_prepare(t.stdout)] + [hooks.lean_case(f, a) for f, a in cases]) + "\n"
    return langdriver.run_lean(text)


def one(path: str) -> dict:
    src = open(path).read()
    rej = REJ.search(src)
    if rej:
        t = subprocess.run([sys.executable, FE, "--src", path, "--module", "T", "--byte-order", "big"],
                           capture_output=True, text=True, timeout=600)
        reasons = re.findall(r"^REJECT (.*)$", t.stderr, re.M)
        ok = t.returncode == 3 and len(reasons) == 1 and rej.group(1).strip() in reasons[0]
        return {"program": path, "verdict": "reject-ok" if ok else "reject-wrong",
                "message": t.stderr.strip()[-300:]}
    cases = [(f, json.loads(a)) for f, a in CASE.findall(src)]
    if not cases:
        return {"program": path, "verdict": "error", "message": "no lhl-case lines"}
    rows = []
    for order in ("big", "little"):
        want = fold(src, cases, TARGETS[order])
        got = lean(path, order, cases)
        for (f, a), w, g in zip(cases, want, got):
            rows.append({"order": order, "case": f"{f} {a}", "oracle": w, "lean": g,
                         "agree": w == g and w != "NOFOLD"})
    bad = [r for r in rows if not r["agree"]]
    return {"program": path, "verdict": "agree" if not bad else "diverge", "cases": len(rows),
            "bad": bad}


def main():
    paths = sys.argv[1:] or sorted(glob.glob(os.path.join(HERE, "handwritten", "*.c")) +
                                   glob.glob(os.path.join(HERE, "reject", "*.c")))
    fail = 0
    for p in paths:
        try:
            r = one(p)
        except Exception as e:  # noqa: BLE001
            r = {"program": p, "verdict": "error", "message": str(e)[-500:]}
        print(json.dumps(r))
        fail |= r["verdict"] not in ("agree", "reject-ok")
    sys.exit(1 if fail else 0)


if __name__ == "__main__":
    main()
