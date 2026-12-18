#!/usr/bin/env python3
# Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
# SPDX-License-Identifier: Apache-2.0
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

"""Textual `sorry`/`admit` gate of the Csem-direct stack (README.md, "No `sorry` in the source text").

usage: python3 -I tests/licence/check_nosorry.py [FILE...]
       python3 -I tests/licence/check_nosorry.py --self-test

Fails (exit 1) on every `sorry`, `admit` or `sorryAx` token, also as the last component of a dotted name
(`_root_.sorryAx`, also quoted: `«sorryAx»`, `Lean.«sorryAx»`; a quoted `«sorry»`/`«admit»` is an identifier, not the
keyword), and on the tactic `stop` (`repeat sorry`) in tactic position (after `by`, `;`, `<;>`
or a bullet, or alone on its line; `stop` is also an ordinary identifier), outside comments and string
literals, in the Lean sources of the Csem-direct stack: every `.lean` file under
`verifier/SafeCompCert/CsemDirect/`, `verifier/SafeCompCert/CsemDirect.lean`,
`verifier/SafeCompCert/Testing/CsemDirect*.lean` and the modules of `clean_modules.txt` (or the given
files).  The kernel replay and `#print axioms` catch a `sorry` that is elaborated; this gate also catches
the dead ones (in a declaration that is never built, after `#exit`, ...): rule "zero `sorry`/`admit` in
source text, even dead".

The lexer knows Lean's line comments (`--`), nested block comments (`/- -/`, doc comments included),
string literals (with escapes; the `{…}` holes of interpolated strings, `s!`/`m!`/`f!` or any `…!`
prefix and the strings of `throwError`/`logInfo`/…, are lexed as code), raw strings (`r"..."`,
`r#"..."#`) and character literals; a token is a maximal identifier (letters, digits, `_`, `'`, `!`, `?`,
subscripts, dots), so `sorryFree`, `h_admit` or `Foo.sorry_lemma` are not tokens `sorry`/`admit`.
Structural limit of a text gate: meta-level code that builds a `sorry` term (`mkSorry`,
`Lean.Elab.admitGoal`, `elabTermEnsuringType` of a string, …) is not seen; it needs `import Lean` and is
caught by `#print axioms` and the kernel replay when elaborated.  Needs only python3, no build.
"""
import bisect
import collections
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
V = os.path.normpath(os.path.join(HERE, '..', '..', 'SafeCompCert'))
REPO = os.path.normpath(os.path.join(HERE, '..', '..', '..'))
BAD = {'sorry', 'admit', 'sorryAx'}
QUICK = re.compile(r'sorry|admit|stop')
CHAR_LIT = re.compile(r"'(\\x[0-9a-fA-F]{2}|\\u[0-9a-fA-F]{4}|\\.|[^\\'\n])'")


def ident_char(c):
    return c.isalnum() or c in "_'!?." or '₀' <= c <= 'ₜ' or 'ᵢ' <= c <= 'ᵪ'


def ident_start(c):
    return c.isalpha() or c == '_'


INTERP_FUNS = {'throwError', 'throwErrorAt', 'logInfo', 'logInfoAt', 'logWarning', 'logWarningAt', 'logError',
               'logErrorAt', 'throwTacticEx', 'trace'}
TACTIC_LEAD = {'by', ';', '<;>', '·', '.'}


def lex(text):
    """The code tokens of a Lean source, [(position, token)]: identifiers (dotted names whole), string
    literals as `"`, and the other characters one by one (`<;>` as one token); comments are skipped and
    the `{…}` holes of interpolated strings (`s!`, `m!`, `f!`, any `…!` prefix, `throwError`,
    `logInfo`, …) are lexed as code."""
    toks = []
    n = len(text)

    def comment_end(i):
        depth, j = 1, i + 2
        while j < n and depth:
            if text.startswith('/-', j):
                depth, j = depth + 1, j + 2
            elif text.startswith('-/', j):
                depth, j = depth - 1, j + 2
            else:
                j += 1
        return j

    def string_end(i, interp):
        j = i + 1
        while j < n and text[j] != '"':
            if text[j] == '\\':
                j += 2
            elif interp and text[j] == '{':
                j = code(j + 1, True)
            else:
                j += 1
        return min(j + 1, n)

    def code(i, hole):
        depth = 0
        while i < n:
            c = text[i]
            if text.startswith('--', i):
                j = text.find('\n', i)
                i = n if j < 0 else j
                continue
            if text.startswith('/-', i):
                i = comment_end(i)
                continue
            prev = text[i - 1] if i else ' '
            if hole and c == '{':
                depth += 1
            elif hole and c == '}':
                if depth == 0:
                    return i + 1
                depth -= 1
            if c == 'r' and not ident_char(prev):
                m = re.match(r'r(#*)"', text[i:i + 66])
                if m:
                    close = '"' + m.group(1)
                    j = text.find(close, i + len(m.group(0)))
                    toks.append((i, '"'))
                    i = n if j < 0 else j + len(close)
                    continue
            if c == '"':
                last_tok = toks[-1][1] if toks else ''
                interp = (last_tok.endswith('!') and last_tok != '!') or last_tok in INTERP_FUNS
                toks.append((i, '"'))
                i = string_end(i, interp)
                continue
            if c == "'" and not ident_char(prev):
                m = CHAR_LIT.match(text, i)
                if m:
                    toks.append((i, "'"))
                    i = m.end()
                    continue
            if (ident_start(c) or c == '«') and not ident_char(prev):
                # an identifier, its `«…»` components unquoted (`Lean.«ofReduceBool»` is the name
                # `Lean.ofReduceBool`); a name whose last component is quoted gets the prefix `«` (it is
                # never the keyword `sorry`/`admit`, but `«sorryAx»` is the axiom; review csd-b10-review1 S4)
                j, out, quoted = i, [], False
                while j < n and (ident_char(text[j]) or text[j] == '«'):
                    if text[j] == '«':
                        k = text.find('»', j)
                        k = n if k < 0 else k
                        out.append(text[j + 1:k])
                        quoted, j = True, k + 1
                    else:
                        if text[j] != '.':
                            quoted = False
                        out.append(text[j])
                        j += 1
                toks.append((i, ('«' if quoted else '') + ''.join(out)))
                i = j
                continue
            if text.startswith('<;>', i):
                toks.append((i, '<;>'))
                i += 3
                continue
            if not c.isspace():
                toks.append((i, c))
            i += 1
        return n

    code(0, False)
    return toks


def bad_tokens(text):
    """[(line, column, token)] of the forbidden tokens of a Lean source: `sorry`, `admit`, `sorryAx` (also as
    the last component of a dotted name, e.g. `_root_.sorryAx`), and the tactic `stop` (`repeat sorry`)
    in tactic position (after `by`, `;`, `<;>` or a bullet, or alone on its line: `stop` is also an
    ordinary identifier)."""
    starts = [0] + [k + 1 for k, ch in enumerate(text) if ch == '\n']

    def linecol(pos):
        ln = bisect.bisect_right(starts, pos)
        return ln, pos - starts[ln - 1] + 1
    toks = lex(text)
    per_line = collections.Counter(linecol(p)[0] for p, _ in toks)
    out = []
    for k, (pos, tok) in enumerate(toks):
        ln, col = linecol(pos)
        last = tok.lstrip('«').split('.')[-1]
        if tok[0] == '«':
            if last == 'sorryAx':   # a quoted `sorry`/`admit` is an identifier, a quoted `sorryAx` the axiom
                out.append((ln, col, tok))
        elif last in BAD and tok[0] != '"':
            out.append((ln, col, tok))
        elif tok == 'stop' and ((k > 0 and toks[k - 1][1] in TACTIC_LEAD) or per_line[ln] == 1):
            out.append((ln, col, tok))
    return out


def default_files():
    out = []
    for d, _, fs in os.walk(os.path.join(V, 'CsemDirect')):
        out += [os.path.join(d, f) for f in fs if f.endswith('.lean')]
    if os.path.exists(os.path.join(V, 'CsemDirect.lean')):
        out.append(os.path.join(V, 'CsemDirect.lean'))
    tdir = os.path.join(V, 'Testing')
    out += [os.path.join(tdir, f) for f in os.listdir(tdir) if f.startswith('CsemDirect') and f.endswith('.lean')]
    # the modules outside CsemDirect (`clean_modules.txt`: the rest of the Csem-direct stack, trusted
    # vocabulary included)
    for line in open(os.path.join(HERE, 'clean_modules.txt'), encoding='utf-8'):
        m = line.split('#', 1)[0].strip()
        if m.startswith('SafeCompCert.'):
            p = os.path.join(os.path.dirname(V), m.replace('.', '/') + '.lean')
            if os.path.isfile(p):
                out.append(p)
    return sorted(set(out))


def check(files):
    bad = []
    for f in files:
        text = open(f, encoding='utf-8', errors='replace').read()
        if not QUICK.search(text):  # no forbidden token can occur (fast path, C-speed search)
            continue
        for ln, col, tok in bad_tokens(text):
            bad.append((f, ln, col, tok))
    return bad


def rel(f):
    return os.path.relpath(f, REPO) if f.startswith(REPO + os.sep) else f


def self_test():
    cases = [
        # (label, text, expected tokens)
        ('sorry as a term', 'theorem t : 1 = 2 := sorry\n', ['sorry']),
        ('admit as a tactic', 'theorem t : 1 = 2 := by\n  admit\n', ['admit']),
        ('sorryAx used directly', 'def x : Nat := sorryAx Nat false\n', ['sorryAx']),
        ('dead sorry after #exit', '#exit\ntheorem t : False := by sorry\n', ['sorry']),
        ('sorry in a line comment', 'theorem t : True := trivial -- no sorry here\n', []),
        ('sorry in a doc comment', '/-- not a sorry, nor admit -/\ntheorem t : True := trivial\n', []),
        ('sorry in nested block comments', '/- a /- sorry -/ still a comment: admit -/\ndef y := 1\n', []),
        ('code after nested block comments', '/- a /- b -/ c -/ theorem t : False := sorry\n', ['sorry']),
        ('sorry in a string', 'def s : String := "sorry, admit"\n', []),
        ('escaped quote in a string', 'def s : String := "a \\" sorry" ++ (sorry : String)\n', ['sorry']),
        ('comment opener in a string', 'def s : String := "/-"\ntheorem t : False := sorry\n', ['sorry']),
        ('raw string', 'def s : String := r#"say "sorry" "#\ndef u : Nat := sorry\n', ['sorry']),
        ('character literal of a quote', "def c : Char := '\"'\ntheorem t : False := sorry\n", ['sorry']),
        ('identifiers containing the words', "theorem sorryFree (h_admit : True) : True := h_admit\n"
                                             "def x' := Foo.sorry_lemma\ndef admitted := 1\n", []),
        ('primed identifiers are not char literals', "theorem t (h' : True) (h'' : True) : False := sorry\n",
         ['sorry']),
        ('guillemet identifier', 'def «sorry» := 1\n', []),
        # review csd-b10-review1 S4: quoted names are unquoted
        ('quoted sorryAx', 'theorem t1 : 1 = 2 := «sorryAx» _ false\n', ['«sorryAx']),
        ('qualified quoted sorryAx', 'theorem t : False := Lean.«sorryAx» False false\n', ['«Lean.sorryAx']),
        ('quoted prefix, plain sorryAx', 'theorem t : False := «Lean».sorryAx False false\n', ['Lean.sorryAx']),
        ('quoted admit is an identifier', 'def x := Foo.«admit»\n', []),
        ('line and column', 'def a := 1\n  def b : Nat := sorry\n', ['sorry@2:18']),
        # evasions found in review
        ('dotted name ending in sorryAx', 'theorem t : False := _root_.sorryAx False false\n', ['_root_.sorryAx']),
        ('qualified sorryAx', 'theorem t : False := Lean.sorryAx False\n', ['Lean.sorryAx']),
        ('sorry in an s! interpolation hole', 'def s : String := s!"a {(sorry : String)} b"\n', ['sorry']),
        ('sorry in an m! hole, nested braces', 'def f := m!"x {({ a := sorry } : S)}"\n', ['sorry']),
        ('sorry in a throwError hole', 'def f : MetaM Unit := throwError "bad {(sorry : Nat)}"\n', ['sorry']),
        ('text after an interpolated string is code', 'def s := s!"{1}" ++ sorry\n', ['sorry']),
        ('braces in a plain string are text', 'def s : String := "{sorry}"\n', []),
        ('the tactic stop after by', 'theorem t : False := by stop\n  exact h\n', ['stop']),
        ('the tactic stop alone on its line', 'theorem t : 1 = 1 := by\n  skip\n  stop\n  rfl\n', ['stop']),
        ('the tactic stop after a bullet and after ;', 'example : True := by\n  · stop\n  skip; stop\n',
         ['stop', 'stop']),
        ('stop as an ordinary identifier', 'def runUntil (stop : Nat → Bool) (n : Nat) : Bool := stop n\n'
                                           'theorem x : runUntil (stop := fun _ => true) 0 = true := rfl\n', []),
    ]
    ok = True
    for label, text, want in cases:
        got = bad_tokens(text)
        if want and '@' in want[0]:
            good = ['%s@%d:%d' % (t, ln, col) for ln, col, t in got] == want
        else:
            good = [t for _, _, t in got] == want
        print(('nosorry self-test ok: ' if good else 'NOSORRY SELF-TEST FAILED: ') + label +
              ('' if good else ' (got %s, want %s)' % (got, want)))
        ok = ok and good
    # end to end: a planted file fails, a good one passes
    with tempfile.TemporaryDirectory() as tmp:
        bad_f, good_f = os.path.join(tmp, 'Bad.lean'), os.path.join(tmp, 'Good.lean')
        with open(bad_f, 'w') as o:
            o.write('theorem t : False := by\n  sorry\n')
        with open(good_f, 'w') as o:
            o.write('-- sorry\ntheorem t : True := trivial\n')
        r1, r2 = check([bad_f]), check([good_f])
        good = len(r1) == 1 and r1[0][1:] == (2, 3, 'sorry') and r2 == []
        print(('nosorry self-test ok: ' if good else 'NOSORRY SELF-TEST FAILED: ') +
              'a planted file fails, a good file passes')
        ok = ok and good
    good = len(default_files()) > 0
    print(('nosorry self-test ok: ' if good else 'NOSORRY SELF-TEST FAILED: ') + 'the default file set is not empty')
    ok = ok and good
    print('nosorry self-test: %s' % ('PASS' if ok else 'FAIL'))
    return ok


def main(argv):
    if argv == ['--self-test']:
        return 0 if self_test() else 1
    if any(a.startswith('-') for a in argv):
        sys.exit(__doc__)
    files = [os.path.abspath(a) for a in argv] or default_files()
    bad = check(files)
    for f, ln, col, tok in bad:
        print('NOSORRY FAIL %s:%d:%d `%s`' % (rel(f), ln, col, tok))
    print('nosorry: %d files, %d forbidden tokens' % (len(files), len(bad)))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
