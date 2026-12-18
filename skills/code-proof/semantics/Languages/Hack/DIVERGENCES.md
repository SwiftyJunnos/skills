# Hack divergences

One entry per divergence found by any corpus: program, both outputs, cause, fix.
Newest last. None open: every handwritten case agrees with HHVM 6.79.0-dev
(interpreter).

Found while writing the corpus (not semantic divergences):

- `handwritten/bounds.hack`: hhvm `FATAL Fatal error: Call to
  undefined function chain_function_number_00_abcdef()`, lean `STUCK unknown
  function ...`. The case line named a function the program did not declare
  (a typo in the generator script). Both sides failed loudly; the case lines
  were fixed. The harness reports any HHVM fatal error as `FATAL`, which never
  agrees with an interpreter outcome.

Frontend failures found by review (not semantic divergences, no wrong value):

- A 30 051-byte program, a `//` comment of 10 000 `]` then an expression of
  10 000 nested parentheses: the raw bracket count went to -10 000 in the
  comment and back to 0, so the 200-bracket guard passed; hh_parse then ran
  its quadratic path to the timeout. Frontend: exit 1, `subprocess.TimeoutExpired`
  traceback (verdict `error`), HHVM: not reached. Cause: the guard counted
  comment and string brackets and let the depth go negative. Fix: a lexer that
  skips comments and single-quoted strings, matches brackets on a stack
  (`unbalanced brackets`), rejects double-quoted/backtick/heredoc text
  (`reject/hidden_comment_nesting.hack`, `hidden_string_nesting`,
  `unbalanced_closer`, `mismatched_bracket`, `double_quoted_string`,
  `heredoc_string`, `backtick`; `handwritten/lexical.hack` agrees). Now
  `REJECT nesting deeper than 200 brackets` in 0.1 s.
- hh_parse exiting nonzero (injected at the subprocess boundary) or timing out,
  hhvm -l or hh_server without a verdict: exit 1 with a `ToolchainError` /
  `TimeoutExpired` traceback, the same exit as a wrong pin. Fix:
  `hacktool.ToolFailure`, exit 3 `REJECT <tool> failed: <reason>`; a wrong pin
  stays exit 1 `ERROR toolchain not the pin`; `features_test.py` checks all.
- `<?` anywhere in the file rejected it (`check_raw`'s `if "<?" in text`), so
  `// a <? comment` and `'a <? b'` in a string were refused while HHVM lints
  both clean (unexpected-reject, now agree). The README excludes only "a `<?hh` header".
  Cause: the check ran over the whole source instead of at token positions.
  Fix: detect the tag in `check_brackets`' own lexer pass (which already skips
  `//`, `/* */`, `'...'` and the `#!` line): `<?` and a letter with no
  unmatched bracket open (`<?hh`, `<?php`: HHVM treats the `<` before a
  generic's `?` as markup, e.g. `$a<?hh` fails `hhvm -l`, while `vec<?int>`
  lints clean), or `<?` and `=`, `?`, or EOF (`<?=`, `<?` at EOF) rejects with
  the same reason; everything else (`handwritten/lexical.hack`'s `open_tag_ok`)
  passes. A real header still rejects (`reject/hh_header.hack`), and a tag
  after code too (`reject/markup_mid_file.hack`); the substring mutant
  (`Conformance/mutants.py`, `open-tag-substring`) is killed by `open_tag_ok`.

Found by testing:

- User functions named like HHVM builtins: `function is_array(int $x): int
  { return $x + 1; }` called from `f`, case `f [1]`: hhvm `FATAL Fatal error:
  Cannot redeclare is_array()`, lean `OK 2`; the same for 188 such names
  (`_`, `call_user_func`, `dom_*`, ...). Cause: hh_server accepts them (its
  HHIs do not declare these builtins) and the frontend only checked
  duplicates within the program. Loud (a FATAL never agrees), no wrong value.
  Fix: the frontend reads the pinned HHVM's builtin list by program
  (`hacktool.builtins`) and rejects any function of such a name up to case
  (`reject/builtin_name*.hack`; `handwritten/near_builtins.hack` agrees).
- Work beyond the fuel's reach: three nested loops of 400 (hhvm
  `OK 64000000`) and a 25-level tree of calls (each level calls the next twice; hhvm `OK 419430400`): Lean ran past the driver's
  300 s (`error: lean-timeout`). Cause: the fuel bounded only the recursion
  depth (each loop iteration and each call nest one level), so the work grew
  as its product. Fix: a step budget in the interpreter's state
  (`Hack.run P fuel steps`, README "Work"); both now end `FUEL` in about 4 s.

FUEL (documented, not a semantic divergence): a run whose work exceeds the
interpreter's budget (README, "Work") is `FUEL`, dropped only against an
oracle `TIMEOUT`; when HHVM finishes within its 20 s, the driver reports
`diverge`. Loud (`FUEL` never agrees), no wrong value: the interpreter
declines the run. Examples: the three nested loops of 400 (hhvm
`OK 64000000`), the 25-level tree of calls, a loop of 99 999 iterations,
20 000 appends to one vec (each `$v[] =` copies the list, so the work is
quadratic; it agreed before the budget and is `FUEL` now).

RESOURCE against an exception (documented, loud, unchanged by this fix):
`$v` doubled 25 times (2^25 elements) then
`throw new Exception` when `C\count($v) > 0`, case `f [25]`: hhvm
`EXC Exception`, lean `RESOURCE`. The interpreter stops at a vec beyond
2^24 elements (README, "vec size"), which HHVM's 16 GiB memory limit
allows; `RESOURCE` is dropped only against a value or a fatal error, so
here it is a divergence. Fix if bigger vecs are needed: raise
`seqLimit` together with a measured HHVM memory bound.

Gap (not a divergence): the pinned HHVM, parser and typechecker builds have no
public download, so the oracle does not run in CI; `ci/check.sh Hack` runs where
a matching HHVM is installed (README, "Gaps").
