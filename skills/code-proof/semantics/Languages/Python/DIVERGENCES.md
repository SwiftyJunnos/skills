# Python divergences

One entry per divergence found by any corpus: program, both outputs, cause, fix.
Newest last. None so far: every handwritten case and every accepted closed
assertion of the trusted suite agreed with CPython 3.12.16 on first run.

Corpus gaps found by mutation testing (not divergences; the semantics was right,
the corpus could not see a wrong rule), each closed by a new program:

- `eq-cross-type` survived: the only `list == tuple` case followed a `+` that raised
  first. Closed by `handwritten/equality.py`.
- `callee-sees-caller-locals` survived: no callee read an unbound local while the
  caller had that slot bound. Closed by `handwritten/frames.py`.
- `fe-slots-params-only` survived: a dropped `+=` target was masked because the
  difftest counted the rejection as a non-failure. Fixed in `tools/pydifftest.py`
  (a program with cases that is rejected is `unexpected-reject`, a failure) and
  `frames.py` `only_aug`.
- `eq-none-zero`, `bool-not-int`, `slice-lo-default-end`: killed once applied
  correctly (a wrong file or an equivalent mutant in the first run;
  `slice-no-clamp-high` is equivalent, since `drop`/`take` clamp, and was replaced).
- `fe-slots-params-only` was only ever killed by the frontend crashing (a
  KeyError, then reported as a rejection: py2lhl mapped internal errors to exit 3).
  Internal errors now exit 1 (an `error`, an infra-error in mutation runs), and the
  mutant is replaced by `fe-aug-wrong-slot` (`+=` writes slot 0), killed by real
  divergences (aliasing.py, control.py, evalorder.py).
- The oracle reported `EXC ValueError` for ints beyond CPython's 4300-digit
  int-to-str limit (its own printer failing inside the call's `try`). The value
  is now rendered outside it, and the oracle runs with `PYTHONINTMAXSTRDIGITS=0`
  (oracle.toml env, its whole environment): `handwritten/bigints.py` (fact(1600),
  10^8192) agrees.
