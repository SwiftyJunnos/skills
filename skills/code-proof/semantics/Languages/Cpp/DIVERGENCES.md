# Cpp divergences

Every disagreement between the Lean semantics (with the frontend) and the pinned
clang++ found so far: program, both outcomes, cause, fix. No closed divergences
have been observed on the conformance corpus; the open items below are by design
and are surfaced loudly by the driver rather than dropped.

## Open

### 1. Long loops exceed the harness fuel (loud, never dropped)

- Program: `int f(int n) { for (int i = 0; i < n; i++) {} return 7; }`
  with `n >= 1 000 000`.
- Outcomes: clang++ `OK 7` (all three builds); Lean `FUEL`.
- Cause: the interpreter is structurally recursive on fuel and each loop
  iteration nests one level; the harness passes `hooks.FUEL` = 1 000 000.
- Fix: none in the semantics (a fixed fuel is how every language's harness runs
  the kernel-evaluable interpreter). The driver reports the divergence
  (`hooks.undecided` drops `FUEL` only against an oracle `TIMEOUT`), `README.md`
  states the limit, and the conformance corpus stays below it.

### 2. Side-effect-free infinite loops under `-O2` (loud, never dropped)

- Program: `int f() { while (true) {} return 1; }` (an infinite loop with no
  observable side effects, UB under C++20 `[intro.progress]`).
- Outcomes: clang++ `MODES O0=TIMEOUT|O2=OK 1|san=TIMEOUT` (the optimizer may
  assume forward progress and delete the loop); Lean `FUEL`.
- Cause: C++20 `[intro.progress]` makes a non-terminating loop without side
  effects undefined behaviour that UBSan does not instrument; the semantics runs
  until fuel is exhausted (`FUEL`).
- Fix: none in the semantics. The oracle reports `MODES` (a divergence, never a
  silent agreement), and the conformance corpus does not include such loops.
