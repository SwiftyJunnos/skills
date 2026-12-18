# muta-assist: mutation testing of a translation

muta-assist tests whether a program translated from a source language into
the Lean model behaves as the reference compiler says it should, not only
for the programs in the conformance corpus but for mutant programs made
from them.

`langmutate.py` does the opposite experiment: it mutates
the semantics, the library models or a frontend, and asks the corpus to
kill each mutant. muta-assist leaves the system under test alone and mutates
its input, the seed programs.

## Design guarantees

muta-assist never calls a language model, and never uses the network. Running
it spends only local computation: the machine it runs on, for as long as it
runs, and nothing else. An engineer may run it as often as they like, on a
laptop or on a central system they already pay for, and the cost is the
machine time they can see. There is no token consumption, no code leaves
the machine, no model version to drift, and it works offline.

The only programs muta-assist runs are the pinned reference compiler, the
language's differential driver (`tools/langdriver.py`), the programs it is
given, and the Lean
interpreter those drivers invoke. That list is enforced by a test in
`tools/muta_assist_test.py`, which refuses imports of network or model
libraries in the tool, so the guarantee cannot be broken accidentally.

Agents and language models have a place in muta-assist's life, but it is at
authoring time, never at run time: they may help design a new mutation
operator, which then lands as reviewed code, with seed programs and kill
evidence, and runs token free for ever after. How that authoring work is
done, for a new feature or a new language, is `tools/MUTA_ASSIST_OPERATORS.md`.

## How a campaign works

1. A seed program is a program whose translation already agrees with the
   reference compiler. A seed that does not agree unmutated is dropped:
   its mutant programs would carry no information.
2. A mutant program is a seed program changed at one mutation point by
   one mutation operator. With `--order` above 1, one mutant program
   combines several non-overlapping points.
3. Every mutant program runs through the language's differential driver.
   The reference outcome and the Lean outcome must agree, as they must
   for any conformance program.
4. Every mutant program is triaged. A row whose class begins
   `candidate-` needs a human: the two outcomes diverge, the Lean side is
   stuck, the frontend crashed, a value sits outside the range of its
   kind, or undefined behaviour was missed. Other rows record agreement,
   rejection by the frontend (the mutant is outside the modelled slice
   and carries no information), an invalid mutant, or an undecided run.

Mutation is targeted testing, not a proof, and a campaign with no
candidates is not a correctness argument. It is evidence about the
seed programs' neighbourhood, at the operators tried.

## Mutation operators

| Operator | Change |
|---|---|
| `basic` | one binary, overloaded or unary operator, integer or Boolean literal, or conditional |
| `edge` | an integer literal replaced by a boundary value for its kind |
| `types` | a fixed width integer type replaced by another (C and C++ only) |
| `ctypes` | a builtin scalar type replaced by another (C and C++ only) |
| `equiv` | a meaning preserving rewrite: expand a compound assignment, negate a comparison twice, invert a conditional or an if |
| `swap` | the operands of a non-commutative operator swapped |
| `delete` | an expression statement deleted |

The `equiv` operators are the metamorphic operators. Their metamorphic
relation is that neither outcome may change: the reference outcome for
the mutant must equal its outcome for the seed, and the Lean outcome
must do the same, on the executions actually run (the seed's baked-in
input and cases; differential testing shows equivalence on those
executions, never for all inputs). muta-assist checks this against the
seed's recorded baseline outcome. A mutant whose outcomes change under
an `equiv` rewrite, on both sides alike, is not called an equivalent
mutant and is not a divergence: it is a
`candidate-metamorphic-violation`, meaning the rewrite's claimed
relation failed in that context, for a human to attribute. One whose
outcome cannot be checked is `candidate-metamorphic-unverified`, never
an agreement.

A mutant need not be equivalent to its seed, and most are not: a mutant
whose outcome changes on both sides in the same way agrees, and has
shown that the model registers that change as the reference does.

## Supported languages and tools

C, C++ and Python, on Linux x86-64. The reference tools and versions are
the ones each language pins: read `lean-toolchain` at the repository root
and `Languages/<L>/oracle.toml`, rather than copying numbers from here.
Set compiler locations with the documented environment for the language,
for example `LEANSEM_CPP`, `LEANSEM_C` or `LEANSEM_PYTHON` where the
oracle supports it.

Hack is not supported: no publicly obtainable Hack toolchain is pinned
and conformance tested for mutation testing here, and `--lang Hack`
reports that and exits. It never reports a successful empty campaign.

## Running a campaign

Preflight first. It checks the platform, the required assets, the seed
programs, a writable output directory, and the pinned compiler identity:

```
python3 tools/muta_assist.py --lang Cpp --out muta-assist-out-cpp --preflight \
  Languages/Cpp/Conformance/handwritten/ints.cpp
```

Then a small campaign, with one job:

```
python3 tools/muta_assist.py --lang Cpp --out muta-assist-out-cpp --jobs 1 \
  --ops basic --sample 10 \
  Languages/Cpp/Conformance/handwritten/ints.cpp

python3 tools/muta_assist.py --lang C --out muta-assist-out-c --jobs 1 \
  --ops basic --sample 10 \
  Languages/C/Conformance/handwritten/ints.c

python3 tools/muta_assist.py --lang Python --out muta-assist-out-python --jobs 1 \
  --ops basic --sample 10 \
  Languages/Python/Conformance/handwritten/ints.py
```

Mutant generation is deterministic: for the same seed programs at the
same paths, the same arguments and the same `--seed` (default 1) produce
byte identical mutant programs and identifiers. Changing `--seed`
changes which mutants are sampled where sampling applies (`--sample`,
`--edge-k`, `types`, `ctypes`, and higher order combinations); the
exhaustive `basic` operators without `--sample` produce every point, so
a new seed adds nothing there. `--generate-only` writes the mutant
programs and `mutants.jsonl` for inspecting what a campaign would do,
without running a differential driver, an oracle execution or Lean, and
without the compiler and oracle parts of preflight; for C and C++ it
still invokes clang once to read each seed's tree, since the mutation
points come from that tree.

Results land in `results.jsonl` in the output directory, one row per
mutant program, with the mutant programs under `progs/`. Use a fresh
output directory after changing the semantics, a frontend, a tool or a
toolchain: a resumed run skips mutant programs already recorded there,
by identifier.

## Safety, memory and time

muta-assist compiles and executes the programs it is given, and runs their
translations in the Lean interpreter. Timeouts and resource limits are
not a security sandbox. Give it only programs you trust, and run it
without credentials or access to sensitive files.

Memory grows with `--jobs`. Each Lean run may take several gigabytes, so
the default is one job. Raise it only on a machine with the memory for
it, and expect a campaign's output, one mutant program per point tried,
to grow with the seed programs and operators selected.

Setup failure, no agreeing seed, and driver failure are reported as JSON
and exit 2. They are never reported as a successful campaign with zero
candidates.
