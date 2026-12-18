# Adding mutation operators, and adding languages

muta-assist's deployed tool never calls a language model and never uses the
network (`tools/MUTA_ASSIST.md`, Design guarantees). All of the creativity
in muta-assist lives here, at authoring time, where a human, or a language
model helping a human under review, designs a mutation operator once.
From then on it is ordinary code and runs token free for ever.

## When a feature needs a new operator

A new language feature in an existing language does not automatically
need one. Run the coverage auditor over the seed programs that exercise
the feature:

```
python3 tools/muta_assist_audit.py --lang Cpp path/to/seed.cpp
```

If every node kind the feature uses is already covered, the existing
generic operators (operator replacement, literals, swaps, deletions,
boundary values) are already mutating around it, and there is nothing to
add. If the auditor names uncovered kinds, work through this checklist:

1. Is it structural? Declarations, references and casts that only hold a
   program together belong in the auditor's structural set, with a note
   saying why, not in an operator.
2. Does a generic tree template cover it? Most new constructs still
   contain ordinary binary operations, literals and conditionals inside
   them. Mutating those is often the right testing, and needs no new
   operator.
3. Does it need semantic knowledge? Equivalence preserving rewrites,
   construct specific boundary values, and type substitutions for a new
   type family need someone, or some model, to understand what the
   construct means. That design work happens here, once.
4. Land it as code: the operator in `tools/muta_assist.py` or
   `tools/muta_assist_operators.py`, unit tests on hand built trees,
   seed programs that exercise it, and evidence that the corpus kills
   the mutants it should, following the repository's evidence per
   construct rule. Never land it as a prompt, a runtime model call, or
   a configuration an end user must supply.
5. Re-run the auditor and a campaign. The kind should move to covered,
   and the campaign summary should show the new mutants agreeing, or
   producing candidates a human has triaged.

## When a whole language is new

The language itself is the real work, and it is not muta-assist's: a
frontend translating it to the Lean model, a pinned reference
implementation in `Languages/<L>/oracle.toml`, and the driver plug-in
(`Languages/<L>/Conformance/oracle/hooks.py`) so `tools/langdriver.py`
can run both sides. Until those exist, there is nothing to mutate with.

With them in place, the muta-assist language pack is small and declarative:

1. The file extension and the entry in muta-assist's language table.
2. A mutation point generator for the language's tree: which node kinds
   are binary operations, conditionals, calls, literals and statements,
   and what the operator families are. Languages sharing a compiler tree
   share this code, as C and C++ share clang's; a language with its own
   parser gets its own, as Python does.
3. The type and boundary tables for that language, or a pointer to where
   the language's own classification files already keep them.
4. Confirmation that the driver's verdicts map onto the triage classes
   (`agree`, `candidate-*`, `outside-slice`, `undecided`, and friends),
   with tests for any verdict that does not.
5. The auditor run over the language's corpus, and the checklist above
   for whatever it names.

Every language has sequencing, conditionals, iteration, calls, operators
and literals, so step 2 starts from the generic templates rather than
from nothing. What it cannot start from is the language's semantics:
its numeric rules, its optional or null behaviour, its collections, and
where undefined behaviour lives are per construct work, added as the
language slice grows, exactly as a new feature is handled above.

## What never to add

No runtime language model call, in any mode, behind any flag. No
operator that needs a network service, a user's credentials, or a
prompt. If an idea cannot be expressed as deterministic code over the
program's tree plus the language's own pinned tables, it belongs in a
research prototype, not in the deployed tool engineers run at will.
