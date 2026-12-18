# What `<l>2lhl` accepts

The frontend policy (`AGENTS.md`, policy 1, "Fail-closed"): every construct is
either **rejected** with a reason or **modelled correctly**, where correct means
agreement with the pinned oracle (`../oracle.toml`) on every conformance program.
This table classifies every node kind of the language's AST (TODO: which AST: the
compiler's own, at the pinned version). The features test (TODO:
`tools/<l>features_test.py`) checks it against the AST's own list of kinds and
against the frontend's table, and every `Conformance/reject/` program against its
`expect-reject:` reason.

Verdicts:

- **modelled**: translated; its meaning is the Lean semantics' (`../Semantics/`).
- **structural**: no semantic content.
- **pattern**: admitted only in the form stated; any other form is rejected.
- **rejected**: refused, with the reason.

Evidence: **HW** `Conformance/handwritten/<name>`, **R** `Conformance/reject/<name>`,
**TS** the trusted suite, **G** the generated corpus, **M** mutants killed.

Everything starts rejected (`AGENTS.md`, "Adding a language").

| Node kind | Verdict | Reason / evidence |
|---|---|---|
| `TODO` | rejected | not yet modelled |
