# Template for a new language

Not a language: `ci/check.sh` skips `Languages/_*`. Copy this directory to
`Languages/<Lang>/` and fill in every `TODO`; `tools/README.md`, "Adding a
language", lists the files to create and the interface the drivers call.
`Languages/C/` is a worked example on the same shared drivers (`oracle/hooks.py`,
`features_test.py`, `mutants.py`; no generator or trusted suite).

| Part | Content |
|---|---|
| `Semantics/` | values, syntax and the interpreter (executable, structurally recursive on fuel) |
| `Proofs/` | what projects need to reason about translated programs |
| `Tests/` | unit tests of the interpreter (at least one `decide +kernel` evaluation) |
| `Frontend/` | `<l>2lhl` (CLI `--src P --module T`; exit 0 a translation, 3 a rejection) and `FEATURES.md` |
| `Conformance/` | required: `oracle/hooks.py`, `handwritten/`, `reject/`; optional (delete until written; `lang_gates` skips each with a named step): `features_test.py`, `generators/gen.py`, `mutants.py`, `suite.py` |
| `oracle.toml` | compiler or interpreter, version, flags, target |
| `DIVERGENCES.md` | every divergence found: program, both outputs, cause, fix |

## Outcomes

TODO: how this language's results map to the outcome format of `tools/README.md`
(`OK <value>`, `EXC <class>`, ...), in particular what `EXC` names for a language
without exception classes (C: `EXC abort` for death by SIGABRT, `EXC ub` for a
sanitizer's report of undefined behaviour).
