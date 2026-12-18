# TRUST

Human reviewers examine statements, what they mean, and the trusted base, while the kernel validates proof terms. Document every relevant item together with its supporting evidence. An empty or unrecognised status counts as `unknown`. The accepted statuses are `unreviewed`, `agent-reviewed`, `reviewed`, `enforced`, `proved`, `unknown`. A `reviewed` entry demands the human reviewer's name, date, and the evidence examined; approval from an agent or coordinator does not substitute for human review. An `enforced` entry must identify a mechanism that has actually been implemented and checked, along with its real domain; samples alone, or a checker merely proposed, cannot establish universal enforcement. Label models of translatable dependencies as temporary and capture the follow-up work needed to replace them.

| Item | Where it lives | What a reviewer checks | Evidence besides review | Status |
|---|---|---|---|---|
| Pinned statements | pinned/Pinned/Challenge.lean, reached definitions/fingerprint | correspondence with the property and domain the owner approved | comparator replay, pinned nonvacuity witnesses, safety companions | unreviewed |
| Semantics rules used | semantics repo @ rev | proof-reached rules, faults and effects included | conformance, mutation, measured coverage | unreviewed |
| Used-subset check (C, other non-C++) | check.sh used-subset step | language coverage in scope, remaining gaps, and any manual audit performed | report N/A/pending when the measurement tool does not cover this language | unreviewed |
| Library models | semantics Lib/ + Overlay/ | correspondence with source, state and effect frame, temporary classification | paired native tests and model proofs, together with their limits | unreviewed |
| Frontend and parser | Languages/<Lang>/Frontend/, parser/version | fail-closed classification, operand evaluation order, conversions and effects | rejection corpus, lockfile, end-to-end comparisons | unreviewed |
| Trusted suite | corpora/manifest.toml | selection approved by a human at the implementation pin | chosen tests and real outcome counts | unreviewed |
| Reference implementation pin | oracle/oracle.overlay.toml | toolchain used in production, target, flags, and mode | compilation database or build-system record | unreviewed |
| Environment contracts | overlay.json, Overlay/ | every relevant outcome and effect, with support for each retained fact and frame | implementation, model, or checker evidence; weakening signals necessity rather than truth | unreviewed |
| Checkers / enforced conditions | checkers, validators | whether the condition is enforced, its domain, and limits on false negatives | negative tests and mutants; keep samples distinct from enforcement | unreviewed |
| Lock and coroutine models | patterns + semantics fragment | atomicity, ownership, interference, and API assumptions | model proofs alongside applicable executor tests | unreviewed |
| Named contracts | NOTES.md, Overlay/ | necessity, support from the source, and approval by a human | counterexamples or implementation evidence; log items still unsettled | unreviewed |
| Input enforcement | validators, hard blockers | rejection of every out-of-domain input along the claimed paths | enforcement checks; authorized live-data samples are supplemental | unreviewed |

A theorem remains conditional on any rows that remain unsettled. Present settled, unsettled, and unproved statements as separate categories; counts of rows, modules, or builds do not amount to end-to-end service coverage.
