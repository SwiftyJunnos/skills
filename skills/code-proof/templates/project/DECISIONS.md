# DECISIONS

Matters awaiting a decision from the human belong here. An entry left open restricts only the obligations or steps it explicitly mentions, while all remaining work continues. `scripts/status.py` extracts open entries into STATUS.md.

Create one entry for each decision and append newer ones at the bottom. The heading syntax that the parser expects is `## D<n> [open] <question>`. Switch `[open]` over to `[ruled]` only once the human has responded; then log the genuine ruling in NOTES.md and add a `[decision]` event to LOG.md. Neither agent review nor a recommendation qualifies as an owner ruling.

Each entry supplies:
- **Blocks:** obligations or steps affected;
- **Why now:** the proof goal, check, or scope choice demanding an answer, backed by evidence;
- **Options:** what follows from each path, with the favoured path identified;
- **Provisional:** interim work that can be reversed, leaving human-owned properties, pins, abstraction meaning, and policy untouched; or "none: blocked";
- **Ruling:** date, the human's actual answer, and where that decision came from.

<!--
## D1 [open] May Registry.lookup yield no entries at all?
- **Blocks:** function resolve, pinned at_most_once
- **Why now:** Proofs/Lookup.lean:41 requires `entries ≠ []`, yet the present contract allows `[]`
- **Options:** (a, recommended) keep [] and demonstrate resolve yields .none; (b) adopt a stricter contract only when supported by evidence plus a human trust review
- **Provisional:** prove resolve cases that do not depend on this; a conditional lemma does not count as the approved claim
- **Ruling:**
-->
