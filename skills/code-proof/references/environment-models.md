# The environment below the code

Translated code crosses back out of the translated world through calls to other services, libraries without source, the operating system, and through flags and configuration. Deciding how each such call is represented inside the proof is itself a trust decision.

## Translate first

Adding an environment entry for a callee that is actually translatable creates a trust obligation that later requires review. Work through the following questions in sequence before adding one (`assumptions.md`, "Trust minimisation"):

1. **Can it be translated?** If so, translate it, even when doing so means enlarging the frontend. Replacing a callee with its translation eliminates the entry altogether.
2. **Can it be soundly over-approximated?** Cover every possible result, fault, and relevant state/effect transition. Return-value-only nondeterminism is sound only when evidence shows the operation preserves relevant state and omits no observable effect; then document that frame and its domain. Otherwise model nondeterministic effects too (`semantics.md`).
3. **Otherwise, is the required condition enforced** through an existing checker or a validated configuration? Neither a proposed checker nor a source fix counts as enforcement until implementation and checking are complete, and fixes to the original source additionally need the user's request.

When none of these applies, the matter belongs to the human for a decision. Translated callees would have discharged a contract such as "this call never returns null," yet left untranslated it can insidiously reinforce every theorem reaching it; the rule exists to block exactly that outcome.

## One explicit model per dependency, not scattered clauses

Certain properties demand more from a dependency than merely "any value": they require that a write later becomes visible, that a lock bars others, or that a queue preserves order. Do not let those requirements accumulate as clauses dispersed through environment entries. Instead produce **one explicit Lean model of the dependency** with its own review, mirroring how a concurrency model is handled:

- **state:** the information the dependency maintains, represented at the granularity the property demands;
- **operations:** every call the code issues, expressed as a transition over that state;
- **outcomes:** all outcomes the genuine dependency may yield, embracing the awkward cases: errors, timeouts where the effect might or might not have taken place, deliveries duplicated or reordered, stale replies, and modifications introduced by other clients;
- **plug-in:** the wiring between the model and translated code for each call, with the concurrency bridge from `concurrency.md` providing interference from other clients occurring between calls.

Environment entries then serve only as plumbing linking code to the model, while the model itself becomes the reviewed artifact. Produce a one-page design plus a review document in plain language that articulates each rule alongside the questions a reviewer ought to ask, and log the human's approval.

**A request handler is not called once.** At system level, a request can be handled zero times, once, or repeatedly because of retries or duplicate delivery, can interleave with other requests, and may have its effects observed by others only when the dependency permits. A system-level property therefore ranges over arbitrary numbers of interleaved handler executions under the dependencies' models.

**Model rules must not silently ignore inputs.** For fields outside the model, either demonstrate that translated callers keep them at supported defaults or model their outcomes and effects soundly. When neither holds, record a gap. Havoc confined to return values is inadequate for a non-default request whenever its omitted fields could alter state, faults, or subsequent observations.

**A dependency's own checks are model rules, not premises.** If the dependency rejects bad inputs, the model should return success solely when the check succeeds, and the proof should obtain that fact from the outcome instead of taking it as given.

## Temporary models

When a dependency has readable source and could, in principle, be translated, its model counts as **temporary**. Label it that way everywhere it is mentioned: `TRUST.md`, `NOTES.md`, and the translation TODO. Add a separate TODO entry for translating and verifying that dependency, and settle the timing with the human, with a sensible moment being once the first version of each top-level proof is complete. Never treat a temporary model as the settled trust base.

Translating the dependency on its own would still leave models behind: its concurrency would continue to require the concurrency pattern, and its environment would continue to require a model.

**What stays a model:** network behavior, hardware behavior, and the guarantees supplied by the operating system. These form the lowest layer of the trust base, are declared in one place, and receive review.

## Coverage gaps

A theorem proven only for objects produced via a single creation route makes no claim about the remaining routes, such as start-up, migration, or a different client. List those omitted routes in the theorem's coverage note. Eliminate the gap either by translating those routes or by introducing evidenced model operations and proving the broader statement; changing the approved domain must go through human review and the pinning process. Resolve a gap affecting an approved production claim ahead of unrelated cleanup.
