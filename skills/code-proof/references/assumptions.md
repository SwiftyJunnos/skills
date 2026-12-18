# Prove under assumptions, then enforce them

## Trust minimisation

Never deploy an unenforced assumption as a shortcut around translation. Favour the routes below; the narrow owner-approved temporary concurrency premise sits apart as a separate exception:

1. **Proof with full context:** widen the proof surface. Translate the callee rather than drafting a contract for it, and fix the frontend wherever it blocks translation.
2. **A sound over-approximation** covers possible return values, effects, faults and callbacks, alongside the properties it remains safe for. Havocing the return value alone suffices only when an unchanged-state frame is justified by translation, checked purity or an explicit approved premise; otherwise cover the possible state changes too.
3. **An enforced assumption:** enforced by a checker, a config checker, or a code change, as below.

Each abstraction adds a trust burden that a reviewer must carry. Ideally, deploy a precise model, tested against the real system, with the abstraction proved refined by it, so it demands no trust. Accept a trusted abstraction with manual review only where the precise route is unjustified (testing it is expensive or unreliable); decide case by case and record why. For large dependencies, see `environment-models.md`.

- **Gaps that more translation or a frontend fix can close are not decisions.** Resolve them immediately, without asking. Do not propose an interim contract merely to unblock a rebase or a pin.
- **Every subagent brief includes this policy.** Agents must not introduce environment contracts or workarounds where translating the callee is possible, without flagging that choice as a decision.
- Walk through each remaining genuine assumption with the human individually, not as a bulk list of approvals.
- Retroactive application also counts: audit earlier abstractions against the policy.
- **A modular contract between translated units is not an assumption.** Breaking a proof into per-unit contracts (`proofs.md`, "Modular contracts") creates provable obligations, tracked as `[[prop]]` entries; preference (1) above describes precisely how to discharge them. Do not let a tidy interface seduce you away from translation: a contract for a callee you could translate counts as finished work only after it is proved, and an interim stated-but-unproved contract buys parallelism while proving, never a result. Keep contracts minimal and demand-driven — only what clients and the property need — so the obligations created are the cheapest ones that suffice.
- **Temporary concurrency premise, not enforcement.** When the semantics still cannot express concurrent behaviour of a shared object, clients may proceed under a narrow, owner-approved guarantee (`concurrency.md`, part 3). That premise stays explicitly **unproved**, not a class (3) enforced assumption. Record the boundary, required guarantee, approval evidence and missing semantics in `TRUST.md` and the report. In Cert it also belongs in the approved pinned statement. Approval does not establish that the concurrent implementation provides it. Never let this exception replace translation of a callee where translation is available.

## Enforce what the proof assumes

For code that is safe only under a condition it never states — an input bound, a lock discipline, a usage shape — follow:

1. Prove the property assuming the condition.
2. **Enforce the condition mechanically.** A future version violating it must fail the build, not silently invalidate the proof.

- Checkers establish syntactic facts, while semantic side conditions belong in Lean proofs. The correspondence between checker and source stays reviewed trust: a checker bug can invalidate a source-level claim even if its conditional Lean theorem checks.
- Accept false positives. Reject false negatives.
- Exercise every checker against mutants of the real code.
- An abstraction lacking conservative enforcement is a **STOP**.
- **Not a reason to refactor:** a semantics gap (pointers, exceptions or floats) calls for extension instead. A difficult yet reasonable code boundary may justify a documented proof-engineering/refactoring proposal without a counterexample; keep that proposal distinct from a confirmed defect, and leave the original code unedited without authorization.
- An as-yet unenforced assumption carries its reason in `TRUST.md`: a fix in progress, or a finding awaiting the code owners' triage (`findings-and-trust.md`). Once the fix lands, prove without the assumption.

## Flags and settings: hypothesis or finding?

Classify every flag before proposing a hypothesis or a finding:

- **Operating-mode flags, and kill switches of other mechanisms:** a safety property must hold for every value. Never turn one into a hypothesis. A proof failing under some value is a finding.
- **The flag that enables the very protection being proved:** "the property holds when the protection is on" is the intent. Retain it as an explicit hypothesis (`FlagOn`); compose the top-level property with "flags configured correctly", enforced by a config checker.

## Servers: safe for every input at the boundary

Prove a server safe in isolation, regardless of its clients, which remain unchecked:

- **At the RPC boundary,** server safety (no crash, no undefined behaviour or stuck state, no harm to other tenants) must hold for every input. Any precondition there requires a runtime check at entry; violation crashing a shared server is a finding.
- **Inside the server,** state preconditions and discharge those from checked callers or a config checker.
- **Correctness affecting only the violating caller** may be a documented contract, proved later against client code.

## Over-abstraction

Over-abstracting features the property does not need is allowed (for example, havoc the captures of callbacks the environment runs), provided the abstraction is sound for that property and documented in `TRUST.md` and `FEATURES.md` with the properties it is safe for.

- Replay a counterexample depending on an over-abstraction on the real code before reporting it, or make the model more precise. Never report spurious counterexamples as bugs.
- **Omitting** behaviour, as opposed to over-approximating it, risks missed bugs. Record deferred features on the `NOTES.md` TODO, noting why deferral is safe for each property, and prioritize them when the effort is moderate (destructors, for example, before properties that run them).

## Configs and settings

A representative case: a function overflows on configs whose capacity or limits reach the integer type's maximum. The theorem then carries a bounding premise on the config (`QueueOk`: a maximum capacity, every limit well below the type's maximum, the fields the arithmetic divides by set and non-zero). Then:

1. **Check the premise against reality.** Verify it, read-only, against the configs production uses. For any config outside it, find out whether it can reach the function: validators or other code paths may refuse it first.
2. **State the property over the inputs the code admits.** Record the violation as a kernel-checked theorem (a concrete config on which the translated function hits undefined behaviour), and report it as a latent defect, not a demand.
3. **Enforce.**
   - Existing: whatever currently refuses the bad configs (validators, guards before the call).
   - New: a config checker rejecting any config violating the premise, tested against the Lean definition (decidable on a concrete config).
   - Bounds on related settings: divisors positive, products within the integer type.

Premises like "no valid config violates this" can be false: verify them against real data before relying on them.

## Concurrency

Lock patterns, coroutines and the shared-state classifier live in `concurrency.md`. They follow the same rule: prove in isolation, enforce the shape mechanically. The sole departure is an assumed guarantee at a shared-object boundary while no concurrency semantics exists to prove it with (`concurrency.md`, part 3; the standing exception under "Trust minimisation" above).

A flow pattern (a checker the project writes; none is shipped) certifies, when a decision happens in code outside the subset, that the decision's result is bound exactly once and never written, and that it alone is passed to the effect. Under that, the effect's inputs are elements of the proved result.
