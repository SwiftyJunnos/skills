# Concurrency: classify shared state, prove disciplines in isolation

The semantics runs single-threaded, so data races stay invisible to it. In C and C++ a data race is undefined behaviour; other languages still lose the sequential reading every proof relies on. Static race-freedom checking by compilers is rare (in C++, thread-safety analysis covers only annotated capabilities, and sanitizers are dynamic). Concurrency is therefore handled by construction, never by running threads, in two parts:

1. a **shared-state classifier** determines which state another thread could reach;
2. an **approved proof pattern** covers state that really is shared.

Apply both on every new module, every new handler and every rebase.

## 1. The shared-state classifier

An AST check over the compiler's dump of the real source, run in `check.sh`. Neither the skill nor the semantics ships one yet: the project writes it, with the tests below, and offers it upstream. The lock-pattern checker (part 2) follows the same arrangement.

**Default: shared.** Any state that existed before the invocation is shared until the classifier shows otherwise: members reached through `this`, objects behind pointer or reference parameters, globals and statics, anything that escapes. There is **no blanket "race-free inputs" rule**. An argument the classifier cannot show to be local or safe must be annotated or treated as shared.

**What clears an item.** The classifier enforces each rule, and each rule has its model in Lean:

| Rule | Shown by |
|---|---|
| **Confined:** a local, a by-value copy, a parameter that never escapes | tracing the argument up to its callers; the caller list must be complete, via an enforced enumeration (a code index's cross-references with a text cross-check) |
| **Immutable for the call:** no reachable alias or concurrent task can modify the object during the call | whole-object write/alias analysis; a C++ `const` view alone does not suffice, including `mutable` members and constructor escape |
| **Under construction:** access via `this` of a constructor whose class keeps no `this` | the classifier |
| **Fork-join:** shared only with concurrent tasks of a joiner awaited at once, which read it or write their own element | the classifier, plus a fork-join model: every interleaving of the tasks is an execution |
| **Published before dispatch / handed off:** every write precedes the dispatch; afterwards the sender never touches it, or only reads it | the classifier, plus a publication model |
| **Single-winner token:** a unique value taken once under a mutex; members are accessed only in the winner's region | the classifier; a conflict (a winner write against a loser access) is a finding |
| **Lifecycle phases:** written before serving threads start, or at teardown after every executor is joined | the classifier, with the initialisation and teardown callers from the code index |
| **Behind the environment:** reached only via environment calls | the overlay, member by member where possible |
| **Guarded:** accessed only under a proved lock pattern, or via a proxy (part 2) | the lock-pattern checker; the proxy rule |
| **Annotated, per item:** one entry per function and parameter or member, with reason and evidence | the owner's review; a row in `TRUST.md` |

No other rule clears an item. A shared, unguarded, unannotated item fails the check.

**Findings, not just failures:**

- a cast removing read-only-ness on a covered path (C++ `const_cast`);
- a write behind a read-only interface (in C++, a `const` member function writing a `mutable` member): lazily filled caches, statistics counters. These also break the read-only premise of shared-lock sections.

**Refining the classifier.** The classifier should improve over time. When you suspect a false positive, follow these steps:

1. explain the problem and back it with evidence, for example a call chain or a construction site;
2. surface it to the human as a brief entry in your report;
3. suggest improving the classifier instead of adding an annotation when the underlying cause is general.

The human chooses among a refinement, an annotation, and treating it as a genuine shared object. Early on, expect refinements to be common.

**Tests.** Each rule requires unit tests built from synthetic source, covering accepted cases, rejected cases, and a mutant for every rejection reason. Both the core and its tests must avoid project names, allowing the classifier to be moved upstream into the semantics.

**Cost.** A first classifier pass over a sizeable codebase can take hours. Therefore, cache each module's result keyed by the content of all inputs it consumed — sources, the classifier's own code, and the overlay — rather than by revision, checkout path, or the identity of any external service. An instance id from an external service must never enter the key: instead, store that service's replies indexed by query and content, and validate them again against the live service (`working-loop.md`, "Caches").

## 2. The approved pattern for state that really is shared

1. **Establish the unit's property on its own.** The unit may be a shared object, a module, or any larger concurrent unit that can be isolated. Its property is whatever the bridge requires: typically linearisability (Herlihy–Wing) under a lock pattern, although any synchronisation discipline qualifies (locks, thread confinement, publication before dispatch, executor or future hand-off, per-task disjoint writes, atomics).
2. **Apply the bridge theorem as a havoc mechanism.** Between any two calls made by a caller, an arbitrary sequence of the unit's operations may occur, representing over-approximated interference.
3. **Publish the unit behind a proxy interface:** carefully designated environment entries whose contract consists of the unit's proved stable lemmas, rather than a trusted specification.
4. **Restrict clients to the proxy and its lemmas,** never allowing direct access to the underlying object.

Concurrency handling is confined to the interior of the unit. A client treats each call as one atomic step and may rely only on facts that remain valid under interference. Trust extends only to the discipline's model and its atomicity premises, which are recorded in `TRUST.md`.

A synchronization discipline that is new to the project must come with both a standalone proof and its bridge, not merely a classifier rule. Additional variants — such as other guarantees or reduced havoc obtained via ownership or a narrower rely condition — are added only when a proof actually requires them. When the semantics already provides a permission or ownership model (one permission per cell: exclusive, published, lent to the tasks of a fork, atomic; the happens-before edges are the permission transfers), instantiate that model; otherwise, build it within the project and offer it upstream.

### Lock patterns

The example below uses a reader-writer lock, as in C++. A function may access a lock-protected member only if it conforms to a pattern that has been proved linearisable once, in Lean:

| Pattern | Shape |
|---|---|
| P0, read | a single shared acquisition, with all member accesses nested inside its scope |
| P1, write | a single exclusive acquisition, with all accesses nested inside its scope |
| P2, optimistic read with re-check | a shared region containing only `if (!f(lock)) return c;`, then pure code, then an upgradable acquisition and the identical check reusing the same `f` and `c`, then promotion to exclusive and holding it through the end, with no writes to anything captured by `f` in the interim |

- **Lean:** model a single object under the lock's documented specification, including the histories and ordering the client contract requires. Prove the needed bridge under explicit language memory-model and synchronization premises. For C++ code using relaxed atomics, freedom from data races alone does not provide a blanket sequential-consistency guarantee; those operations require their own model or a documented approved boundary premise.
- **Checker** (AST-based, running in the build, not shipped, and written per project), applied to every function touching the member: it tracks which guard is live at each point, forbids any second acquisition, and ensures nothing escapes (no unlocked accessors, no copies of the protected wrapper, and no references that outlive the critical section).

Trusted patterns never apply to ordinary code. Instead, translate such code in full, extending the fail-closed frontend as required.

### Coroutines and async code

Semantics restricted to enforced conditions (worked example: C++ coroutines; async functions in other languages use an analogous approach):

- a checker limits code to a restricted fragment: structured tasks only; each await consumed in place; detached tasks prohibited; custom executors and awaitables prohibited; fan-out permitted only in modelled forms; task-local references must not escape across a suspension;
- the interpreter provides semantics for precisely that fragment: awaiting a translated callee executes it sequentially, and every suspension point permits an environment step drawn from a declared environment specification;
- validation combines differential testing on a deterministic executor driven by scripted environment steps with proof over every interleaving the specification permits.

Record the fragment, its semantics, and the environment specification in `TRUST.md`.

## 3. When no concurrency semantics exists yet: assume at the boundary

Sections 1 and 2 assume a semantics, or a discipline model, exists that can express the concurrent behaviour. That assumption may not hold: the flight semantics for a language may yet lack the required synchronisation modelling, and within the cert lane the coverage of concurrency in `proofcert`'s `Csem` remains incomplete. A missing semantics must neither stall the entire project nor encourage manual reasoning about interleavings across the whole codebase. Instead, isolate the concurrency:

1. **Select the narrowest truthful boundary.** The preferred seam is genuinely shared objects together with their guarding APIs; the fallback is an entire subsystem behind a single API. The boundary should align with a modular contract the proof already requires (`proofs.md`), so the project's concurrent content is exposed through as few statements as possible.
2. **Define only the guarantee clients need.** Spell out the API operations, permitted histories and interference, frame, and the memory-ordering or race-freedom premises clients depend on. Atomicity, sequential consistency, and linearisability do not form a simple strength ladder: linearisability adds real-time ordering on top of a sequential history. Express the guarantee in terms of interface events rather than representation details, and ground each clause in a client obligation.
3. **Obtain approval, then record the assumption.** Proposing the boundary is a **STOP**: the human must confirm the code is intended to provide that guarantee. Persist it as an `[[assumption]]` in `obligations.toml` plus a row in `TRUST.md`, marked **temporary, pending concurrency semantics**, identifying the boundary, the guarantee, and the semantics feature that would discharge it (the memory model, the synchronisation primitives, the thread or task constructs involved). Within the cert lane, the guarantee must also reside inside the approved, pinned statement itself (`cert/CERT.md`); prose alone is insufficient.
4. **Prove everything else relative to that assumption.** Clients reason through the sequential API abstraction while permitting every interference step the contract allows. An atomic call does not guarantee state remains unchanged between calls; rely only on stable facts. Prove the unit's sequential functional contract and its accompanying safety property as far as the semantics permits, and complete unaffected modules. The client result stays conditional: it does not establish that the concurrent implementation supplies the premise.
5. **Do not attempt the missing proof.** Reject ad-hoc interleaving arguments, homemade memory models disguised as lemmas, and quiet strengthening of the assumption when a client proof becomes hard. If a client seems to require more than the approved guarantee, treat that as a finding about the client or a reason to return to the human, never as justification for assuming additional properties.
6. **Report the gaps.** The closing report should enumerate every assumed boundary along with the semantics needed to eliminate it. Lists of this kind drive prioritisation of the absent semantics work (for `proofcert`, its concurrency coverage); a project that completes everything else and delivers a precise list has fulfilled its part. Once the semantics becomes available, remove the assumption by proving the same contract using the pattern from part 2, then delete the corresponding `TRUST.md` row.

An assumed boundary is an intentional, explicit gap in the claim, and reporting must describe it that way: nothing is claimed about concurrent executions beyond the named guarantee. It does not legitimise annotating races away. Anything the classifier (part 1) reports as shared yet unguarded still fails as before; the assumption addresses only the *semantics* of a guarded unit, never a missing guard.

## 4. Escalate to the human

- a classifier result you believe is a false positive;
- a newly introduced annotation;
- a cast, or a mutation through a read-only interface (a finding);
- a genuinely shared object whose synchronization approach matches no proven pattern;
- a mismatch between the classifier's output and your own reading of the code.

- a concurrency guarantee you propose assuming at a boundary because semantics for it does not yet exist (part 3), or a client that seems to need more than an approved guarantee.

Maintain in `NOTES.md` a table covering the genuinely shared objects, classifying each as racy (a finding, backed by a local TSan reproduction), safe via a checked discipline, safe via an argument the classifier does not yet verify, or protected by an approved assumed boundary (part 3) together with the semantics it awaits.
