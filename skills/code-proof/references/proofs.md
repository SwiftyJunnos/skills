# Proofs: models, contracts and composition

## The hierarchy, bottom to top

1. **Construct equations.**
   - A separate lemma for every construct, expressing the effect of executing it via its components (`sym_decl`, `sym_ite`, ...).
   - A separate lemma for every library key (`lib_size`, `lib_sort`, ...).
   - A lemma for `callFunc` that abstracts away the save/restore of locals.
   - Rules for loops, carrying an invariant indexed by what is left.

   Carry out symbolic execution by applying `simp` with these lemmas; formulate overflow checks as conditional rewrites and discharge them with `omega`.
2. **Function = model.** For each function, formulate whichever plain Lean function is most convenient, then prove that the translation computes it. Traverse the call graph bottom-up so that a caller proof relies on its callees' equations rather than their bodies:

   ```lean
   theorem isFull_spec (hP : Links P) (len cap : Int) ... :
       runM (callFunc P stdLib (n + 11) "isFull:bool(constQueue&)"
         [queueVal len cap]) o st = (.ok (.bool (isFull len cap)), st)
   ```

   Treat the model purely as a proof device rather than an alternative semantics. Any change to the source demands retranslation plus a fresh check of the correspondence, even if the model and theorem themselves stay unchanged.
3. **Property on the model,** where the mathematical argument lives, using mathlib:

   ```lean
   theorem merge_spec (qs : List (List Msg)) (hs : ∀ q ∈ qs, q.Sorted (·.seq ≤ ·.seq)) :
       (merge qs).Sorted (·.seq ≤ ·.seq) ∧ (merge qs).Perm qs.flatten
   ```

4. **Compose over the reach set.**
   - The specifications of a unit hold in any program that links it (`Links P`).
   - Programs that define a closed set of functions identically execute them identically (`progAgree`).
5. **Path level:** record ghost events at designated calls and prove an erasure theorem; the property then concerns the trace.
6. **Object level (concurrency):** prove a discipline's theorem a single time (linearizability, or another property the bridge needs), then instantiate it with the translated critical sections. See `concurrency.md`.
7. **Protocol level:** encode an inductive invariant of a component's state machine and then use abstraction and refinement for properties spanning several components. This amounts to TLA+-style reasoning in plain Lean (a state machine as a step relation, invariants, refinement mappings); no TLA+ engine is needed.
8. **System level:** state the property over any number of interleaved handler invocations, each of which may run zero, one or more times, under the models of the dependencies below the code (`environment-models.md`). Derive the dependency guarantees the proof uses as theorems of its model, rather than stating them as hypotheses.

For loops and calls that are easier as invariants and contracts than as a direct equation, a Hoare-logic layer is an option (`hoare-logic.md`); it is never required.

## Modular contracts

Draw boundaries around what the code itself separates: whole modules, interior seams, or shared objects exposed through an API. For every unit define a contract at its interface covering the result, the safety requirements and the frame — what it is allowed to mutate. Keep the split as coarse as still allows clear, independently checkable proofs; avoid minting an interface per helper just to satisfy a pattern.

- **Derive guarantees from consumers.** Export solely the surface that a specific client or the pinned property requires. The API must justify every precondition and callers must discharge them; never narrow the admitted input domain to ease a proof. Effects and safety conditions stay explicit. A compact contract gives no licence for a less faithful translation.
- **Prove providers; use contracts in clients.** Each unit's proof may rely on contracts underneath it, never on its callers. Clients should appeal only to proved interface theorems, not to implementation bodies or private helper lemmas. Temporary proofs parameterized by an explicit contract are acceptable; a composition module must later provide the provider's proof. Track every internal contract as a `[[prop]]` obligation together with its dependencies. A contract without a proof counts neither as settled trust nor a finished result, even after a client theorem checks.
- **Diagnose a failed obligation.** Inspect the statement, the model, the translation and the proof tools, then probe with concrete inputs. Route any counterexample through replay/classification. Difficulty alone does not confirm a defect. When a sensible boundary still proves impractical, file a proof-engineering/refactoring proposal describing the attempted contract and its price; never refactor the code under check. Altering an approved meaning stays a **STOP**; editing an unapproved internal lemma that leaves the approved property unchanged does not.
- **Isolate concurrency.** For shared objects, contracts should capture only the interference and ordering that clients genuinely require. Discharge that discipline once, where the semantics permits. Otherwise fall back to the narrow, owner-approved temporary premise in `concurrency.md`, part 3; do not try interleaving proofs across the whole codebase, and never treat approval as a proof of the premise.

### Lean layout and incremental checking

Maintain an acyclic import graph. One workable arrangement looks like this:

1. **Contract:** API vocabulary expressed as definitions and statements.
2. **Provider proof:** The proof of implementation together with translation and model; it depends on the contract.
3. **Client proof:** Consumes the contract, via a proved API or as an explicit parameter.
4. **API/composition:** Re-exports proved contract theorems, or hands them to the client.

Never let the contract depend on the implementation proof for that contract. Keep Cert trusted specification modules as **definitions only**, and place implementation evidence in distinct proof or composition modules. Adopt a different arrangement whenever it yields a cleaner dependency graph.

Under Lean 4.35, a `module` header makes declarations private unless marked otherwise. Mark contracts and theorems required by clients `public`, and add `public import` where an exported statement relies on an imported declaration. A `public theorem` reveals only its statement, while a `public def` keeps its body hidden unless `@[expose]` exists to let a client unfold it. Keep `import all` out of client code, since it pulls in private data and erases that boundary. Files lacking `module` offer no equivalent isolation; migrate them in a distinct, checked change rather than folding the move into a compiler-version upgrade.

Stock Lake 4.35 can skip rebuilding importers whose visible artifacts stay the same. Editing only a proof body or private implementation might leave clients untouched, whereas touching a public statement, an exposed body, a public dependency, or the exported axiom set may force their rebuild. Swapping an axiom-free proof for one relying on `propext`, for instance, alters exported metadata despite an unchanged statement.


On the pinned toolchain and build configuration, measure artifact changes alongside **executed compiler actions** for both a private/proof edit and an interface/exposed-body edit. Matching client output hashes by themselves do not establish that recompilation was avoided. When one local edit triggers rebuilds across many modules, examine exports, import edges and build inputs before raising memory or subdividing files further. At the acceptance gate, insist on coverage of every target.

## Practical patterns

- **State literals with `{ s with ... }`.** Any proof constructing `{ locals := .., heap := .. }` fails once state picks up another field; `{ s with ... }` prevents that brittle breakage.
- **Abstract what callers never see.** Hide internals no caller inspects. Quantify the callee's final locals (and depth) existentially in the call lemma (`callFunc_ret_heap`); caller proofs then depend only on the result and the heap.
- **One tactic loop steps a whole body.** Drive an entire body with a single tactic loop: `repeat (first | rw [h₁] | rw [h₂] | sym)`, where `sym` is a `simp only` collection covering construct equations plus lookup lemmas, and `h₁` `h₂` carry per-function facts (a builtin's result on this heap); place `rw` ahead of `simp` when state is a concrete literal that `simp` would miss.
- **Split before introducing witnesses.** Decide branches before supplying witnesses: apply `by_cases` to the branch condition, then `apply Exists.intro`; each branch receives a distinct witness, closed off by a final `rfl`.
- **Concrete counterexamples by the kernel.** Let the kernel settle concrete counterexamples: wrap the outcome in a `Bool` test using structural `beq` and discharge it via `decide +kernel`; a derived `BEq` on a nested inductive will get stuck.
- **Move a counterexample to all fuel.** Use the semantics' fuel monotonicity (`run_mono_le`) to extend a counterexample across every fuel value: a result at fuel 100 refutes `∃ fuel, run ... = expected` regardless of the fuel supplied.

## Correctness kinds, in order

1. Partial correctness, on its own.
2. Absence of undefined behaviour and of any stuck state. Combined with (1), this yields fault-avoiding partial correctness: **the primary goal**.
3. Termination, where it makes sense.

**Every property gets a safety companion.** In the semantics, `stuck` denotes outcomes outside the modelled subset and `ub` denotes undefined behaviour where the language admits it, such as C and C++, and both are stop outcomes. A trace property (for example, "before every write, the latest check said OK") is vacuously true over the prefix preceding a stop, yet the actual program beyond that stop falls entirely outside the semantics, and past undefined behaviour it is unconstrained; differential tests cannot cover that region because no defined behaviour exists there to compare. Each property therefore needs a companion theorem over the same entry point and hypotheses showing the run never terminates in `stuck` or `ub`. Until that companion is proved, qualify the claim ("for runs that stay in the modelled subset", and "without undefined behaviour" where the language has it) in `TRUST.md` and in every status report, and treat the property as unfinished. A stop reachable from client input is either a candidate finding (undefined behaviour) or a semantics gap to close (`stuck`); in that case state the companion under the excluding premise, enforced or triaged like any other premise.

**Liveness and fairness** fall outside the default coverage, though Lean imposes no bar: temporal operators are definitions over infinite traces, with fairness as a hypothesis about traces. Weigh the price — fairness assumptions needing justification like any other, termination arguments, and proof effort — and introduce them solely when a property demands them.

## Rules

- Lay out the proof tree from the top down. Permit `sorry` solely in leaves, and only during development.
- Ban `axiom`, `opaque` and `native_decide`. Close with `scripts/audit.sh`; its `#print axioms` output must list only Lean's three axioms.
- Kernel pitfalls:
  - never place the translated program itself in the simp set;
  - express counters as `Int` rather than a cast `Nat`;
  - exclude large fuel literals from symbolic runs and use a variable instead;
  - break a slow `simp` into a separate lemma for each statement.
- Run proof agents in parallel, each on its own module.
- **Map units to Lean modules.** Use the acyclic layout and explicit exports described above. Run proof agents on separate modules, and measure client invalidation on the pinned build.
- Once a whole proof library exceeds the memory cap at build time, invoke `lake build` once per module and split whichever module peaks.

## Heavy gates: memory, threads, long runs

Effort vanishes quickly here behind silent symptoms: a blank log accompanied by exit 137 or 143.

- **Lake's peak is threads × the heaviest module.** `LEAN_NUM_THREADS` controls how many modules Lake builds concurrently (memguard sets it to `MEMGUARD_THREADS`); `lean` itself accepts `-j`. A cold build may fail under a memory cap at a thread count that half as many threads would survive. For a cold or fresh-clone gate, reduce threads before raising the cap: `MEMGUARD_SLOTS=1 LEAN_NUM_THREADS=6 scripts/memguard.sh -m 40G ./check.sh`. A `-m` above the per-slot share (budget / `MEMGUARD_SLOTS`) is refused unless you lower `MEMGUARD_SLOTS`.
- **Know the outer cap.** memguard's cap applies per job, but a harness may already confine you within a smaller cgroup (an admission wrapper, a systemd scope). In that case the job receives SIGTERM, the log finishes with `Terminated`, and increasing `-m` accomplishes nothing. memguard reports the kill (`KILLED` or `TERMINATED`). Under current systemd, an OOM at memguard's own cap likewise ends in SIGTERM (143), so consult `dmesg` for `Memory cgroup out of memory` before deciding which cap fired.
- **Statement at a time, not body at a time.** A loop of `repeat (first | step ...)` across an entire body containing loops may exhaust memory where stepping a single statement per `rw` (`execList_cons_ok`) finishes in seconds. Break bodies longer than roughly 10 statements into named chunks with `rfl` equations, and aim to keep each theorem under about a minute and a few GB.
- **Kernel time is invisible.** Enable `set_option profiler true` to surface messages like "type checking took Ns"; any proof exceeding 10 minutes signals a design issue: divide it, or relocate the instance to its own file and run the files concurrently under a single memguard job. To pinpoint which declarations in a slow module consume the time, `python3 scripts/lean-profile.py .code-proof/flight <Module>` times each declaration, elaboration and kernel combined, under memguard, writing `.telemetry/profile/<Module>.json` and printing the slowest declarations.
- **Widely imported modules:** Edits to exported/exposed inputs consumed by clients invalidate those clients. Shield large kernel enumerations behind stable interfaces, and keep shared definitions apart from private proof implementation.
- **Long steps:** Rely on managed background tasks and completion events, preserving their terminal result and log (`working-loop.md`). Absence of a notice does not establish completion; do not substitute the runner's job lifecycle with shell polling or an arbitrary tool timeout.
- **A slow status probe.** `status.py` reports how long its Lean probe required and stores that duration in `STATUS.json` and `status-history.jsonl` (`probe_seconds`). It warns past 5 minutes and stops at 30. The probe imports modules housing theorems, then executes one `#print axioms` per theorem. Since Lean 4.34 each `.olean` records its declarations' axioms, so for an imported theorem the operation is a lookup: cost equals import time and memory, not theorem count. Modules whose closures declare the same name cannot be imported together; the probe then imports them in groups, splitting until each loads. When it slows, repair the probe just like any other gap (ground rules). Most promising fixes, in order:
  - re-probe only theorems whose modules' `.olean` changed since the previous probe;
  - probe in smaller module groups, holding the memory peak down;
  - on a Lean older than 4.34, gather every theorem's axioms in a single pass with a memo per constant, via a small Lean script, preserving identical answers and output files.

  Validate the change by comparing against the old probe on the identical project (identical states for every obligation), and offer it upstream to the skill repository.
- **Mathlib is not guaranteed.** Dependencies of the semantics appear built under `.lake/packages`; `import Mathlib.Tactic` may fail if only a subset of Mathlib modules was built. Verify which oleans exist before depending on `linarith`, `ring` or `norm_num`, or remain with core Lean (`omega`, `decide`, `simp`).
- **Mathlib cache noise.** Running `lake update` may flood output with thousands of `curl ... unregistered scheme` lines, which are harmless if the build succeeds afterward. A hang in that step usually signals that `.lake/packages` points at the wrong checkout: link each package into the semantics checkout's `.lake/packages`, or symlink the entire directory there, and never to another worktree's.

## When a proof is stuck

Determine which case applies, and document the verdict in `NOTES.md`:

- **The claim is false.** Test it against concrete inputs; a counterexample qualifies as a candidate finding.
- **The model or a contract is wrong.** Correct it; where the semantics itself was wrong, log a divergence.
- **The code is fragile** (racy, underspecified), or no sensible modular contract can both serve its clients and admit a tractable proof. Propose a refactor to the human (**STOP**), describing the boundary and contract you attempted; see "Modular contracts" above. Preserve the unrefactored form in the record (a counterexample where available, otherwise the failed contract).
- **The code is safe only under a condition it does not state.** Consult `assumptions.md`.
- **The semantics or the frontend cannot express it.** Extend them yourself, on the spot, together with their tests. A proof agent blocked by such a gap turns to the work closing it; it must not park the gap as a TODO or send it for review.

**Watch for vacuity.** A hypothesis no input satisfies renders any conclusion provable. Attach a **witness** to every pinned statement: concrete inputs, kernel-checked, meeting all its hypotheses (`properties-and-pinning.md`). Validate environment answers against the code's types: an entry that answers an `int` where the code expects an `unsigned char` creates a premise that can never hold.
