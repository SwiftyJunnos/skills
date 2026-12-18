# Properties: drafted by agents, owned by the human

## Drafting

1. Keep each statement draft out of the repository until approval (`.code-proof/drafts/`, excluded in `.git/info/exclude`), following this form:
   - a computable specification side;
   - an explanation for every choice;
   - each ambiguity broken into numbered readings (B1, B2, ...) with options and a recommendation.
   Keep identity-based equality (`is`, pointer/object identity) out of immutable specs: runtime caches such as CPython's small-int cache make that noise rather than something a spec says. Sort-like or permutation specs should compare via value or input position.
2. State the theorem against the translated code for each fuel, oracle, and admitted state. Exclude `ub` and `stuck` through the safety companion; demand the postcondition whenever a value is returned. Permit `outOfFuel` for partial correctness, and classify faults and exceptions explicitly. Do not accidentally require every fuelled run to return or prove termination by accident.
3. For a property tied to a historical fix, name the **back-test**: translate the parent of the fix and the fixed revision, declare the expected failure in advance, and check both. For a property that has no historical fix, demand owner-approved negative/spec tests that reject violating behaviour. Keep kernel-checked counterexamples from source translation for candidate findings where present; a positive property does not need a counterexample. A scratch fix variant stays separate and appears only when requested: lockfile its translation and keep its proof separate from the original finding. Missing negative evidence stays pending, not silently waived.
4. **Try to falsify first.** Run the statement over concrete inputs before proving it. Since the kernel evaluates the interpreter, a counterexample becomes a theorem. A bounded hunt — a hand-written model checked across each input of a finite domain — usually costs little.
5. **Show it is not vacuous.** Add to the statement a witness: concrete inputs that meet every hypothesis, checked by the kernel, and pinned alongside the statement. A statement with hypotheses no input meets proves nothing.
6. **Pair it with its own safety companion** (no `stuck`, and no `ub` in languages with undefined behaviour) for the same entry point and hypotheses (`proofs.md`).
7. **STOP** for approval. Readings within a single statement (B1, B2, ...) belong together; separate decisions are sent to the human singly (`working-loop.md`, "The human"), each recorded as a `DECISIONS.md` entry:
   - the question on one line, with the context required to answer it;
   - the options with their consequences;
   - your recommendation first.

   In `NOTES.md` and `LOG.md` `[decision]`, note each answer as an owner ruling.

## Pinning with comparator

[comparator](https://github.com/leanprover/comparator) confirms — in a fresh kernel — that a solution establishes precisely the challenge file's statements, using only allowed axioms. The approved human statement is then what gets proved, regardless of what proof agents do.

1. **Challenge** (`pinned/Pinned/Challenge.lean`, owner-owned): restate each approved theorem as `theorem Pinned.X ... := sorry` inside `namespace <proved-in>`, opening what the proved theorem opens. Supply `-- proved-in: <Namespace>` and `-- solution-imports: <Modules>` for `pin-check.sh`; place every `import` at the top of the file (Lean refuses an import after other commands), keeping the header in line comments. Author the draft as `.code-proof/drafts/Challenge.lean`, replay it through comparator starting from a copy of the whole project and then pass it along to the owner to commit; in the meantime, `check.sh` marks the step as waiting on the owner.
2. **Solution, generated** (`pin-check.sh`): `pin-check.sh` generates `theorem N.Pinned.X : type_of% @N.X := @N.X` per pinned name, so its statement matches the proved theorem's own type.
3. **Replay:** export the solution's closure, then replay it inside a fresh kernel, compare each statement against the challenge's text, and allow only `propext`, `Classical.choice`, and `Quot.sound`.
   - **Which comparator:** from Lean 4.35 the toolchain ships it as `lake comparator`, sandboxed with `bwrap`; its exporter (`leanexport`) and kernel always match the `.olean` files, so `pin-check.sh` uses it on both tracks and nothing needs building. Only an older Lean on the elan track (or a machine without a working `bwrap`) falls back to the standalone comparator, lean4export and landrun that `setup-pin-tools.sh` builds at the tags in `config.env`; `pin-check.sh` refuses those tools when their tags or the project's Lean differ from `COMPARATOR_REV`/`LEAN4EXPORT_REV`. Both sandboxes need Linux: elsewhere `pin-check.sh` stops, and the trust report says the statements are not pinned.
   - Comparator builds `Pinned.Challenge` and `Pinned.Solution` inside its sandbox, which can write only the project's own `.lake`: build the project (and a forked semantics) with `lake build` first.
   - When a statement is weakened, the check fails ("statement do not match").
   - `sorry` makes the check fail ("Illegal axiom: sorryAx").
4. **Review surface:** the challenge file plus the definitions it mentions. Comparator guarantees identical constants on both sides. The reviewer judges their meaning.
5. **Pitfalls:**
   - An inline `match` produces an auxiliary constant bearing the theorem's name.
   - Proof terms inside a statement (`l[i]'(by omega)`) differ across the two copies.

   Express both with `Option.all` or `l[i]?`. Because comparator releases track Lean versions, move its pin alongside `lean-toolchain`.
6. **Statement closure and time:** comparator exports and replays everything the statements reach, not only what they say. A challenge that imports `Mathlib`, all of `FloatLib` or a whole language's interpreter makes the replay that whole closure, which can take hours and gigabytes. Import into the challenge only the modules the statements mention (`import Mathlib.Data.Real.Basic`, not `import Mathlib`), keep helper lemmas and proofs out of it, and state about the translated function rather than the interpreter where you can. `pin-check.sh` prints a heartbeat every `PIN_CHECK_HEARTBEAT_S` seconds (default 300) and stops the run after `PIN_CHECK_TIMEOUT_S` seconds (default 1800, counted from memguard's admission; `0` disables it) with exit 124 and a pointer to this item. Shrink the closure before raising the limit. An exit of 128 or more, or `Child exited with 139` in the output, means a sandboxed child (Lake, `lean` or the exporter) died of a signal: `pin-check.sh` prints the stack limit and the toolchain; record both in `LOG.md`.

## The fingerprint of what the statements mean

Comparator fixes the statements' text, yet meaning depends also on the definitions it reaches, including the translated programs among them. Keep a fingerprint: one hash for each definition in the statements' closure, stored in (`pinned/fingerprint.txt`), with comparison by `check.sh`. If a hash changes, a statement's meaning changes, and that change needs the human.

Request standing approval from the human for changes that only translate more, and note it as an owner ruling. Such a change still gets reported and logged, yet needs no waiting. Examples:

- a library model gains another case;
- an environment entry is replaced with translated code;
- a frontend soundness fix makes the translation evaluate operands it previously dropped (the arguments of statistics or logging calls).

Conditions: the change in meaning falls under the standing approval, no weakening of statement text or premise, and re-verification of all affected proofs and safety companions. Trust-base changes still need independent review, with actual human review status recorded. Anything outside that approval — a changed statement, a new premise, or a removed proof — waits for the human. A new pinned statement that strengthens a property is an addition requiring separate approval and its own witness.

## The shape of an approved statement

```lean
theorem enqueue_correct (env) (cfg) (henv : EnvOk env cfg) (henvU : EnvNoUB env)
    (hQ : QueueOk cfg) (ms) (hms : ∀ m ∈ ms, m.valid) (hlen : ms.length < 2^31) ... :
    NoUB (runM (callFunc program (lib env) n enqueueName [configVal cfg, msgListVal ms]) o st).1 ∧
    ∀ v st', runM (...) o st = (.ok v, st') →
      ∃ ss, v = .vec slotTy ss ∧ (∀ s ∈ ss, (specSlot s).valid) ∧
        (ss.map specSlot).map Slot.msg = ms
```

The kernel checks proof derivations; the human reviews the statement plus the definitions it uses (`QueueOk`, `EnvOk`, `valid`, `Slot.msg`, `specSlot`). This example's no-UB conjunct alone does not make a no-stuck theorem: add and prove the safety companion across the same domain. `outOfFuel` stays allowed for partial correctness. Faults and exceptions may occur only as the approved statement specifies; termination and liveness need separate claims.

## Flags and premises in statements

Before a flag or config bound turns into a hypothesis, classify it (`assumptions.md`, "Flags and settings"). Mode flags or another mechanism's kill switch never serve as a hypothesis for a safety property; the flag that enables the protection being proved may serve.
