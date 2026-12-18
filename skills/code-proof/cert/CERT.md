# Cert lane (CompCert `Csem`)

This document is where `SKILL.md` takes the reader who chose the **cert** lane, alongside the shared ground rules for all lanes in `SKILL.md`. Its aim is to rule out defects in C functions by proving directly against CompCert's `Csem` semantics, through `proofcert` (`proofcert/`). Reports from this lane carry the label `cert lane`.

All paths are relative to the folder that holds this skill — that is, the parent of the folder containing this file.

For the mechanics of proving — extraction, trusted specs, WP proofs, provenance, and kernel replay — consult `proofcert/verifier/docs/PROVE_A_FUNCTION.md` whenever needed. The lane contract, boundaries, promotion, and reporting live here.

## 1. Preflight

```bash
bash scripts/preflight.sh --lane cert <C source paths>
```

Cert needs **Linux x86_64**, **C only**, and a `proofcert/` checkout that is already installed with `verifier/lean-toolchain` agreeing with the skill's Lean version (`v4.35.0`). A `STOP` stops any work that rests on the failed prerequisite; review work or drafting that does not depend on it may proceed. On macOS or on non-C targets, suggest `flight` or `breeze` and do not attempt a cert gate the platform cannot support.

When preflight prints `NOTE  no C extractor available here`, only programs for which the extracted Lean files (`<Mod>Src.lean`, `<Mod>Prog.lean`, `<Mod>Names.lean`) are already in the repository can be proved.

## 2. Project layout and SafeC copies

- **Never edit `proofcert/`.** The user project sits outside `proofcert/` as a separate standalone Lake package with its own `.lake` cache, with `proofcert/verifier` as a read-only dependency. Create it at the checkout root with `bash proofcert/verifier/tools/init-cert-project.sh <ProjectName> .code-proof/cert`, and exercise its project gate with `./check.sh`. Keep drafts in `.code-proof/drafts/` (inside `.git/info/exclude`) until a human has approved them.
- **Never edit the user's C source.** Where CompCert `Csem` demands SafeC rewrites — syntax it does not support, workarounds for its model, or a bug fix under examination — copy the C files into `<project>/safec/` and write each edit with its reason into `<project>/C_MODIFICATIONS.md`. A fix inside `safec/` counts as a **finding** on the original code, never as a quiet patch.
- **Commit the extraction:** `<Mod>Src.lean`, `<Mod>Prog.lean`, and `<Mod>Names.lean` belong in the project repository. On tracks that have an extractor (`proofcert/verifier/tools/csem-extract.sh --out-dir ... --ns ... --prog-module --name-ids`), the project gate extracts anew from the C source and fails if anything has changed.

## 3. Promotion from flight

When a project arrives via `promote <name>` from flight:

- Take flight step 5's approved statements and readings and reuse them as **drafts** for the cert specs (`<X>Spec`, `Pre`/`Post` over `Csem`).
- **STOP for human approval and pinning** of the cert statement ahead of any proving. Flight's approval and its theorems do **not** transfer: `Csem` semantics may differ, as, for example, signed integer overflow wraps in `Csem`.

## 4. Proving and non-vacuity

Follow `proofcert/verifier/docs/PROVE_A_FUNCTION.md` for the authoring of `<X>Spec`, `<Mod>MemSpec`, `<Mod>DomSpec`, the WP proof, and the provenance instance.

**Prove modularly.** Work by the contract method given in `references/proofs.md`: boundaries at useful code/API seams, guarantees that consuming code actually requires, justified `Pre`, explicit frames and safety, and separate provider-side proofs. Client code leans on contract evidence, not on callee internals. Approved statements stay exactly as approved; changing a spec is a **STOP**. A difficult proof requires diagnosis; only a replayed counterexample supports `bug confirmed`. An unworkable boundary should be reported as a refactoring proposal, leaving the original C unedited.

Trusted spec and contract modules (§6) hold **definitions only**. Proof modules at the provider side establish those contracts, while client or composition modules either import that evidence or accept it as an explicit parameter to be supplied later with a proof. A spec module must never import its own proof, nor may its definitions be taken as implementation evidence. On toolchains that support explicit module exports, those exports can isolate private proof edits; gauge invalidation with the actual pinned verifier and build instead of assuming every cert dependency participates in the module system.

Test changed proof modules as development proceeds. At milestones and ahead of commits ready for review, run the whole project gate, keeping the extraction, kernel replay, provenance, safety, witness, and domain checks. A build narrowed to one target never amounts to a cert outcome.

**No headline without non-vacuity:** a statement counts towards a claim only when all three hold and pass the project gate:

1. **Safety companion** for the same `Pre` (`CSem_fun_safe` / `CSem_safe`, or `_any`).
2. **Reached-call witness** (`_pre_reached`: a kernel-checked run that reaches and returns from the call).
3. **Domain coverage** (`_pre_covers`: a witness that covers the trusted domain spec).

## 5. Concurrency: assume at the boundary, finish the rest

The concurrency semantics in `proofcert` is still incomplete: `Csem` as distributed does not yet address the threading, synchronisation, and memory-model behaviour of concurrent C. Treat that as a known gap to isolate, not as a reason to hold up the project or to improvise proofs about interleavings:

- **Find the shared objects and their APIs first.** Those are the natural contract and proof boundaries (§4). All concurrent behaviour in the program should end up behind as few of them as the code's structure honestly allows.
- **Assume the weakest guarantee that isolates the unit.** At each such boundary, write down what clients need — atomicity of the API operations, sequential consistency at the boundary, or linearisability — as part of the unit's approved spec (`Pre` / contract in the trusted spec modules). That is part of the pinned statement, approved by the human like the rest of it (§3 discipline applies); proposing one is a **STOP**, and quietly strengthening one later is also a spec change and equally a **STOP**.
- **Document it; do not try to prove it.** Put every assumed boundary where a reviewer will find it: in the spec itself and in the report (§7), naming the boundary, the guarantee, and the `proofcert` semantics that would discharge it — which primitives, which memory model, which thread constructs. Hand-written interleaving arguments and home-grown memory models are banned workarounds, not diligence.
- **Finish the other modules.** Prove in full every unit the assumption never touches, and every unit it does touch, to its sequential contract (functional spec, safety companion, witnesses, §4) against the stated guarantee. The concurrency features will follow in `proofcert`, ordered exactly by reports of this kind; when they arrive, the same contract earns a real proof and the assumption goes away.
- **Claim accordingly.** Until then, no outcome in §7 covers concurrent executions beyond the named guarantees, and the report states that in its "What is not claimed" list. An assumed boundary never covers a data race outside it: racy access that the guarantee does not cover is a candidate finding like any other.

The flight lane's fuller treatment (classifier, proved disciplines, and the same assume-at-the-boundary protocol) is in `references/concurrency.md`; where the two differ, this file's pinning and reporting rules govern cert.

## 6. Hard rules (in addition to all-lanes rules in `SKILL.md`)

- **No shortcuts:** no `sorry`, `admit`, new `axiom`, `native_decide`, or kernel bypass.
- **Never weaken a statement** to make a proof go through. Any spec change is a **STOP**.
- **Trusted modules are definitions only:** spec and contract modules hold definitions and statements, never proof tactics or helpers.
- **Replayed findings:** any bug found in cert work must be replayed natively against the original C code (under the standing replay/isolation rules) prior to reporting `bug confirmed`.

## 7. Report and outcome labels

Every cert report opens with `# <project> — cert lane: <outcome>`, drawing the outcome from this set:

| Outcome | Backed by |
|---|---|
| `no undefined behaviour in Csem for calls meeting Pre` | `CSem_fun_safe` or `CSem_safe`, all gates pass |
| `Post holds in Csem for calls meeting Pre (partial correctness)` | `CSem_fun_spec_holds`, all gates pass |
| `… for any accepted client` | the `_any` forms (`CsemTCBAnyWF`), all gates pass |
| `bug confirmed` | counterexample replayed natively on the original C code |
| `inconclusive` | anything less (missing witness, failing gate, unproved) |

Outcomes are reported **per pinned statement**: never combine partial claims into a stronger claim that no gate established.

Every report must also carry:

1. **Extraction provenance:** the sha256 of `<Mod>Src.lean`, the extractor and version that produced it, and the C commit, headers, and compiler flags (or, when no extractor applies, *"for the committed extraction"* naming who produced it).
2. **SafeC modifications:** list every edit in `C_MODIFICATIONS.md` (or state *"none"*); when edits exist, state that the theorem is about `<project>/safec/`.
3. **Concurrency boundaries (§5):** list every assumed boundary — the shared object or API, the guarantee assumed (atomicity, sequential consistency, linearisability), and the `proofcert` semantics needed to discharge it — or state *"none: no concurrent behaviour in scope"*. This list orders the missing `proofcert` work, so make it specific enough to act on.
4. **What is not claimed:**
   - "UB" means CompCert `Csem` (signed integer overflow wraps);
   - partial correctness only (termination is not proved);
   - SafeC edits are tested, not proved equivalent to upstream C;
   - memory is unbounded;
   - concurrent executions beyond the guarantees listed under (3): assumed boundaries are unproved until `proofcert` ships the semantics to discharge them.

## What the result means

A cert theorem that passes its gates proves something about CompCert's `Csem` for the extracted C file (or `<project>/safec/` when SafeC edits exist): no undefined behaviour in `Csem` and, for spec theorems, `Post` holds for calls meeting `Pre` (for the `_any` forms, in any accepted client). It asserts nothing beyond that — not what §7 lists under "What is not claimed", and nothing about gcc or clang binaries.
