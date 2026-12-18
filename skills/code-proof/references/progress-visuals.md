# Progress visuals and modular proof graphs

Static Markdown, rendered summary graphics, and modular proof graphs replace a live web UI because they work in any editor, terminal, pull request, or chat without running a local server, stay tied to exact kernel-checked snapshots, and communicate scope, findings, and open trust seams at a glance.

**Core rule:** Always-available counts must come mechanically from `STATUS.json`, `obligations.toml`, `TRUST.md`, and `status-history.jsonl` (scoped obligation progress, pinned headline theorems, and the assumptions and TCB review queue), while optional findings-severity, broken-contract, and audited-share metrics appear only when recorded in a structured findings table in `NOTES.md` or a structured project findings file and otherwise display `"not recorded"` — never `0` and never guessed.

## What to generate and when

The agent generates and refreshes these graphics proactively without waiting to be asked at every meaningful milestone, full-gate probe, or architectural or handoff checkpoint, and links or presents them directly to the user, rather than producing them only on request.

| Situation | Deliverable |
| --- | --- |
| Routine loop or status check | Concise text status line from `scripts/status.sh` plus `STATUS.md` (the Mermaid graph is already generated when the project has 400 or fewer nodes). |
| Milestone, handoff, or stakeholder update (including every meaningful milestone and full-gate probe) | **Progress & Findings Summary Graphic** (rendered PNG or SVG) paired with a short Markdown summary, generated proactively and presented directly to the user. |
| Architectural, assumption, or planning check | **Modular Assume/Guarantee Proof Dependency Graph** (Mermaid in Markdown, plus an optional rendered SVG or PNG when the graph is large or shared outside Markdown viewers), generated proactively at architectural and handoff checkpoints and presented directly to the user. |

The routine status line is for the agent loop and for quick human checks, the summary graphic is for decisions and rollups, and the proof graph is for maintainers deciding what to prove or discharge next.

## Progress and findings summary graphic (PNG / SVG)

The summary graphic is a single-page, server-free rendering modelled on executive formal-verification dashboards: one glance should show how much of the pinned scope is proved, what real defects were found, and which trust seams remain open for a human to review.

### Header

- **Project or portfolio title:** the exact scope being reported, with no broader claim than the pinned set.
- **Snapshot timestamp (UTC):** when the numbers were taken from the checked artifacts, stated in UTC.
- **Scope summary:** languages, lanes, and the pinned toolchain and semantics revision the proofs were checked against.
- **Closure badge or disclosure:** an explicit line such as `M / N pinned proved` or `0 / K end-to-end scopes closed; external and TCB seams open`, so a partial result is never read as a closed one.

### Top KPI strip

Render three or four compact cards across the top, labelling clearly which counts are always available and which are optional.

1. **Scoped proof progress (always available):** `proved / total` internal obligations or modules from `STATUS.json` and `obligations.toml`, with scoped obligation states read as proved, `sorry`, extra `axiom`, missing, or unchecked (plus `assumption` for trust rows) wherever the project records them.
2. **Pinned headline theorems (always available):** `proved / total` from `obligations.toml`, separating clean-proved theorems from proved-under-unsettled-assumptions and from open theorems.
3. **Real findings and product fixes raised (optional):** include a total count and a breakdown by severity (Critical, High, Medium, Low) only when structured findings data exists, and otherwise display `"not recorded"` — never `0`.
4. **Assumptions and models needing human review (always available):** open external service or library seams, foundational TCB and compiler boundaries, and remaining internal backlog from `obligations.toml` and `TRUST.md`, grouped by their canonical `status` and `group` values.

Audited-share counts are optional in every card: show them only when a structured source supplies both the audited count and its denominator, and otherwise display `"not recorded"` rather than guessing a denominator.

### Main panel: horizontal stacked progress bars by safety domain or module scope

Each row represents one safety domain, property group, or module scope, with a short subtitle naming its contract property so a reader knows what the bar is claiming.

Every obligation in a bar's denominator belongs to exactly one segment, so segment widths always sum strictly to `total`.

Default two-segment partition (always available from `STATUS.json` and `obligations.toml`):

- **Proved:** kernel-checked in the build, zero `sorry`, standard axioms only.
- **Open / Backlog:** every remaining non-proved obligation in scope: `sorry`, extra `axiom`, missing, unchecked, or untranslated.

Optional three-segment partition (only when structured findings carry an explicit `obligation` column matching an `obligations.toml` entry name and carry `status = broken-contract` as the finding row's status, not as a field on the `obligations.toml` entry): move each affected non-proved obligation out of Open / Backlog into **Broken Contract / Live Bug Found**, counting each distinct obligation at most once even when multiple findings cite it, so `proved + broken_obligations + remaining_open = total`.

Findings that lack an explicit `obligation` ID, or multiple findings against the same obligation, belong exclusively in the separate **Findings by severity** side panel and must never be added onto an obligation bar.

Print exact disjoint counts beside each bar (`proved / total`, `broken` when mapped, and `remaining open`, plus optional audited share only when a structured source supplies both numerator and denominator, otherwise `"not recorded"`).

### Side panels

- **Findings by severity (optional):** a horizontal bar chart or compact list with severity labels only when a structured severity table exists, and otherwise a panel explicitly labelled `"not recorded"` — never infer `0` from missing data.
- **Assumptions and Models Needing Review (always available):** grouped from `obligations.toml` and `TRUST.md` into (1) external service or library seam models (`[[assumption]]` rows), (2) foundational TCB and compiler or frontend boundaries (`TRUST.md`), and (3) remaining internal contract backlog to discharge.

### Footer methodology and trust-boundary note

End with one explicit line stating that conditional module proofs hold over an explicit, tested model and audited assumptions, and do not claim unconditional end-to-end certification while external or TCB seams remain open.

### How to render it

Write a small, deterministic Python script that reads `STATUS.json`, `obligations.toml`, `TRUST.md`, and (when present) structured findings data from `NOTES.md` or a project findings file, and generates either a clean standalone SVG (pure Python standard library, zero external packages, works everywhere) or a high-DPI PNG (`matplotlib`, Pillow, `rsvg-convert`, or a headless browser when installed on the host). When structured findings or audited-share fields are absent, render `"not recorded"` explicitly instead of `0`.

Save generated scripts and outputs under the project directory, for example `.code-proof/flight/reports/` or alongside `STATUS.md`, without committing transient caches.

### Determinism and accessibility

- Make rendering deterministic: same artifacts in, same graphic out, with the snapshot timestamp and revision taken from the artifacts rather than the wall clock at render time beyond that snapshot.
- Keep text legible at a glance: large KPI numbers, short labels, and no footnote-sized methodology text except the footer trust-boundary line.
- Ensure the graphic is readable without color: pair every color with a label or pattern, and keep the underlying counts in the paired Markdown summary for screen readers and plain-text readers.

## Modular assume/guarantee proof dependency graph

Modular proof architecture makes the proof graph uniquely informative: because proofs are decomposed along module and sub-module assume/guarantee contracts (`references/proofs.md`, `references/concurrency.md`), `obligations.toml` (`[[pinned]]`, `[[prop]]`, `[[fn]]`, `[[assumption]]` and their `needs`, `uses`, `calls`, and `assumes` edges) directly encodes the assume/guarantee isolation structure.

The graph therefore shows not just what is proved, but what each proof is allowed to assume, where it was checked, and which seam a reviewer must still trust or discharge.

### Layered top-down layout (four tiers)

1. **Pinned headline properties (`[[pinned]]`):** the top-level guarantees a human approved and pinned, placed at the top.
2. **Modular contract seams (`[[prop]]`):** internal assume/guarantee interfaces separating sub-modules and concurrency boundaries, showing which seams are proved, which remain assumed internal backlog, and which are broken contracts with counterexamples.
3. **Function refinement obligations (`[[fn]]`):** function-to-model proofs under the pinned semantics, flagging untranslated callees separately.
4. **Explicit trust and environment boundaries (`[[assumption]]`):** external API contracts, environment models, over-approximations, and enforced checkers, rendered as a distinct boundary tier so assumed premises never hide inside proved totals.

### Consistent status visual encoding

Encode status by color plus label, never by color alone, so the graph stays readable in black and white, in print, and for readers with color-vision differences.

- Proved and clean (zero unsettled assumptions in closure): green, labelled `[proved]`.
- Proved but resting on unsettled assumptions: blue or teal, or an amber outline, labelled `[proved; trusting N]`.
- Broken contract or refuted witness: red, labelled `[broken]`.
- Open, `sorry`, in-progress, or assumed internal backlog: amber or slate, labelled `[open]` or `[assumed-internal]`.
- External or TCB assumption: a distinct dashed or pill boundary shape, tagged by review state (`[reviewed]`, `[enforced]`, or `[proved]` versus `[agent-reviewed]`, `[unreviewed]`, or `[unknown]`).

### How to generate it

1. Parse `obligations.toml` for `[[pinned]]`, `[[prop]]`, `[[fn]]`, and `[[assumption]]` rows and their `needs`, `uses`, `calls`, and `assumes` edges.
2. Compute the closure of each pinned property, counting unsettled assumptions, open seams, and broken contracts reachable through those edges.
3. Lay out the graph top-down in the four tiers above, applying the status encoding to every node.
4. Emit Mermaid inside Markdown first, and render to SVG or PNG only when the graph is large or must be shared outside Markdown viewers.

### Compacting large graphs

`scripts/status.py` emits a full Mermaid graph in `STATUS.md` up to 400 nodes (`MAX_GRAPH_NODES` in `status.py`) and omits it above that limit, so large projects need a deliberately compacted contract-seam graph instead of a raw dump.

Generate that graph directly from `STATUS.json` plus `obligations.toml`: collapse completely proved, assumption-clean leaf subtrees into one summary node per module or seam (`ModuleX: 12/12 proved`), while keeping every pinned property, every open or broken contract seam, and every unsettled external or TCB assumption expanded.

Each collapsed node must still state its denominator and its trust state (`ModuleX: 12/12 proved`), so compaction never hides an assumed premise inside a green summary.

The example below is illustrative only: names are generic, and a real graph must be generated from the project's own `obligations.toml` with its real nodes, edges, and counts.

```mermaid
flowchart TD
  P1["Headline: no lost update [open]"]
  S1["Seam: Store contract [proved; trusting 1]"]
  S2["Seam: Queue contract [broken]"]
  M1["Module: Codec (12/12 proved) [proved]"]
  F1["fn: put [proved]"]
  F2["fn: get [proved; trusting 1]"]
  A1[["External: clock model [unreviewed]"]]
  A2[["TCB: compiler boundary [reviewed]"]]
  P1 --> S1
  P1 --> S2
  S1 --> M1
  S1 --> F1
  S1 --> F2
  F2 -.-> A1
  S2 -.-> A2
  classDef proved fill:#1a7f37,stroke:#1a7f37,color:#fff;
  classDef trusting fill:#0b7285,stroke:#0b7285,color:#fff;
  classDef broken fill:#c92a2a,stroke:#c92a2a,color:#fff;
  classDef open fill:#f59f00,stroke:#f59f00,color:#000;
  classDef boundary fill:#fff,stroke:#212529,stroke-dasharray:5 5;
  class P1 open;
  class S1 trusting;
  class S2 broken;
  class M1 proved;
  class F1 proved;
  class F2 trusting;
  class A1,A2 boundary;
```

### Reading the edges

- `needs` and `uses` edges show which contract seams a property or function depends on for its guarantee.
- `calls` edges show which function obligations must be discharged for a caller to be proved.
- `assumes` edges show which external or TCB assumptions a node rests on, and therefore why a proved node may still be labelled `[proved; trusting N]`.

## Profiling and history helpers

Two standalone scripts in `scripts/` feed deeper progress and bottleneck reporting without a live UI, and both write machine-readable output so charts and tables can be regenerated from files rather than re-measured by hand.

- `python3 scripts/lean-profile.py .code-proof/flight <Module>`: times each declaration (elaboration plus kernel) under `memguard.sh`, writing `.telemetry/profile/<Module>.json` and printing the slowest declarations.
- `python3 scripts/backfill-history.py .code-proof/flight --revs <REVS>`: reconstructs historical `status-history.jsonl` points from version-control history so progress-over-time charts can cover work predating `status.py` probes, noting clearly in any chart that backfilled points are source-level rather than fresh Lean probes.

Use the profile output to find the declaration that actually dominates a slow module before optimizing, and use the backfilled history only for trend context, never as evidence that an old revision was kernel-checked.

## Honesty checklist before sharing a graphic

Run through this checklist immediately before sharing any graphic, graph, or summary derived from it.

- Exact denominators on every percentage: every `proved / total` and every share states its denominator in the same view.
- Separate clean-proved from assumption-dependent counts: never merge `[proved]` with `[proved; trusting N]` into a single proved total.
- Never fold agent-reviewed assumptions into human-reviewed counts: keep `[agent-reviewed]` distinct from `[reviewed]`, `[enforced]`, and `[proved]`.
- Distinguish broken contracts from unproved backlog: a refuted contract is a live defect to report, not ordinary remaining work.
- Never render unrecorded severity, broken-contract, or audited-share metrics as `0` — show `"not recorded"` unless a structured source supplies both count and denominator.
- Verify that every stacked bar is a disjoint partition summing strictly to its denominator — count each broken obligation at most once, move it out of Open / Backlog rather than double-counting it, and keep unmapped finding counts in the separate findings panel.
- Include the commit or semantics revision and the UTC timestamp: every shared graphic names the exact snapshot it was generated from.
