/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.WP.Core
import SafeCompCert.CsemDirect.WP.Redex
import SafeCompCert.CsemDirect.WP.Steps
import SafeCompCert.CsemDirect.WP.Rules
import SafeCompCert.CsemDirect.WP.Call
import SafeCompCert.CsemDirect.WP.Mem
import SafeCompCert.CsemDirect.WP.Entry
import SafeCompCert.CsemDirect.WP.Eval
import SafeCompCert.CsemDirect.WP.Int
import SafeCompCert.CsemDirect.WP.Frame
import SafeCompCert.CsemDirect.WP.Loc
import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.WP.Triple
import SafeCompCert.CsemDirect.WP.Goto
import SafeCompCert.CsemDirect.WP.Switch
import SafeCompCert.CsemDirect.WP.Vocab
import SafeCompCert.CsemDirect.WP.Array
import SafeCompCert.CsemDirect.WP.Ints
import SafeCompCert.CsemDirect.WP.Bytes
import SafeCompCert.CsemDirect.WP.LocalMem

/-!
# `CsemWP`: a program logic on Cstrategy states (milestone M4)

Track `csd-wp` (plan `docs/PLAN_CSEM_DIRECT.md`, §2.2, M4; journal
`docs/csemdirect/JOURNAL-wp.md`).  Per-function proofs about the states of `Cstrategy.Step`
for a `Csyntax` program, with no program transformation, concluding the transport's contract
(`Transport.CallOKN`, `Transport.CallOK`, tables through `Transport.table_sound`).

* `WP.Core`: the judgement `Wp`, the step rules, induction on the index, `callOKN_of_wp`;
* `WP.Redex`: head redexes, unique decomposition in left contexts, inversion of expression
  steps;
* `WP.Steps`: deterministic steps (`DetStep`) of every expression, value and statement state;
* `WP.Rules`: rules for deterministic steps, builtins, assignments with the local-store frame;
* `WP.Call`: the call rule (callee judgements, `LocalStore.call_frame`), external functions,
  per-function and table conclusions;
* `WP.Mem`: local blocks, the caller's frame `Fr`, freeing a frame;
* `WP.Entry`: function entry;
* `WP.Eval`: in-place evaluation of simple expressions, effect rules located by
  `Exec.findRedex` (`_at` rules);
* `WP.Int`: 32-bit integers and pointer offsets;
* `WP.Frame`: the frame of the locals as a list of values;
* `WP.Loc`: the local state of a body (`Loc`: frame, caller's memory up to a footprint, entry
  facts) and its rules (entry, locals, stores into the caller's memory, after a call, return);
* `WP.Tactics`: the `csp_*` tactics;
* `WP.Triple`: the statement layer (triples over statements, `WpA`);
* `WP.Goto`: `goto` by label invariants (`TripleG`, `labels_ok`, continuation builders);
* `WP.Switch`: `switch` (`triple_switch`, `tripleG_switch`, `conts_switch2`);
* `WP.Vocab`: the trusted memory vocabulary (`IsInt`, `ArrayRO`, `ArrayAt`, `Modifies`,
  `locRange`), restated;
* `WP.Array`: `int` arrays (loads, stores, frames);
* `WP.Ints` (simp set `csp_int_simp`, `WP.IntsAttr`): integers of every width and signedness
  (its regression examples `WP.IntsExamples` are imported by `Tests.lean`, not by this umbrella:
  track `cperf-wptac`, so that the importers of `WP` do not wait for them);
* `WP.Bytes`: byte buffers of the caller (`BytesIn`: loads, permissions, pointer validity);
* `WP.LocalMem`: memory-resident locals (local arrays and structures, address-taken scalars):
  entry with uninitialised blocks, stores into local blocks, passing `&local` to a callee
  (`loc_modifies_mem`, `PermsGe`), `int` arrays in local blocks (track `csd-wp3`).

Not in this umbrella (it imports the libc call library): `WP.Heap` (`malloc`/`free`, stores
into fresh blocks, owned blocks, calls of external functions: `csp_call_ext`).

Pilots: `SafeCompCert.CsemDirect.Pilot.E2EVec*` (`tests/e2e/vec.c`), and from M4b `CDIns*`,
`CDQS*` (recursion), `Adler*`, `MM*` (heap), `GotoDemo`.
-/
