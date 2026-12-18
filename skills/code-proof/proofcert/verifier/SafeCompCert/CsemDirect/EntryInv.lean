/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.EntryInv.Inv
import SafeCompCert.CsemDirect.EntryInv.Step
import SafeCompCert.CsemDirect.EntryInv.Theorems
import SafeCompCert.CsemDirect.EntryInv.Witness

/-!
# Entry invariant (plan `PLAN_CSEM_DIRECT.md`, milestone M5b)

The transport theorems (`CsemDirect.Transport`) take an entry invariant
`Transport.ReachCallInv S p fd R`: `R m args` at every call state of `fd` reachable under Csem
from the initial state of `p`.  The WP pilot needs `R` = the flat local-store entry facts
(`LocalStore.inv_callstate_kstop_iff`).  This module discharges that hypothesis generically:

* `EntryInv.FInv`: a Csem state invariant, the local-store invariant with nothing protected
  (promotion predicate `fun _ => false`), defined separately so that the merged statements of
  `LocalStore` stay unchanged; it shares their lemmas (`ExprOk`, `MemOk`, `derefLoc_ok`,
  `assignLoc_ok`, `externalCall_hides`, `findLabel_ok`, `allocVariables_facts`, …);
* `EntryInv.step_finv`: preserved by every Csem step (`CompCert.Step`: `Lred`, `Rred`,
  `Callred` in every reduction context, l-value contexts and the `Eloc` forms they create
  included, and every statement step), under `LocalStore.ExtHides S` and `LocalStore.GenvOk ge`;
* `EntryInv.finv_initial`, `EntryInv.reachable_finv`: at the initial state of a program passing
  `LocalStore.checkProgram`, hence at every Csem-reachable state;
* **`EntryInv.reachCallInv_flat`**: `checkProgram p = true → ExtHides S →
  ReachCallInv S p fd (FlatFacts (globalenvC p))` for every `fd`, whose `R` does not depend on
  `fd`: it fits the fun-level `_inv` transport theorems directly; `EntryInv.reachCallInv_kstop`:
  with `FunOK fd`, as `LocalStore.Inv ge (.Callstate fd args .Kstop m)`, an `R` depending on `fd`:
  it fits the per-call ones (`call_safe_of_callSafeS_inv`, `spec_holds_of_callSpecS_inv`), or the
  fun-level ones after `intro b fd hb hfd`;
* `EntryInv.reachCallInv_arity`: a second invariant (arity of reachable calls), and
  `EntryInv.Witness`: `tests/e2e/vec.c`'s `sum`, the flat facts combined with the
  program-specific fact "two arguments" by `Transport.reachCallInv_and`, and a Csem-reachable call
  of `sum` where the flat facts hold (`flat_at_reached_sum`, non-vacuity).
-/
