# Establishing the theorem

Exactly one of:

```lean
theorem f_ok : Holds spec prog := ...        -- LHL.Holds, with `open LHL`
theorem f_not_ok : ¬ Holds spec prog := ...
```

Refrain from `sorry`, `native_decide`, and any newly introduced `axiom`: the only axioms permitted for the verdict are `propext`, `Classical.choice`, and `Quot.sound`. Auditing follows the same restriction via `bin/check_examples.py` on the examples.

**Attempt refutation first.** Execute the encoding against the test suite and edge cases (empty input, single element, zero, negative values, type extremes, equal elements). Encountering a fault or an incorrect final state yields a `_not_ok` proof in a few lines. Reserve `_ok` proofs for cases where no failure emerges.

## Refutation: run it

A refutation runs `main` with the kernel-reducible reference interpreter (`LHL.Interp.runMain`, over `LHL.Interp.run`; `syntax.md`) from a concrete entry state `LHL.Interp.mkEntry prog gv contents`, and closes the run by `rfl` or `decide`. Never use `Program.exec` here: its `Std.HashMap` state does not reduce in the kernel, and `native_decide` is refused.

First learn what the run does, as a compiled check (`examples/sum-c/Verify.lean`):

```lean
example : runMain prog 100 (mkEntry prog (vals [("len", 3)]) (arrs [("a", [1, 2, 3])])) [] =
    .done (.error .readOutOfBounds, []) := rfl
```

A fault refutes with `not_holds_of_runMain_error`, giving the fuel `n`, the havoc oracle `hs`, what is left of it `hs'`, the fault `k`, and the entry state's `gv` and `contents`:

```lean
theorem sum_not_ok : ¬ Holds spec prog :=
  not_holds_of_runMain_error (n := 100) (hs := []) (hs' := []) (k := .readOutOfBounds)
    (gv := vals [("len", 3)]) (contents := arrs [("a", [1, 2, 3])]) rfl
    (by simp only [spec]; decide) rfl
```

The three explicit arguments are `prog.sizesArrayFree = true` (`rfl`: no array size reads an array), `spec.pre` of the entry state, and the run equation (`rfl`, or `by decide`).

When `HAVOC` occurs on the path, the oracle list `hs` supplies the values, in order (`examples/slot-python/Verify.lean`, where `h = 8` makes the read `TABLE[8]`):

```lean
theorem slot_not_ok : ¬ Holds spec prog :=
  not_holds_of_runMain_error (n := 100) (hs := [8]) (hs' := []) (k := .readOutOfBounds)
    (gv := vals []) (contents := arrs []) rfl trivial rfl
```

For an incorrect result rather than a fault, use `not_holds_of_runMain_post` with `(e := …)` the exit of the run: its explicit arguments are the same `sizesArrayFree` proof, the precondition, the run equation `runMain prog n σ hs = .done (.ok e, hs')`, and `¬ spec.post σ e`. `not_holds_of_runMain` covers both at once: give it `bad : Exit → Bool` flagging the rejected exits, a proof `∀ e, bad e = true → ¬ spec.post σ e`, and `runRefutes (runMain …) bad = true` by `decide`.

All of these are declared in `namespace LHL.Interp` (`LHL/Interp/Entry.lean` in `$SKILL/lean`), so `open LHL.Interp` or a qualified name is needed; the examples use them unqualified after `open LHL LHL.Interp`. For an entry state built some other way, `LHL.Interp.not_holds_of_run_error`, `not_holds_of_run_post` and `not_holds_of_runRefutes` take `findProc prog.procs prog.main = some proc` (`rfl`) and an `IsEntryState prog σ₀` proof instead.

A witness containing a havoced value is only a **candidate**: the report has to replay it natively (`report-template.md`).

## Proof: weakest preconditions (`WpD`)

Each `_ok` proof under the sequential semantics (`wp`) derives `LHL.WP.WpD` and concludes with `LHL.WP.holds_of_specs` (imports `LHL.WP.WPHelpers` and `LHL.WP.WPSoundAndComplete`, `open LHL LHL.WP`). Concurrent proofs are covered in `concurrent.md`. `WpD F Γ c Q σ` says that from `σ`, `c` cannot fault and every exit it reaches (`.ok τ` falling through, `.ret mv τ` returning) satisfies `Q`, with `F` the procedure table and `Γ` the contracts that justify calls; it does not demand termination. Proceed in the following order (`examples/max3-python`, `examples/argmax-rust`).

1. **Contracts first.** One `Contract` per called procedure. A contract sees the initial state `i : InitialState = GlobalState × List Int` (the caller's globals `i.1`, the argument values `i.2`). For a function returning a value use `Contract.returning pre post`, where `post i v γ'` relates `i`, the returned value `v` and the final globals `γ'`; for a `void` one, `Contract.void pre post` with `post i γ'`. State the frame: `γ' = i.1` when the procedure writes no global.
   ```lean
   def max2Spec : Contract :=
     .returning (fun _ => True) fun i v γ' =>
       γ' = i.1 ∧ v = max (i.2.headD 0) (i.2.tail.headD 0)

   def specs : List (PName × Contract) := [("max2", max2Spec), ("max3", max3Spec)]
   ```
2. **One body lemma per procedure:** `ProcWp (specContracts prog.table specs) fSpec prog.table "f"`. Open it with the procedure, `rfl`, and a match on the argument list (every contract in `specs` is available at calls, recursion included):
   ```lean
   theorem body_max2 : ProcWp (specContracts prog.table specs) max2Spec prog.table "max2" := by
     refine ⟨max2, rfl, fun ⟨γ, vs⟩ hlen _ => ?_⟩
     match vs, hlen with
     | [a, b], _ =>
       simp only [max2, max2Spec]
       wp_if h
       · wp_steps; wp_arith
       · wp_steps; wp_arith
   ```
3. **The dispatch lemma `bodies`**, copied from the examples: `simp only [specs, specOf] at hs`, then one `split at hs` per entry of `specs`, each `cases hs; subst_vars; exact body_f`.
4. **The theorem:** `holds_of_specs` with `bodies`, then derive `main`'s body from every admitted entry state:
   ```lean
   theorem max3_ok : Holds spec prog := by
     refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ _ _ => ?_⟩
     simp only [main]
     wp_call
     case post => ...
   ```
   From `hentry : IsEntryState prog σ₀` derive facts such as array lengths: `obtain ⟨gv, contents, rfl, hlen⟩ := hentry`, then `have hxs := hlen "xs"; simp [prog, findSize, evalExpr] at hxs` (`argmax-rust`). Call-free code can use `specs := []`, or `LHL.WP.programProvable_of_noSpecs` followed by `(programProvable_iff_holds _ _).mp`.

### Walking a body

Traverse the encoded body in execution order. Procedure contracts and loop invariants are the abstraction boundaries. The tactics (`LHL.WP.WPHelpers`) do the per-command rules:

| goal | tactic |
|---|---|
| straight-line assignments, asserts, `RETURN`, `SKIP` at the head | `wp_steps` (`wp_step` for one; `wp_steps [h, …]` when an evaluation needs facts: array reads, divisions, guards) |
| loop-free code, in one go | `wp_vc` (`wp_vc [h, …]`): one verification condition |
| `IF b c₁ c₂` (alone or heading `;;`) | `wp_if h`: a goal for `true`, then for `false`, with `h` the guard's value |
| `WHILE b c` (alone or heading `;;`) | `wp_while I` (or `wp_while_framed I`): goals `init`, `guard`, `body`, `exit` |
| `"x" ::= CALL "f" args` or `CALL "f" args` | `wp_call`: goals `pre` (the contract's precondition) and `post` (continue for every value and final globals the contract admits) |
| evaluation, state updates | `wp_eval`, `wp_eval [h, …]`, `wp_eval at h` |
| arithmetic left over | `wp_arith` (`wp_eval` everywhere, `omega`, then `grind`) |

By hand, the `WpD` constructors and derived rules are `WpD.lassign_seq`, `gassign_seq`, `store_seq`, `havocL_seq`, `havocG_seq`, `assert_seq`, `skip_seq`, `.ite_true` / `.ite_false`, `.retv`, `WpD.whileInv`, `WpD.conseq`; `wp_steps` reports, as an info message, what the command it stopped at needs.

### Loops

`wp_while I` takes the invariant `I : State → Prop` (usually a `def inv (γ : GlobalState) (n : Int) (τ : State) : Prop`) and leaves four goals:

1. `init`: `I` holds at entry;
2. `guard`: the guard evaluates under `I` (`intro τ _; wp_eval` when it reads locals only);
3. `body`: from `I τ` and a true guard, the body derives `I` again (a return from inside the body owes the procedure's postcondition);
4. `exit`: from `I τ` and a false guard, the rest of the program.

For each variable touched by the loop, the invariant records its range, its relationships to other variables, the array facts (arrays read from the globals `γ` of the call, with `τ.glob = γ` where the loop writes no global), and the parameters' values. `wp_while_framed I` adds `Agree c σ τ` to each goal (what the body never writes is as at loop entry), so `I` need not repeat it. Use `argmax-rust`'s `inv` as the template; in its `body` and `exit` goals, `rintro ⟨γ', l⟩ ⟨hgl, …⟩ hg` names the state's parts and `obtain rfl : γ' = γ := hgl` puts the globals back.

### Tactics that work here

- `wp_eval [IsMax]` (or any `def` of the claim) unfolds it while evaluating; `wp_eval at hg hnv …` normalises hypotheses into the same form (`σ.loc x`, `σ.glob.vars g`, `σ.glob.arrs a`), so `omega` sees one atom per variable.
- Array reads normalise to `l[i]?.getD 0`; relate them to the guard's reads and close with `omega`.
- Because Mathlib is absent, `split_ifs` is unavailable: apply `by_cases` to each condition, or let `wp_if` split.
- Use `Int.max_eq_left` and `Int.max_eq_right`, rather than `max_eq_left`.
- For a `spec.post …` goal over concrete values, apply `simp only [spec]; decide`.
- When progress stops, run `trace_state` in a diagnostic attempt and examine the remaining goal. Never insert `sorry` into the checked file, since an incomplete attempt receives no verdict.

### Budget

Every `lake env lean` compile counts toward the budget of 25 for that semantics: each `Verify.lean` (or `Verify_<sem>.lean`) run and each differential-run Lean file (see `BREEZE.md`). Once 25 have passed without yielding a proof or refutation, terminate and report the applicable unproved outcome from `report-template.md` (**inconclusive**; under `sc` with no explicit `Reach` counterexample, **no counterexample found (not a search)**), supplying the nearest attempt and the obligation that would not close.
