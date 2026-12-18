# Interpreting the archived examples

Earlier executions remain stored in the example and demo directories, together with their inputs, frozen encoding, ledger, and report. They can illustrate proof techniques, but they do not serve as current report templates nor demonstrate that this cleanup repeated their native validations. Fresh reports should be created from `report-template.md`.

## Positive examples

Initial assertions in `max3-python`, `argmax-rust`, and the factorial demonstration concern characteristics of the **encoding**. Extending those assertions to the source depends on the ledger's stated domain, semantics, effects, and correspondence argument, which the Lean theorem itself does not establish. Older wording such as "exact translation" does not eliminate any of those prerequisites.

- **Factorial:** Its model assumes an unlimited stack. The report's "13 frames cannot run out in practice" does not prove a guarantee for the source stack. The recorded native check validates C output against arithmetic rather than comparing the encoding directly to C, and the report frames it as a sanity check. Preserve both that limitation and the still-unproved termination bound.
- **Max3:** The recorded comparison produced no Python exception. The claim that Python "can raise nothing here" offers no proof covering resource exhaustion or inputs beyond the modelled integer domain.
- **Argmax:** Its recorded theorem presupposes a non-empty slice plus encoding correspondence. The native comparison exercises only the recorded cases and does not encompass every production compiler, caller, or runtime condition.

## Counterexamples

- **Slot:** The report states plainly that the comparative native-run check did not execute. The proof relies on hash residue 8, while the recorded first replay exercised residue 9; residue 8 is separately identified by an input under the recorded Python version and seed. Those two should not be merged into a single witness, nor should any claim be made that a comparative check ran. The sentence "one in five, whatever the seed" lacks a recorded distribution argument to support it.
- **Sum and slot:** Any historical suggested fix remains a proposal, not proof that the fix was checked and not authorization to alter the original source. Past replay observations likewise cannot show that a later execution meets present-day approval, isolation, or detector requirements.

When making a new claim, retain provenance for the original source, the precise admissible witness with its observed behaviour, the detector and build configuration actually used, any failed or missing checks, and the limits of the encoding and semantics. Archived evidence must not be rewritten to imply that it is current.
