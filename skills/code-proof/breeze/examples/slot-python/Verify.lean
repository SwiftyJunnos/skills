/-
Worked example: `slot.py`, where a `havoc` is resolved by the
refutation through the interpreter's oracle list.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Sound
import LHL.Interp.Entry

namespace Breeze.Examples.Slot

open LHL LHL.Interp

/-! ## Encoding

The while language has no counterpart for `hash(name)`, so it becomes
`HAVOC "h"` (ledger: over; Python's hash is a 64-bit integer, and any
integer is allowed here).  `name` is consulted only via `hash`, hence
it vanishes from the model.  `abs` is expressed with an `IF`; `% 10`
with a positive divisor coincides exactly with Python's `%` (Euclidean
and floor division agree there).  `TABLE` is a global array that the
harness populates, following the module's import-time behaviour. -/

def slot : Proc where
  params := []
  locals := ["h"]
  body :=
    HAVOC "h" ;;
    WHEN (V "h" <? 0) ("h" ::= 0 - V "h") ;;
    RETURN (A "TABLE" (V "h" % 10))

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "TABLE" ⟦0⟧ ::= 3 ;;
    "TABLE" ⟦1⟧ ::= 1 ;;
    "TABLE" ⟦2⟧ ::= 4 ;;
    "TABLE" ⟦3⟧ ::= 1 ;;
    "TABLE" ⟦4⟧ ::= 5 ;;
    "TABLE" ⟦5⟧ ::= 9 ;;
    "TABLE" ⟦6⟧ ::= 2 ;;
    "TABLE" ⟦7⟧ ::= 6 ;;
    "t" ::= CALL "slot" [] ;;
    G "r" ::= V "t"

def prog : Program where
  ints := ["r"]
  arrays := [("TABLE", 8)]
  procs := [("main", main), ("slot", slot)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

"Return the TABLE entry that name hashes to": the run must not fault,
and `r` must be one of the table's entries. -/

def spec : Spec where
  pre := fun _ => True
  post := fun _ e => e.state.gv "r" ∈ [3, 1, 4, 1, 5, 9, 2, 6]

/-! ## Refutation

The reference interpreter `run` takes each `havoc`'s value from its
oracle list `hs`.  Taking `h = 8` makes the read `TABLE[8]`, which is
out of bounds.  The witness is a hash value, not a name: the report
must replay it natively. -/

example : runMain prog 100 (mkEntry prog (vals []) (arrs [])) [8] =
    .done (.error .readOutOfBounds, []) := rfl

theorem slot_not_ok : ¬ Holds spec prog :=
  not_holds_of_runMain_error (n := 100) (hs := [8]) (hs' := []) (k := .readOutOfBounds)
    (gv := vals []) (contents := arrs []) rfl trivial rfl

end Breeze.Examples.Slot
