-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

/-
  Surface notation for concurrent programs (untrusted: every notation
  unfolds to `LHLConc/Syntax.lean`), in the style of `LHL/Notation.lean`,
  whose expression, command and state notation it reuses:

  * a sequential command is a concurrent one through the embedding
    `Cmd.toC` (`LHLConc/Syntax.lean`): `CMD c`, or the coercion
    `Cmd → CCmd` (so `"x" ::= V "x" + 1 ;;; c` reads as expected); `CMD`
    of a basic command is the `basic` leaf, of `c₁ ;; c₂`, `IF`, `WHILE`
    the concurrent `seq`, `ite`, `whileDo`;
  * `c₁ ;;; c₂` (concurrent sequence), `c₁ ∥ c₂` (parallel),
    `CIF b c₁ c₂`, `CWHEN b c`, `CWHILE b c`, `ATOMIC c`, `AWAIT b c`,
    `cblock [c₁, …]`;
  * locks on a global scalar (`0` free, `1` held): `LOCK m`, an
    `AWAIT (G m ==? 0) (G m ::= 1)`, and `UNLOCK m`, a `G m ::= 0`.

  Precedences: `;;` (20) binds tighter than `∥` (19), which binds
  tighter than `;;;` (18): `a ;; b ;;; l ∥ r` is
  `(a ;; b) ;;; (l ∥ r)`.
-/
import LHL.Notation
import LHLConc.Syntax

namespace LHL.Conc

open LHL

instance : Coe Cmd CCmd := ⟨Cmd.toC⟩

abbrev CMD (c : Cmd) : CCmd := c.toC
abbrev CIF (b : BExpr) (c₁ c₂ : CCmd) : CCmd := .ite b c₁ c₂
abbrev CWHEN (b : BExpr) (c : CCmd) : CCmd := .ite b c (.basic .skip)
abbrev CWHILE (b : BExpr) (c : CCmd) : CCmd := .whileDo b c
abbrev ATOMIC (c : Cmd) : CCmd := .atomic c
abbrev AWAIT (b : BExpr) (c : Cmd) : CCmd := .await b c

/-- Take the lock `m`: wait until it is free (`0`), and set it (`1`) in
    the same step. -/
abbrev LOCK (m : GVar) : CCmd := .await (.intCmp .eq (.gvar m) (.lit 0)) (.gassign m (.lit 1))

/-- Release the lock `m`. -/
abbrev UNLOCK (m : GVar) : CCmd := .basic (.gassign m (.lit 0))

infixr:18 " ;;; " => CCmd.seq
infixr:19 " ∥ " => CCmd.par

/-- A concurrent sequence from a list; `cblock []` is `skip`. -/
def cblock : List CCmd → CCmd
  | [] => .basic .skip
  | [c] => c
  | c :: cs => .seq c (cblock cs)

end LHL.Conc
