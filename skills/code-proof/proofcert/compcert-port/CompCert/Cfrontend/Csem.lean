/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`cfrontend/Csem.v` of CompCert 3.17.

Original notice of CompCert 3.17 `cfrontend/Csem.v`, verbatim:

(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the GNU Lesser General Public License as        *)
(*  published by the Free Software Foundation, either version 2.1 of   *)
(*  the License, or  (at your option) any later version.               *)
(*  This file is also distributed under the terms of the               *)
(*  INRIA Non-Commercial License Agreement.                            *)
(*                                                                     *)
(* *********************************************************************)

MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file was translated from Coq into Lean 4
and modified (adapted to Lean 4, with definitions and proofs added or changed for the port) for
the CompCert port of the development repository of this package; changes made
from 2026-08-31 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Cfrontend.Csyntax
import CompCert.Common.Senv

/-!
# Port of the *definitions* of `cfrontend/Csem.v`

`Csem.v` is the relational small-step semantics of CompCert C: `lred`, `rred`,
`callred`, `context`, `imm_safe`, `estep`, `sstep`.  Those are inductive
predicates with no executable content -- `Cexec` is precisely the executable
counterpart, and it is what we port.

What `Cexec` *does* need from `Csem` is the data: the global and local
environments, continuations, machine states, and the pure functions
`select_switch`, `seq_of_labeled_statement`, `blocks_of_env`, `call_cont`,
`find_label`.  That is what this file contains.
-/

namespace CompCert

/-- CompCert's `Csem.genv`: a `Genv` plus the composite environment. -/
structure CGenv where
  genvGenv : Genv CFundefC CType
  genvCenv : CompositeEnv

/-- External calls observe only the symbol view of a C global environment. -/
instance : Coe CGenv Senv where
  coe ge := Genv.toSenv ge.genvGenv

def globalenvC (p : CsyntaxProgram) : CGenv :=
  { genvGenv := Genv.globalenv p.toProgram, genvCenv := p.progCompEnv }

/-- CompCert's `env`: local variable -> (block, type). -/
abbrev CEnv := PTree (Block × CType)

def emptyEnv : CEnv := PTree.empty

/-! ## Blocks of the local environment -/

def blockOfBinding (ge : CGenv) : Ident × (Block × CType) → Block × Int × Int
  | (_, (b, ty)) => (b, 0, sizeof ge.genvCenv ty)

def blocksOfEnv (ge : CGenv) (e : CEnv) : List (Block × Int × Int) :=
  e.elements.map (blockOfBinding ge)

/-! ## `switch` selection -/

def selectSwitchDefault : LabeledStatements → LabeledStatements
  | .LSnil => .LSnil
  | sl@(.LScons none _ _) => sl
  | .LScons (some _) _ sl' => selectSwitchDefault sl'

def selectSwitchCase (n : Int) : LabeledStatements → Option LabeledStatements
  | .LSnil => none
  | .LScons none _ sl' => selectSwitchCase n sl'
  | sl@(.LScons (some c) _ sl') => if c == n then some sl else selectSwitchCase n sl'

def selectSwitch (n : Int) (sl : LabeledStatements) : LabeledStatements :=
  match selectSwitchCase n sl with
  | some sl' => sl'
  | none => selectSwitchDefault sl

def seqOfLabeledStatement : LabeledStatements → Statement
  | .LSnil => .Sskip
  | .LScons _ s sl' => .Ssequence s (seqOfLabeledStatement sl')

/-! ## Continuations and states -/

/-- CompCert's `kind`: whether a subexpression is in l-value or r-value
    position. -/
inductive Kind where
  | LV | RV
  deriving Repr, DecidableEq, Inhabited

/-- CompCert's `cont`. -/
inductive Cont where
  | Kstop
  | Kdo (k : Cont)
  | Kseq (s : Statement) (k : Cont)
  | Kifthenelse (s1 s2 : Statement) (k : Cont)
  | Kwhile1 (r : Expr) (s : Statement) (k : Cont)
  | Kwhile2 (r : Expr) (s : Statement) (k : Cont)
  | Kdowhile1 (r : Expr) (s : Statement) (k : Cont)
  | Kdowhile2 (r : Expr) (s : Statement) (k : Cont)
  | Kfor2 (e2 : Expr) (s3 : Statement) (s : Statement) (k : Cont)
  | Kfor3 (e2 : Expr) (s3 : Statement) (s : Statement) (k : Cont)
  | Kfor4 (e2 : Expr) (s3 : Statement) (s : Statement) (k : Cont)
  | Kswitch1 (ls : LabeledStatements) (k : Cont)
  | Kswitch2 (k : Cont)
  | Kreturn (k : Cont)
  /-- Return into the caller: its function, local environment, the evaluation
      context of the call, and the type of the call expression. -/
  | Kcall (f : Function) (e : CEnv) (C : Expr → Expr) (ty : CType) (k : Cont)

instance : Inhabited Cont := ⟨.Kstop⟩

/-- CompCert's `call_cont`: pop continuations up to the enclosing call. -/
def callCont : Cont → Cont
  | .Kstop => .Kstop
  | .Kdo k => k
  | .Kseq _ k => callCont k
  | .Kifthenelse _ _ k => callCont k
  | .Kwhile1 _ _ k => callCont k
  | .Kwhile2 _ _ k => callCont k
  | .Kdowhile1 _ _ k => callCont k
  | .Kdowhile2 _ _ k => callCont k
  | .Kfor2 _ _ _ k => callCont k
  | .Kfor3 _ _ _ k => callCont k
  | .Kfor4 _ _ _ k => callCont k
  | .Kswitch1 _ k => callCont k
  | .Kswitch2 k => callCont k
  | .Kreturn k => callCont k
  | k@(.Kcall _ _ _ _ _) => k

def isCallCont : Cont → Bool
  | .Kstop => true
  | .Kcall _ _ _ _ _ => true
  | _ => false

/-- CompCert's `state`. -/
inductive CState where
  | State (f : Function) (s : Statement) (k : Cont) (e : CEnv) (m : Mem)
  | ExprState (f : Function) (r : Expr) (k : Cont) (e : CEnv) (m : Mem)
  | Callstate (fd : CFundefC) (args : List Val) (k : Cont) (m : Mem)
  | Returnstate (res : Val) (k : Cont) (m : Mem)
  | Stuckstate

instance : Inhabited CState := ⟨.Stuckstate⟩

/-! ## `goto` -/

mutual

/-- CompCert's `find_label`. -/
def findLabel (lbl : Label) (s : Statement) (k : Cont) : Option (Statement × Cont) :=
  match s with
  | .Ssequence s1 s2 =>
      match findLabel lbl s1 (.Kseq s2 k) with
      | some sk => some sk
      | none => findLabel lbl s2 k
  | .Sifthenelse _ s1 s2 =>
      match findLabel lbl s1 k with
      | some sk => some sk
      | none => findLabel lbl s2 k
  | .Swhile a s1 => findLabel lbl s1 (.Kwhile2 a s1 k)
  | .Sdowhile a s1 => findLabel lbl s1 (.Kdowhile1 a s1 k)
  | .Sfor a1 a2 a3 s1 =>
      match findLabel lbl a1 (.Kseq (.Sfor .Sskip a2 a3 s1) k) with
      | some sk => some sk
      | none =>
          match findLabel lbl s1 (.Kfor3 a2 a3 s1 k) with
          | some sk => some sk
          | none => findLabel lbl a3 (.Kfor4 a2 a3 s1 k)
  | .Sswitch _ sl => findLabelLs lbl sl (.Kswitch2 k)
  | .Slabel lbl' s' => if lbl == lbl' then some (s', k) else findLabel lbl s' k
  | _ => none

/-- CompCert's `find_label_ls`. -/
def findLabelLs (lbl : Label) (sl : LabeledStatements) (k : Cont) :
    Option (Statement × Cont) :=
  match sl with
  | .LSnil => none
  | .LScons _ s sl' =>
      match findLabel lbl s (.Kseq (seqOfLabeledStatement sl') k) with
      | some sk => some sk
      | none => findLabelLs lbl sl' k

end

end CompCert
