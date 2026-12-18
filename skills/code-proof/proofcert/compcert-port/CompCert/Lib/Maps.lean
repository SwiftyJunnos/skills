/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`lib/Maps.v` of CompCert 3.17.

Original notice of CompCert 3.17 `lib/Maps.v`, verbatim:

(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*     Xavier Leroy and Damien Doligez, INRIA Paris-Rocquencourt       *)
(*     Andrew W. Appel, Princeton University                           *)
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
import CompCert.Lib.Coqlib

/-!
# Port of `lib/Maps.v`

CompCert 3.17 uses a *canonical* radix tree (seven constructors `Node001` ...
`Node111`) whose sole purpose is extensionality -- a proof property.  For a
definitions-only port we use the classical three-constructor radix tree
(`Leaf | Node l o r`, CompCert's own representation up to 3.8), which has the
same `get` / `set` / `remove` behaviour and, importantly, the same `elements`
order: the in-order traversal below reproduces `xelements` exactly.

`positive` is represented as a `Nat` that is always `>= 1`, with the usual
decomposition `1` / `2q` (`xO`) / `2q+1` (`xI`).  Since `Nat` has a `0` that
`positive` does not, `get` / `set` / `remove` treat the key `0` as absent
rather than as an alias of the root; see `get`.
-/

namespace CompCert

/-- Coq's `positive`, represented as a `Nat` that is always `>= 1`. -/
abbrev Positive := Nat

/-- CompCert's `PTree.t`: a finite map from `positive`. -/
inductive PTree (A : Type) where
  | Leaf : PTree A
  | Node : PTree A → Option A → PTree A → PTree A
  deriving Inhabited

namespace PTree

variable {A B C : Type}

@[inline] def empty : PTree A := .Leaf

/-- Structural recursion on the tree, so no termination obligation.

    The key `0` is *not* a `positive` and is treated as absent: Coq's `positive`
    starts at `1`, so without the guard the keys `0` and `1` would land in the
    same slot (the root) and `Genv.find_invert_symbol` would be false at `0`.
    No key the interpreter ever builds is `0` -- identifiers are `Camlcoq`
    atoms, blocks are numbered from `1`, and `ZIndexed.index` maps `0` to `1` --
    so this changes no observable behaviour; it removes an unfaithfulness that
    the differential tests cannot see. -/
def get (p : Positive) (m : PTree A) : Option A :=
  match m with
  | .Leaf => none
  | .Node l o r =>
      if p ≤ 1 then (if p == 0 then none else o)
      else if p % 2 == 0 then get (p / 2) l else get (p / 2) r

-- `h` is unused in the body but is what discharges the termination obligation.
set_option linter.unusedVariables false in
def set (p : Positive) (v : A) (m : PTree A) : PTree A :=
  if h : p ≤ 1 then
    if p == 0 then m
    else match m with
      | .Leaf => .Node .Leaf (some v) .Leaf
      | .Node l _ r => .Node l (some v) r
  else
    match m with
    | .Leaf =>
        if p % 2 == 0 then .Node (set (p / 2) v .Leaf) none .Leaf
        else .Node .Leaf none (set (p / 2) v .Leaf)
    | .Node l o r =>
        if p % 2 == 0 then .Node (set (p / 2) v l) o r
        else .Node l o (set (p / 2) v r)
termination_by p
-- `simp only [Positive]` unfolds the abbreviation so that `omega` sees `h : 2 <= p`.
decreasing_by all_goals (simp only [Positive] at *; omega)

def remove (p : Positive) (m : PTree A) : PTree A :=
  match m with
  | .Leaf => .Leaf
  | .Node l o r =>
      if p ≤ 1 then (if p == 0 then .Node l o r else .Node l none r)
      else if p % 2 == 0 then .Node (remove (p / 2) l) o r
      else .Node l o (remove (p / 2) r)

/-- In-order traversal.  `mask = 2^depth` and `acc` holds the bits consumed so
    far, so the key of a node at depth `k` reached by bits `b0..b(k-1)` is
    `2^k + sum b_i 2^i` -- exactly CompCert's `xelements`. -/
def xelements (m : PTree A) (mask acc : Nat) (k : List (Positive × A)) :
    List (Positive × A) :=
  match m with
  | .Leaf => k
  | .Node l o r =>
      let tail := xelements r (2 * mask) (acc + mask) k
      let mid := match o with | none => tail | some x => (mask + acc, x) :: tail
      xelements l (2 * mask) acc mid

/-- CompCert's `PTree.elements`. -/
@[inline] def elements (m : PTree A) : List (Positive × A) := xelements m 1 0 []

/-- CompCert's `PTree.fold`, over `elements` in the same order. -/
@[inline] def fold (f : B → Positive → A → B) (m : PTree A) (init : B) : B :=
  (elements m).foldl (fun acc (k, v) => f acc k v) init

/-- CompCert's `PTree.fold1` (fold ignoring keys). -/
@[inline] def fold1 (f : B → A → B) (m : PTree A) (init : B) : B :=
  (elements m).foldl (fun acc (_, v) => f acc v) init

/-- CompCert's `PTree.map1`. -/
def map1 (f : A → B) : PTree A → PTree B
  | .Leaf => .Leaf
  | .Node l o r => .Node (map1 f l) (o.map f) (map1 f r)

def xmap (f : Positive → A → B) (m : PTree A) (mask acc : Nat) : PTree B :=
  match m with
  | .Leaf => .Leaf
  | .Node l o r =>
      .Node (xmap f l (2 * mask) acc) (o.map (f (mask + acc)))
            (xmap f r (2 * mask) (acc + mask))

/-- CompCert's `PTree.map`. -/
@[inline] def map (f : Positive → A → B) (m : PTree A) : PTree B := xmap f m 1 0

/-- CompCert's `PTree.set_all` idiom: build a tree from an association list. -/
def ofList (l : List (Positive × A)) : PTree A :=
  l.foldl (fun m (k, v) => set k v m) empty

instance : EmptyCollection (PTree A) := ⟨empty⟩

end PTree

/-! ## `PMap`: total maps over `positive`, with a default value. -/

/-- CompCert's `PMap.t A`, a default plus a partial map. -/
structure PMap (A : Type) where
  default : A
  tree : PTree A
  deriving Inhabited

namespace PMap

variable {A B : Type}

@[inline] def init (x : A) : PMap A := ⟨x, PTree.empty⟩
@[inline] def get (p : Positive) (m : PMap A) : A := (m.tree.get p).getD m.default
@[inline] def set (p : Positive) (v : A) (m : PMap A) : PMap A := ⟨m.default, m.tree.set p v⟩
@[inline] def map (f : A → B) (m : PMap A) : PMap B := ⟨f m.default, m.tree.map1 f⟩

end PMap

/-! ## `ZMap`: total maps over `Z`, via `ZIndexed.index`. -/

/-- CompCert's `ZIndexed.index : Z -> positive`. -/
@[inline] def zIndex (z : Int) : Positive :=
  if z == 0 then 1
  else if z > 0 then 2 * z.toNat
  else 2 * (-z).toNat + 1

/-- CompCert's `ZMap.t A`. -/
abbrev ZMap (A : Type) := PMap A

namespace ZMap

variable {A B : Type}

@[inline] def init (x : A) : ZMap A := PMap.init x
@[inline] def get (z : Int) (m : ZMap A) : A := PMap.get (zIndex z) m
@[inline] def set (z : Int) (v : A) (m : ZMap A) : ZMap A := PMap.set (zIndex z) v m
@[inline] def map (f : A → B) (m : ZMap A) : ZMap B := PMap.map f m

end ZMap

end CompCert
