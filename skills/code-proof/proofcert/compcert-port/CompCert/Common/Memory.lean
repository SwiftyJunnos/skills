/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Memory.v`, `common/Memtype.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Memory.v`, verbatim:

(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*          Sandrine Blazy, ENSIIE and INRIA Paris-Rocquencourt        *)
(*          with contributions from Andrew Appel, Rob Dockins,         *)
(*          and Gordon Stewart (Princeton University)                  *)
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

Original notice of CompCert 3.17 `common/Memtype.v`, verbatim:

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
import CompCert.Common.Memdata

/-!
# Port of `common/Memory.v` (and the `permission` / `perm_kind` types of
`common/Memtype.v`)

The memory state is CompCert's, verbatim minus the three proof fields of
`mkmem` (`access_max`, `nextblock_noaccess`, `contents_default`), which carry no
executable content:

```
Record mem' := mkmem {
  mem_contents : PMap.t (ZMap.t memval);
  mem_access   : PMap.t (Z -> perm_kind -> option permission);
  nextblock    : block;
  ... three invariants ...
}
```

`mem_access` really is a *function* per block in CompCert, and it stays one
here: `free` and `drop_perm` wrap the previous function in a new closure.  That
is exactly what CompCert's own extracted interpreter does.

The relational sections of `Memory.v` (`mem_inj`, `extends`, `inject`,
`unchanged_on` -- roughly 2 500 of its 4 592 lines) are compiler-correctness
machinery and are out of scope.
-/

namespace CompCert

/-- CompCert's `permission` (`Memtype.v`), ordered `Freeable > Writable >
    Readable > Nonempty`. -/
inductive Permission where
  | Freeable | Writable | Readable | Nonempty
  deriving Repr, DecidableEq, Inhabited

namespace Permission

/-- Rank in the permission order; `perm_order p q` iff `rank p <= rank q`. -/
def rank : Permission → Nat
  | Freeable => 0 | Writable => 1 | Readable => 2 | Nonempty => 3

/-- CompCert's `perm_order p1 p2`: `p1` grants at least `p2`. -/
@[inline] def order (p1 p2 : Permission) : Bool := p1.rank ≤ p2.rank

end Permission

/-- CompCert's `perm_kind`. -/
inductive PermKind where
  | Max | Cur
  deriving Repr, DecidableEq, Inhabited

/-- CompCert's `perm_order'`. -/
@[inline] def permOrder' (po : Option Permission) (p : Permission) : Bool :=
  match po with | some p' => Permission.order p' p | none => false

/-- CompCert's `mem`. -/
structure Mem where
  memContents : PMap (ZMap Memval)
  memAccess : PMap (Int → PermKind → Option Permission)
  nextblock : Block
  deriving Inhabited

namespace Mem

/-! ## Validity, permissions -/

@[inline] def validBlock (m : Mem) (b : Block) : Bool := b < m.nextblock

/-- CompCert's `Mem.perm`, as a decision (its `perm_dec`). -/
@[inline] def perm (m : Mem) (b : Block) (ofs : Int) (k : PermKind) (p : Permission) : Bool :=
  permOrder' (PMap.get b m.memAccess ofs k) p

/-- CompCert's `Mem.range_perm` / `range_perm_dec`. -/
def rangePerm (m : Mem) (b : Block) (lo hi : Int) (k : PermKind) (p : Permission) : Bool :=
  if h : lo < hi then perm m b lo k p && rangePerm m b (lo + 1) hi k p else true
termination_by (hi - lo).toNat
decreasing_by omega

/-- CompCert's `Mem.valid_access` / `valid_access_dec`. -/
@[inline] def validAccess (m : Mem) (chunk : MemoryChunk) (b : Block) (ofs : Int)
    (p : Permission) : Bool :=
  rangePerm m b ofs (ofs + chunk.size) .Cur p && zdivides chunk.align ofs

/-- CompCert's `Mem.valid_pointer`. -/
@[inline] def validPointer (m : Mem) (b : Block) (ofs : Int) : Bool :=
  perm m b ofs .Cur .Nonempty

/-- CompCert's `Mem.weak_valid_pointer`. -/
@[inline] def weakValidPointer (m : Mem) (b : Block) (ofs : Int) : Bool :=
  validPointer m b ofs || validPointer m b (ofs - 1)

/-! ## Construction, allocation, deallocation -/

/-- CompCert's `Mem.empty`.  Blocks are numbered from `1`. -/
def empty : Mem :=
  { memContents := PMap.init (ZMap.init .Undef)
    memAccess := PMap.init (fun _ _ => none)
    nextblock := 1 }

/-- CompCert's `Mem.alloc`.  Never fails: memory is infinite. -/
def alloc (m : Mem) (lo hi : Int) : Mem × Block :=
  let b := m.nextblock
  ({ memContents := PMap.set b (ZMap.init .Undef) m.memContents
     memAccess := PMap.set b
        (fun ofs _ => if lo ≤ ofs && ofs < hi then some .Freeable else none)
        m.memAccess
     nextblock := b + 1 }, b)

/-- CompCert's `Mem.unchecked_free`. -/
def uncheckedFree (m : Mem) (b : Block) (lo hi : Int) : Mem :=
  let old := PMap.get b m.memAccess
  let acc := fun ofs k => if lo ≤ ofs && ofs < hi then none else old ofs k
  { m with memAccess := PMap.set b acc m.memAccess }

/-- CompCert's `Mem.free`: requires `Freeable` on the whole range. -/
def free (m : Mem) (b : Block) (lo hi : Int) : Option Mem :=
  if rangePerm m b lo hi .Cur .Freeable then some (uncheckedFree m b lo hi) else none

/-- CompCert's `Mem.free_list`. -/
def freeList (m : Mem) : List (Block × Int × Int) → Option Mem
  | [] => some m
  | (b, lo, hi) :: l => match free m b lo hi with
                        | none => none
                        | some m' => freeList m' l

/-! ## Reads -/

/-- CompCert's `Mem.getN`. -/
def getN : Nat → Int → ZMap Memval → List Memval
  | 0, _, _ => []
  | n + 1, p, c => ZMap.get p c :: getN n (p + 1) c

/-- CompCert's `Mem.load`. -/
def load (chunk : MemoryChunk) (m : Mem) (b : Block) (ofs : Int) : Option Val :=
  if validAccess m chunk b ofs .Readable then
    some (decodeVal chunk (getN (sizeChunkNat chunk) ofs (PMap.get b m.memContents)))
  else none

/-- CompCert's `Mem.loadv`. -/
def loadv (chunk : MemoryChunk) (m : Mem) (addr : Val) : Option Val :=
  match addr with
  | .Vptr b ofs => load chunk m b (Ptrofs.unsigned ofs)
  | _ => none

/-- CompCert's `Mem.loadbytes`. -/
def loadbytes (m : Mem) (b : Block) (ofs n : Int) : Option (List Memval) :=
  if rangePerm m b ofs (ofs + n) .Cur .Readable then
    some (getN n.toNat ofs (PMap.get b m.memContents))
  else none

/-! ## Writes -/

/-- CompCert's `Mem.setN`. -/
def setN : List Memval → Int → ZMap Memval → ZMap Memval
  | [], _, c => c
  | v :: vl, p, c => setN vl (p + 1) (ZMap.set p v c)

/-- CompCert's `Mem.store`. -/
def store (chunk : MemoryChunk) (m : Mem) (b : Block) (ofs : Int) (v : Val) : Option Mem :=
  if validAccess m chunk b ofs .Writable then
    some { m with memContents :=
             PMap.set b (setN (encodeVal chunk v) ofs (PMap.get b m.memContents)) m.memContents }
  else none

/-- CompCert's `Mem.storev`. -/
def storev (chunk : MemoryChunk) (m : Mem) (addr v : Val) : Option Mem :=
  match addr with
  | .Vptr b ofs => store chunk m b (Ptrofs.unsigned ofs) v
  | _ => none

/-- CompCert's `Mem.storebytes`. -/
def storebytes (m : Mem) (b : Block) (ofs : Int) (bytes : List Memval) : Option Mem :=
  if rangePerm m b ofs (ofs + (bytes.length : Int)) .Cur .Writable then
    some { m with memContents :=
             PMap.set b (setN bytes ofs (PMap.get b m.memContents)) m.memContents }
  else none

/-- CompCert's `Mem.drop_perm`. -/
def dropPerm (m : Mem) (b : Block) (lo hi : Int) (p : Permission) : Option Mem :=
  if rangePerm m b lo hi .Cur .Freeable then
    let old := PMap.get b m.memAccess
    let acc := fun ofs k => if lo ≤ ofs && ofs < hi then some p else old ofs k
    some { m with memAccess := PMap.set b acc m.memAccess }
  else none

end Mem

end CompCert
