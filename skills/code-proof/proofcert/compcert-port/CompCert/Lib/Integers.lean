/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`lib/Integers.v` of CompCert 3.17.

Original notice of CompCert 3.17 `lib/Integers.v`, verbatim:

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
import CompCert.Lib.Coqlib
import CompCert.Lib.Archi

/-!
# Port of `lib/Integers.v`

CompCert defines machine integers with a functor `Make(WS: WORDSIZE)` producing
modules `Byte`, `Int` (32 bits), `Int64`, `Ptrofs`, each with its own type
`{ intval : Z // 0 <= intval < 2^wordsize }`.

Lean already has exactly that type, `BitVec w`, so instead of four copies we
keep **one** namespace `CompCert.Wrd` of operations on `BitVec w` and let the
width index do the work of the functor.  The correspondence is:

| CompCert   | here          |
|------------|---------------|
| `Byte.t`   | `Byte  = BitVec 8`  |
| `Int.int`  | `I32   = BitVec 32` |
| `Int64.int`| `I64   = BitVec 64` |
| `Ptrofs.int` | `Ptrofs = BitVec 64` (because `Archi.ptr64 = true`) |
| `Int.add x y` | `Wrd.add x y` |
| `Int64.repr z` | `Wrd.repr 64 z` |

Caveat, recorded on purpose: with `Archi.ptr64 = true`, `Ptrofs` and `I64` are
*definitionally equal* here, whereas CompCert keeps them apart.  For a
definitions-only port this only costs us a type-level guardrail; the `Ptrofs.*`
wrappers at the bottom of the file exist so that ported code still reads like
the original.

Every operation is defined the CompCert way -- compute in `Int`, then `repr`
(i.e. reduce modulo `2^w`) -- except where a native `BitVec` operation is
visibly the same function.  Shifts are guarded against shift amounts `>= w`,
which Coq's `Z.shiftl` handles gracefully but which would allocate absurdly
large integers here.
-/

namespace CompCert

/-- CompCert's machine integers of width `w`, i.e. `Integers.Make(WS).int`. -/
abbrev Wrd (w : Nat) := BitVec w

abbrev Byte := Wrd 8
abbrev I32 := Wrd 32
abbrev I64 := Wrd 64

/-- CompCert's `comparison` (from `Coqlib`/`Integers`). -/
inductive Comparison where
  | Ceq | Cne | Clt | Cle | Cgt | Cge
  deriving Repr, DecidableEq, Inhabited

namespace Comparison

/-- CompCert's `negate_comparison`. -/
def negate : Comparison → Comparison
  | Ceq => Cne | Cne => Ceq | Clt => Cge | Cle => Cgt | Cgt => Cle | Cge => Clt

/-- CompCert's `swap_comparison`. -/
def swap : Comparison → Comparison
  | Ceq => Ceq | Cne => Cne | Clt => Cgt | Cle => Cge | Cgt => Clt | Cge => Cle

end Comparison

namespace Wrd

variable {w : Nat}

/-! ## Constants and conversions -/

@[inline] def zwordsize (w : Nat) : Int := (w : Int)
@[inline] def modulus (w : Nat) : Int := twoPowerNat w
@[inline] def halfModulus (w : Nat) : Int := zdiv (modulus w) 2
@[inline] def maxUnsigned (w : Nat) : Int := modulus w - 1
@[inline] def maxSigned (w : Nat) : Int := halfModulus w - 1
@[inline] def minSigned (w : Nat) : Int := - halfModulus w

/-- CompCert's `repr`: reduce a `Z` modulo `2^w`. -/
@[inline] def repr (w : Nat) (z : Int) : Wrd w := BitVec.ofInt w z

/-- CompCert's `unsigned`. -/
@[inline] def unsigned (x : Wrd w) : Int := (x.toNat : Int)

/-- CompCert's `signed`. -/
@[inline] def signed (x : Wrd w) : Int := x.toInt

@[inline] def zero : Wrd w := 0
@[inline] def one : Wrd w := 1
@[inline] def mone : Wrd w := BitVec.allOnes w
@[inline] def iwordsize (w : Nat) : Wrd w := repr w (zwordsize w)

/-! ## Arithmetic -/

@[inline] def neg (x : Wrd w) : Wrd w := -x
@[inline] def add (x y : Wrd w) : Wrd w := x + y
@[inline] def sub (x y : Wrd w) : Wrd w := x - y
@[inline] def mul (x y : Wrd w) : Wrd w := x * y

/-- `divs x y = repr (Z.quot (signed x) (signed y))`: truncating signed division.
    Mirrors CompCert including the `min_signed / -1` wrap-around. -/
@[inline] def divs (x y : Wrd w) : Wrd w := repr w (zquot (signed x) (signed y))
/-- `mods x y = repr (Z.rem (signed x) (signed y))`. -/
@[inline] def mods (x y : Wrd w) : Wrd w := repr w (zrem (signed x) (signed y))
/-- `divu x y = repr (unsigned x / unsigned y)`; division by zero yields `0`,
    as in Coq. -/
@[inline] def divu (x y : Wrd w) : Wrd w := repr w (zdiv (unsigned x) (unsigned y))
/-- `modu x y = repr (unsigned x mod unsigned y)`; `x mod 0 = x`, as in Coq. -/
@[inline] def modu (x y : Wrd w) : Wrd w :=
  if unsigned y == 0 then x else repr w (zmod (unsigned x) (unsigned y))

/-! ## Bitwise operations

`and`/`or`/`xor` on the `unsigned` representatives followed by `repr` is exactly
bitwise `BitVec` operation on `w` bits. -/

@[inline] def and (x y : Wrd w) : Wrd w := x &&& y
@[inline] def or (x y : Wrd w) : Wrd w := x ||| y
@[inline] def xor (x y : Wrd w) : Wrd w := x ^^^ y
@[inline] def not (x : Wrd w) : Wrd w := xor x mone

/-! ## Shifts and rotates -/

@[inline] def shl (x y : Wrd w) : Wrd w :=
  let n := y.toNat
  if n ≥ w then zero else x <<< n

@[inline] def shru (x y : Wrd w) : Wrd w :=
  let n := y.toNat
  if n ≥ w then zero else x >>> n

@[inline] def shr (x y : Wrd w) : Wrd w :=
  let n := y.toNat
  if n ≥ w then (if signed x < 0 then mone else zero)
  else BitVec.sshiftRight x n

def rol (x y : Wrd w) : Wrd w :=
  if w == 0 then x else
  let n := y.toNat % w
  if n == 0 then x else (x <<< n) ||| (x >>> (w - n))

def ror (x y : Wrd w) : Wrd w :=
  if w == 0 then x else
  let n := y.toNat % w
  if n == 0 then x else (x >>> n) ||| (x <<< (w - n))

@[inline] def rolm (x a m : Wrd w) : Wrd w := and (rol x a) m

/-- Signed division by a power of two, rounding towards zero. -/
@[inline] def shrx (x y : Wrd w) : Wrd w := divs x (shl one y)

/-! ## High halves of multiplication -/

@[inline] def mulhu (x y : Wrd w) : Wrd w :=
  repr w (zdiv (unsigned x * unsigned y) (modulus w))
@[inline] def mulhs (x y : Wrd w) : Wrd w :=
  repr w (zdiv (signed x * signed y) (modulus w))

/-! ## Comparisons -/

@[inline] def eq (x y : Wrd w) : Bool := x == y
@[inline] def lt (x y : Wrd w) : Bool := signed x < signed y
@[inline] def ltu (x y : Wrd w) : Bool := unsigned x < unsigned y

def cmp (c : Comparison) (x y : Wrd w) : Bool :=
  match c with
  | .Ceq => eq x y
  | .Cne => !(eq x y)
  | .Clt => lt x y
  | .Cle => !(lt y x)
  | .Cgt => lt y x
  | .Cge => !(lt x y)

def cmpu (c : Comparison) (x y : Wrd w) : Bool :=
  match c with
  | .Ceq => eq x y
  | .Cne => !(eq x y)
  | .Clt => ltu x y
  | .Cle => !(ltu y x)
  | .Cgt => ltu y x
  | .Cge => !(ltu x y)

/-! ## Zero and sign extension

`Zzero_ext n x` keeps the low `n` bits of `x`; `Zsign_ext n x` keeps them and
replicates bit `n-1`.  Both are given here for `n : Int` because CompCert's
`Cop` passes the C bit-field / integer-kind sizes as `Z`. -/

def zeroExt (n : Int) (x : Wrd w) : Wrd w :=
  if n ≤ 0 then zero
  else repr w (zmod (unsigned x) (twoPowerNat n.toNat))

def signExt (n : Int) (x : Wrd w) : Wrd w :=
  if n ≤ 0 then zero
  else
    let k := n.toNat
    let m := twoPowerNat k
    let v := zmod (unsigned x) m
    repr w (if v ≥ zdiv m 2 then v - m else v)

/-! ## Width changes -/

/-- CompCert's `Int64.loword` / narrowing `repr (unsigned x)`. -/
@[inline] def lowOf (w' : Nat) (x : Wrd w) : Wrd w' := repr w' (unsigned x)
/-- Zero-extending widening, i.e. `Int64.of_intu`. -/
@[inline] def zeroExtendTo (w' : Nat) (x : Wrd w) : Wrd w' := repr w' (unsigned x)
/-- Sign-extending widening, i.e. `Int64.of_ints`. -/
@[inline] def signExtendTo (w' : Nat) (x : Wrd w) : Wrd w' := repr w' (signed x)

/-- CompCert's `Int64.hiword`. -/
@[inline] def hiword (x : I64) : I32 := repr 32 (unsigned (shru x (repr 64 32)))
/-- CompCert's `Int64.loword`. -/
@[inline] def loword (x : I64) : I32 := repr 32 (unsigned x)
/-- CompCert's `Int64.ofwords`. -/
@[inline] def ofwords (hi lo : I32) : I64 :=
  or (shl (repr 64 (unsigned hi)) (repr 64 32)) (repr 64 (unsigned lo))

/-! ## Bitfield extraction and insertion -/

@[inline] def unsignedBitfieldExtract (pos width : Int) (n : Wrd w) : Wrd w :=
  zeroExt width (shru n (repr w pos))

@[inline] def signedBitfieldExtract (pos width : Int) (n : Wrd w) : Wrd w :=
  signExt width (shru n (repr w pos))

def bitfieldInsert (pos width : Int) (n p : Wrd w) : Wrd w :=
  let mask := shl (repr w (twoPowerNat width.toNat - 1)) (repr w pos)
  or (shl (zeroExt width p) (repr w pos)) (and n (not mask))

/-- CompCert's `Z_is_power2` lifted: `is_power2 x = Some i` when `x = 2^i`. -/
def isPower2 (x : Wrd w) : Option (Wrd w) :=
  let n := x.toNat
  if n != 0 && n &&& (n - 1) == 0 then some (repr w (n.log2 : Int)) else none

end Wrd

/-! ## `Ptrofs`

`Archi.ptr64 = true`, so pointer offsets are 64-bit.  These wrappers keep ported
code readable; they are the `Ptrofs.*` of CompCert. -/

abbrev Ptrofs := Wrd 64

namespace Ptrofs

@[inline] def wordsize : Nat := 64
@[inline] def zero : Ptrofs := 0
@[inline] def one : Ptrofs := 1
@[inline] def repr (z : Int) : Ptrofs := Wrd.repr 64 z
@[inline] def unsigned (x : Ptrofs) : Int := Wrd.unsigned x
@[inline] def signed (x : Ptrofs) : Int := Wrd.signed x
@[inline] def maxUnsigned : Int := Wrd.maxUnsigned 64
@[inline] def maxSigned : Int := Wrd.maxSigned 64
@[inline] def minSigned : Int := Wrd.minSigned 64

@[inline] def add (x y : Ptrofs) : Ptrofs := Wrd.add x y
@[inline] def sub (x y : Ptrofs) : Ptrofs := Wrd.sub x y
@[inline] def mul (x y : Ptrofs) : Ptrofs := Wrd.mul x y
@[inline] def neg (x : Ptrofs) : Ptrofs := Wrd.neg x
@[inline] def eq (x y : Ptrofs) : Bool := Wrd.eq x y
@[inline] def ltu (x y : Ptrofs) : Bool := Wrd.ltu x y
@[inline] def cmpu (c : Comparison) (x y : Ptrofs) : Bool := Wrd.cmpu c x y

/-- `Ptrofs.of_int`, zero-extending a 32-bit int (`of_intu` is the same). -/
@[inline] def ofInt (x : I32) : Ptrofs := Wrd.repr 64 (Wrd.unsigned x)
@[inline] def ofIntu (x : I32) : Ptrofs := ofInt x
/-- `Ptrofs.of_ints`, sign-extending a 32-bit int. -/
@[inline] def ofInts (x : I32) : Ptrofs := Wrd.repr 64 (Wrd.signed x)
/-- `Ptrofs.of_int64`. -/
@[inline] def ofInt64 (x : I64) : Ptrofs := Wrd.repr 64 (Wrd.unsigned x)
/-- `Ptrofs.to_int`. -/
@[inline] def toInt (x : Ptrofs) : I32 := Wrd.repr 32 (unsigned x)
/-- `Ptrofs.to_int64`. -/
@[inline] def toInt64 (x : Ptrofs) : I64 := Wrd.repr 64 (unsigned x)

/-! ### Round trips

    `Integers.v` proves these; they are needed wherever a `Vptrofs` has to be
    recognised, e.g. `Cexec`'s `do_alloc_size`. -/

/-- `Integers.v`'s `Ptrofs.of_int64_to_int64` (in the `Archi.ptr64 = true`
    direction we need). -/
theorem of_int64_to_int64 (x : Ptrofs) : ofInt64 (toInt64 x) = x := by
  simp [toInt64, ofInt64, unsigned, Wrd.repr, Wrd.unsigned]

/-- `Integers.v`'s `Ptrofs.to_int64_of_int64`. -/
theorem to_int64_of_int64 (n : I64) : toInt64 (ofInt64 n) = n := by
  simp [toInt64, ofInt64, unsigned, Wrd.repr, Wrd.unsigned]

/-- `Integers.v`'s `Ptrofs.of_int_to_int` / `Ptrofs.to_int_of_int`, the 32-bit
    counterparts.  Unused while `Archi.ptr64 = true`, stated for symmetry. -/
theorem to_int_of_int (n : I32) : toInt (ofInt n) = n := by
  have h : ((n.toNat : Int)) % 18446744073709551616 = (n.toNat : Int) := by
    have h1 : n.toNat < 4294967296 := n.isLt
    omega
  simp [toInt, ofInt, unsigned, Wrd.repr, Wrd.unsigned, h]

end Ptrofs

end CompCert
