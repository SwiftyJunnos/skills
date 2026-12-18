/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`x86_64/Archi.v` of CompCert 3.17.

Original notice of CompCert 3.17 `x86_64/Archi.v`, verbatim:

(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*                Xavier Leroy, INRIA Paris                            *)
(*                Jacques-Henri Jourdan, INRIA Paris                   *)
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
/-!
Architecture parameters used by the common executable semantics.

The integer layout parameters are shared by AArch64 and x86-64.  The floating
point policy below is the one from CompCert 3.17's `x86_64/Archi.v`: invalid
operations produce a negative default NaN, arithmetic propagates the first NaN
operand, and single/double conversions preserve the sign and payload while
quieting signaling NaNs.
-/
namespace CompCert.Archi

/-- Pointers are 64-bit (aarch64, x86_64). -/
def ptr64 : Bool := true

def bigEndian : Bool := false

def alignInt64 : Int := 8
def alignFloat64 : Int := 8

/-- 64-bit integer operations are primitive, not split into 32-bit halves. -/
def splitlong : Bool := false

/-! ## x86-64 floating-point policy -/

/-- `Archi.default_nan_64`: negative, with the binary64 quiet bit set. -/
def defaultNaN64 : Bool × Nat := (true, 1 <<< 51)

/-- `Archi.default_nan_32`: negative, with the binary32 quiet bit set. -/
def defaultNaN32 : Bool × Nat := (true, 1 <<< 22)

/-- x86-64 always propagates the first binary64 NaN operand. -/
def chooseNaN64 : List (Bool × Nat) → Bool × Nat
  | [] => defaultNaN64
  | n :: _ => n

/-- x86-64 always propagates the first binary32 NaN operand. -/
def chooseNaN32 : List (Bool × Nat) → Bool × Nat
  | [] => defaultNaN32
  | n :: _ => n

/-- x86 examines fused-multiply-add operands from left to right. -/
def fmaOrder {A : Type} (x y z : A) : A × A × A := (x, y, z)

def fmaInvalidMulIsNaN : Bool := false
def floatOfSinglePreservesSNaN : Bool := false
def floatConversionDefaultNaN : Bool := false

/-- CompCert's `Archi.abi_kind`. -/
inductive AbiKind where
  | AAPCS64   -- ARM's standard, as used on Linux and other ELF platforms
  | Apple     -- the variant used on macOS and iOS
  deriving DecidableEq, Repr, Inhabited

/-- CompCert's `Archi.abi`.  A `Parameter` in Coq, realised after extraction
    from `Configuration.abi`; the reference tree we mirror is configured with
    `abi=standard`, i.e. `AAPCS64`. -/
def abi : AbiKind := .AAPCS64

end CompCert.Archi
