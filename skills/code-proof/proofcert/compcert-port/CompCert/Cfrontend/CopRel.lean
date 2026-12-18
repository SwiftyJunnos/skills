/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`cfrontend/Cop.v` of CompCert 3.17.

Original notice of CompCert 3.17 `cfrontend/Cop.v`, verbatim:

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
from 2026-09-26 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Cfrontend.Cop

/-!
# Relational bitfield operations

The relational specifications of `Cop.load_bitfield` and
`Cop.store_bitfield`, shared by the Csyntax and Clight semantics.
-/

namespace CompCert

inductive LoadBitfield :
    CType → Intsize → Signedness → Int → Int → Mem → Val → Val → Prop where
  | load_bitfield_intro (sz : Intsize) (sg1 : Signedness) (attr : Attr) (sg : Signedness)
      (pos width : Int) (m : Mem) (addr : Val) (c : I32) :
      0 ≤ pos → 0 < width → width ≤ bitsizeIntsize sz →
      pos + width ≤ bitsizeCarrier sz →
      sg1 = (if width < bitsizeIntsize sz then Signedness.Signed else sg) →
      Mem.loadv (chunkForCarrier sz) m addr = some (.Vint c) →
      LoadBitfield (.Tint sz sg1 attr) sz sg pos width m addr
                   (.Vint (bitfieldExtract sz sg pos width c))

inductive StoreBitfield :
    CType → Intsize → Signedness → Int → Int → Mem → Val → Val → Mem → Val → Prop where
  | store_bitfield_intro (sz : Intsize) (sg1 : Signedness) (attr : Attr) (sg : Signedness)
      (pos width : Int) (m : Mem) (addr : Val) (c n : I32) (m' : Mem) :
      0 ≤ pos → 0 < width → width ≤ bitsizeIntsize sz →
      pos + width ≤ bitsizeCarrier sz →
      sg1 = (if width < bitsizeIntsize sz then Signedness.Signed else sg) →
      Mem.loadv (chunkForCarrier sz) m addr = some (.Vint c) →
      Mem.storev (chunkForCarrier sz) m addr
        (.Vint (Wrd.bitfieldInsert (firstBit sz pos width) width c n)) = some m' →
      StoreBitfield (.Tint sz sg1 attr) sz sg pos width m addr (.Vint n)
                    m' (.Vint (bitfieldNormalize sz sg width n))

end CompCert
