/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Builtins0.v`, `common/Builtins.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Builtins0.v`, verbatim:

(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, Collège de France and Inria Paris            *)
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

Original notice of CompCert 3.17 `common/Builtins.v`, verbatim:

(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, Collège de France and Inria Paris            *)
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
# Port of `common/Builtins0.v` + `common/Builtins.v`

The compiler's *standard builtins*: those whose semantics CompCert defines in
Coq rather than delegating to the external-call oracle.  `Cexec` reaches them
through `do_builtin_or_external`.

In Coq, `builtin_sem` is a dependent record bundling the partial function
`list val -> option val` with two proofs (well-typedness and injection
compatibility), and the table entries are built with combinators
`mkbuiltin_{n,v}{1,2,3}{t,p}`.  Only the function survives here, so the
combinators become plain helpers:

* `v1t` / `v2t`  : total, `N` arguments taken as raw values;
* `v1p` / `v2p`  : partial, raw values;
* `n1t` / `n2t`  : total, arguments *projected* to a numeric type
  (`proj_num`), result *injected* back (`inj_num`); a badly typed argument
  yields `Vundef`;
* `n1p`          : partial, and a badly typed argument yields `none`
  (that is the `k0 = None` of `proj_num`).

The active target is x86-64.  Its `Builtins1.v` contributes
`__builtin_fmin` and `__builtin_fmax`; they are represented in the same
runtime sum as the standard builtins, while lookup still keeps CompCert's
standard-table-first, platform-table-second order.
-/

namespace CompCert

/-- CompCert's `standard_builtin`. -/
inductive StandardBuiltin where
  | BI_select (t : Typ)
  | BI_fabs | BI_fabsf | BI_fsqrt
  | BI_negl | BI_addl | BI_subl | BI_mull
  | BI_i16_bswap | BI_i32_bswap | BI_i64_bswap
  | BI_unreachable
  | BI_i64_umulh | BI_i64_smulh
  | BI_i64_sdiv | BI_i64_udiv | BI_i64_smod | BI_i64_umod
  | BI_i64_shl | BI_i64_shr | BI_i64_sar
  | BI_i64_dtos | BI_i64_dtou | BI_i64_stod | BI_i64_utod
  | BI_i64_stof | BI_i64_utof
  | BI_fmin | BI_fmax
  deriving Repr, DecidableEq, Inhabited

namespace StandardBuiltin

open XType in
/-- CompCert's `standard_builtin_sig`. -/
def sig : StandardBuiltin → Signature
  | BI_select t => let t := XType.ofTyp t; Signature.mk' [Xint, t, t] t
  | BI_fabs | BI_fsqrt => Signature.mk' [Xfloat] Xfloat
  | BI_fabsf => Signature.mk' [Xsingle] Xsingle
  | BI_negl => Signature.mk' [Xlong] Xlong
  | BI_addl | BI_subl | BI_i64_umulh | BI_i64_smulh
  | BI_i64_sdiv | BI_i64_udiv | BI_i64_smod | BI_i64_umod =>
      Signature.mk' [Xlong, Xlong] Xlong
  | BI_mull => Signature.mk' [Xint, Xint] Xlong
  | BI_i32_bswap => Signature.mk' [Xint] Xint
  | BI_i64_bswap => Signature.mk' [Xlong] Xlong
  | BI_i16_bswap => Signature.mk' [Xint16unsigned] Xint16unsigned
  | BI_unreachable => Signature.mk' [] Xvoid
  | BI_i64_shl | BI_i64_shr | BI_i64_sar => Signature.mk' [Xlong, Xint] Xlong
  | BI_i64_dtos | BI_i64_dtou => Signature.mk' [Xfloat] Xlong
  | BI_i64_stod | BI_i64_utod => Signature.mk' [Xlong] Xfloat
  | BI_i64_stof | BI_i64_utof => Signature.mk' [Xlong] Xsingle
  | BI_fmin | BI_fmax => Signature.mk' [Xfloat, Xfloat] Xfloat

end StandardBuiltin

namespace Builtin

/-! ### The `mkbuiltin_*` combinators, stripped of their proof obligations -/

@[inline] def v1t (f : Val → Val) : List Val → Option Val
  | [v1] => some (f v1)
  | _ => none

@[inline] def v2t (f : Val → Val → Val) : List Val → Option Val
  | [v1, v2] => some (f v1 v2)
  | _ => none

@[inline] def v1p (f : Val → Option Val) : List Val → Option Val
  | [v1] => f v1
  | _ => none

@[inline] def v2p (f : Val → Val → Option Val) : List Val → Option Val
  | [v1, v2] => f v1 v2
  | _ => none

/-- `n1t targ1 f`: the argument must be a number of type `targ1`, otherwise the
    result is `Vundef` (CompCert's `proj_num _ Vundef`). -/
def n1t (targ1 : Typ) (f : Val → Val) : List Val → Option Val :=
  v1t fun v1 =>
    match targ1, v1 with
    | .Tint, .Vint _ | .Tlong, .Vlong _ | .Tfloat, .Vfloat _ | .Tsingle, .Vsingle _ => f v1
    | _, _ => .Vundef

def n2t (targ1 targ2 : Typ) (f : Val → Val → Val) : List Val → Option Val :=
  v2t fun v1 v2 =>
    match targ1, v1 with
    | .Tint, .Vint _ | .Tlong, .Vlong _ | .Tfloat, .Vfloat _ | .Tsingle, .Vsingle _ =>
        match targ2, v2 with
        | .Tint, .Vint _ | .Tlong, .Vlong _ | .Tfloat, .Vfloat _ | .Tsingle, .Vsingle _ =>
            f v1 v2
        | _, _ => .Vundef
    | _, _ => .Vundef

/-- `n1p targ1 f`: like `n1t` but partial, and a badly typed argument gives
    `none` (CompCert's `proj_num _ None`). -/
def n1p (targ1 : Typ) (f : Val → Option Val) : List Val → Option Val :=
  v1p fun v1 =>
    match targ1, v1 with
    | .Tint, .Vint _ | .Tlong, .Vlong _ | .Tfloat, .Vfloat _ | .Tsingle, .Vsingle _ => f v1
    | _, _ => none

/-- Byte-swap of the low `n` bytes, i.e. CompCert's
    `repr (decode_int (rev (encode_int n (unsigned x))))`. -/
def bswap (w n : Nat) (x : Wrd w) : Wrd w :=
  Wrd.repr w (decodeInt (encodeInt n (Wrd.unsigned x)).reverse)

/-! ### x86 platform builtins (`x86/Builtins1.v`) -/

/-- Exact x86 `BI_fmin` value operation.  In particular, equality and every
    unordered comparison select the second operand, as in CompCert. -/
def floatMin : Val → Val → Val
  | .Vfloat f1, .Vfloat f2 =>
      .Vfloat (match CFloat.compare f1 f2 with | some .lt => f1 | _ => f2)
  | _, _ => .Vundef

/-- Exact x86 `BI_fmax` value operation.  In particular, equality and every
    unordered comparison select the second operand, as in CompCert. -/
def floatMax : Val → Val → Val
  | .Vfloat f1, .Vfloat f2 =>
      .Vfloat (match CFloat.compare f1 f2 with | some .gt => f1 | _ => f2)
  | _, _ => .Vundef

end Builtin

open Builtin in
/-- CompCert's `standard_builtin_sem`. -/
def standardBuiltinSem : StandardBuiltin → List Val → Option Val
  | .BI_select t => fun vargs =>
      match vargs with
      | [.Vint n, v1, v2] => some (Val.normalize (if n == 0 then v2 else v1) t)
      | _ => none
  | .BI_fabs => n1t .Tfloat (fun v => match v with
      | .Vfloat f => .Vfloat (CFloat.abs f) | _ => .Vundef)
  | .BI_fabsf => n1t .Tsingle (fun v => match v with
      | .Vsingle f => .Vsingle (CFloat32.abs f) | _ => .Vundef)
  | .BI_fsqrt => n1t .Tfloat (fun v => match v with
      | .Vfloat f => .Vfloat (CFloat.sqrt f) | _ => .Vundef)
  | .BI_negl => n1t .Tlong (fun v => match v with
      | .Vlong n => .Vlong (Wrd.neg n) | _ => .Vundef)
  | .BI_addl => v2t Val.addl
  | .BI_subl => v2t Val.subl
  | .BI_mull => v2t Val.mull'
  | .BI_i16_bswap => n1t .Tint (fun v => match v with
      | .Vint n => .Vint (Builtin.bswap 32 2 n) | _ => .Vundef)
  | .BI_i32_bswap => n1t .Tint (fun v => match v with
      | .Vint n => .Vint (Builtin.bswap 32 4 n) | _ => .Vundef)
  | .BI_i64_bswap => n1t .Tlong (fun v => match v with
      | .Vlong n => .Vlong (Builtin.bswap 64 8 n) | _ => .Vundef)
  | .BI_unreachable => fun _ => none
  | .BI_i64_umulh => n2t .Tlong .Tlong (fun v1 v2 => match v1, v2 with
      | .Vlong a, .Vlong b => .Vlong (Wrd.mulhu a b) | _, _ => .Vundef)
  | .BI_i64_smulh => n2t .Tlong .Tlong (fun v1 v2 => match v1, v2 with
      | .Vlong a, .Vlong b => .Vlong (Wrd.mulhs a b) | _, _ => .Vundef)
  | .BI_i64_sdiv => v2p Val.divls
  | .BI_i64_udiv => v2p Val.divlu
  | .BI_i64_smod => v2p Val.modls
  | .BI_i64_umod => v2p Val.modlu
  | .BI_i64_shl => v2t Val.shll
  | .BI_i64_shr => v2t Val.shrlu
  | .BI_i64_sar => v2t Val.shrl
  | .BI_i64_dtos => n1p .Tfloat (fun v => match v with
      | .Vfloat f => (CFloat.toLong f).map .Vlong | _ => none)
  | .BI_i64_dtou => n1p .Tfloat (fun v => match v with
      | .Vfloat f => (CFloat.toLongu f).map .Vlong | _ => none)
  | .BI_i64_stod => n1t .Tlong (fun v => match v with
      | .Vlong n => .Vfloat (CFloat.ofLong n) | _ => .Vundef)
  | .BI_i64_utod => n1t .Tlong (fun v => match v with
      | .Vlong n => .Vfloat (CFloat.ofLongu n) | _ => .Vundef)
  | .BI_i64_stof => n1t .Tlong (fun v => match v with
      | .Vlong n => .Vsingle (CFloat32.ofLong n) | _ => .Vundef)
  | .BI_i64_utof => n1t .Tlong (fun v => match v with
      | .Vlong n => .Vsingle (CFloat32.ofLongu n) | _ => .Vundef)
  | .BI_fmin => n2t .Tfloat .Tfloat Builtin.floatMin
  | .BI_fmax => n2t .Tfloat .Tfloat Builtin.floatMax

/-- CompCert's `standard_builtin_table`. -/
def standardBuiltinTable : List (String × StandardBuiltin) :=
  [ ("__builtin_sel", .BI_select .Tint)
  , ("__builtin_sel", .BI_select .Tlong)
  , ("__builtin_sel", .BI_select .Tfloat)
  , ("__builtin_sel", .BI_select .Tsingle)
  , ("__builtin_fabs", .BI_fabs)
  , ("__builtin_fabsf", .BI_fabsf)
  , ("__builtin_fsqrt", .BI_fsqrt)
  , ("__builtin_sqrt", .BI_fsqrt)
  , ("__builtin_negl", .BI_negl)
  , ("__builtin_addl", .BI_addl)
  , ("__builtin_subl", .BI_subl)
  , ("__builtin_mull", .BI_mull)
  , ("__builtin_bswap16", .BI_i16_bswap)
  , ("__builtin_bswap", .BI_i32_bswap)
  , ("__builtin_bswap32", .BI_i32_bswap)
  , ("__builtin_bswap64", .BI_i64_bswap)
  , ("__builtin_unreachable", .BI_unreachable)
  , ("__compcert_i64_umulh", .BI_i64_umulh)
  , ("__compcert_i64_smulh", .BI_i64_smulh)
  , ("__compcert_i64_sdiv", .BI_i64_sdiv)
  , ("__compcert_i64_udiv", .BI_i64_udiv)
  , ("__compcert_i64_smod", .BI_i64_smod)
  , ("__compcert_i64_umod", .BI_i64_umod)
  , ("__compcert_i64_shl", .BI_i64_shl)
  , ("__compcert_i64_shr", .BI_i64_shr)
  , ("__compcert_i64_sar", .BI_i64_sar)
  , ("__compcert_i64_dtos", .BI_i64_dtos)
  , ("__compcert_i64_dtou", .BI_i64_dtou)
  , ("__compcert_i64_stod", .BI_i64_stod)
  , ("__compcert_i64_utod", .BI_i64_utod)
  , ("__compcert_i64_stof", .BI_i64_stof)
  , ("__compcert_i64_utof", .BI_i64_utof) ]

/-- x86-64's `platform_builtin_table` from `x86/Builtins1.v`.  Keeping this
    table separate makes the lookup precedence identical to CompCert even
    though Lean uses one runtime builtin type. -/
def platformBuiltinTable : List (String × StandardBuiltin) :=
  [ ("__builtin_fmin", .BI_fmin)
  , ("__builtin_fmax", .BI_fmax) ]

def lookupBuiltinTable (table : List (String × StandardBuiltin))
    (name : String) (sg : Signature) : Option StandardBuiltin :=
  table.findSome? fun (n, b) =>
    if name == n && sg == b.sig then some b else none

/-- CompCert's `lookup_builtin`: match on both name *and* signature.
    As in `common/Builtins.v`, standard builtins take precedence over the
    active x86-64 platform table. -/
def lookupBuiltinFunction (name : String) (sg : Signature) : Option StandardBuiltin :=
  match lookupBuiltinTable standardBuiltinTable name sg with
  | some b => some b
  | none => lookupBuiltinTable platformBuiltinTable name sg

@[inline] def builtinFunctionSem (b : StandardBuiltin) : List Val → Option Val :=
  standardBuiltinSem b

end CompCert
