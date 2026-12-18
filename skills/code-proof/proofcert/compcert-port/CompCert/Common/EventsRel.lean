/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Events.v`, `common/Determinism.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Events.v`, verbatim:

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

Original notice of CompCert 3.17 `common/Determinism.v`, verbatim:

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
import CompCert.Common.Builtins
import CompCert.Common.Senv

/-!
# Relational semantics of observable events and external calls

This is the language-independent relational part of CompCert's `Events.v` and
`Determinism.v`.  In particular, external calls observe only an `Senv`; they do
not depend on the type of internal function definitions in a `Genv`.
-/

namespace CompCert

/-! ## Possible traces -/

inductive PossibleEvent : World → Event → World → Prop where
  | possible_event_syscall (w1 : World) (evname : String) (evargs : List Eventval)
      (evres : Eventval) (w2 : World) :
      World.nextworldIo w1 evname evargs = some (evres, w2) →
      PossibleEvent w1 (.Event_syscall evname evargs evres) w2
  | possible_event_vload (w1 : World) (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs)
      (evres : Eventval) (w2 : World) :
      World.nextworldVload w1 chunk id ofs = some (evres, w2) →
      PossibleEvent w1 (.Event_vload chunk id ofs evres) w2
  | possible_event_vstore (w1 : World) (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs)
      (evarg : Eventval) (w2 : World) :
      World.nextworldVstore w1 chunk id ofs evarg = some w2 →
      PossibleEvent w1 (.Event_vstore chunk id ofs evarg) w2
  | possible_event_annot (w1 : World) (id : String) (args : List Eventval) :
      PossibleEvent w1 (.Event_annot id args) w1

inductive PossibleTrace : World → Trace → World → Prop where
  | possible_trace_nil (w : World) : PossibleTrace w E0 w
  | possible_trace_cons (w1 : World) (ev : Event) (w2 : World) (t : Trace) (w3 : World) :
      PossibleEvent w1 ev w2 → PossibleTrace w2 t w3 →
      PossibleTrace w1 (ev :: t) w3

/-! ## Values and observable event values -/

inductive EventvalMatch (ge : Senv) : Eventval → Typ → Val → Prop where
  | ev_match_int (i : I32) : EventvalMatch ge (.EVint i) .Tint (.Vint i)
  | ev_match_long (i : I64) : EventvalMatch ge (.EVlong i) .Tlong (.Vlong i)
  | ev_match_float (f : CFloat) : EventvalMatch ge (.EVfloat f) .Tfloat (.Vfloat f)
  | ev_match_single (f : CFloat32) : EventvalMatch ge (.EVsingle f) .Tsingle (.Vsingle f)
  | ev_match_ptr (id : Ident) (b : Block) (ofs : Ptrofs) :
      ge.publicSymbol id = true →
      ge.findSymbol id = some b →
      EventvalMatch ge (.EVptr_global id ofs) .Tptr (.Vptr b ofs)

inductive EventvalListMatch (ge : Senv) : List Eventval → List Typ → List Val → Prop where
  | evl_match_nil : EventvalListMatch ge [] [] []
  | evl_match_cons (ev1 : Eventval) (evl : List Eventval) (ty1 : Typ) (tyl : List Typ)
      (v1 : Val) (vl : List Val) :
      EventvalMatch ge ev1 ty1 v1 → EventvalListMatch ge evl tyl vl →
      EventvalListMatch ge (ev1 :: evl) (ty1 :: tyl) (v1 :: vl)

/-! ## Volatile memory accesses -/

inductive VolatileLoad (ge : Senv) :
    MemoryChunk → Mem → Block → Ptrofs → Trace → Val → Prop where
  | volatile_load_vol (chunk : MemoryChunk) (m : Mem) (b : Block) (ofs : Ptrofs)
      (id : Ident) (ev : Eventval) (v : Val) :
      ge.blockIsVolatile b = true →
      ge.findSymbol id = some b →
      EventvalMatch ge ev chunk.typeOf v →
      VolatileLoad ge chunk m b ofs [.Event_vload chunk id ofs ev] (Val.loadResult chunk v)
  | volatile_load_nonvol (chunk : MemoryChunk) (m : Mem) (b : Block) (ofs : Ptrofs) (v : Val) :
      ge.blockIsVolatile b = false →
      Mem.load chunk m b (Ptrofs.unsigned ofs) = some v →
      VolatileLoad ge chunk m b ofs E0 v

inductive VolatileStore (ge : Senv) :
    MemoryChunk → Mem → Block → Ptrofs → Val → Trace → Mem → Prop where
  | volatile_store_vol (chunk : MemoryChunk) (m : Mem) (b : Block) (ofs : Ptrofs)
      (id : Ident) (ev : Eventval) (v : Val) :
      ge.blockIsVolatile b = true →
      ge.findSymbol id = some b →
      EventvalMatch ge ev chunk.typeOf (Val.loadResult chunk v) →
      VolatileStore ge chunk m b ofs v [.Event_vstore chunk id ofs ev] m
  | volatile_store_nonvol (chunk : MemoryChunk) (m : Mem) (b : Block) (ofs : Ptrofs)
      (v : Val) (m' : Mem) :
      ge.blockIsVolatile b = false →
      Mem.store chunk m b (Ptrofs.unsigned ofs) v = some m' →
      VolatileStore ge chunk m b ofs v E0 m'

/-! ## Semantics of individual external functions -/

/-- CompCert's common type `extcall_sem`. -/
abbrev ExtcallSem := Senv → List Val → Mem → Trace → Val → Mem → Prop

inductive VolatileLoadSem (chunk : MemoryChunk) (ge : Senv) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | volatile_load_sem_intro (b : Block) (ofs : Ptrofs) (m : Mem) (t : Trace) (v : Val) :
      VolatileLoad ge chunk m b ofs t v →
      VolatileLoadSem chunk ge [.Vptr b ofs] m t v m

inductive VolatileStoreSem (chunk : MemoryChunk) (ge : Senv) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | volatile_store_sem_intro (b : Block) (ofs : Ptrofs) (m1 : Mem) (v : Val) (t : Trace)
      (m2 : Mem) :
      VolatileStore ge chunk m1 b ofs v t m2 →
      VolatileStoreSem chunk ge [.Vptr b ofs, v] m1 t .Vundef m2

inductive ExtcallMallocSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | extcall_malloc_sem_intro (sz : Ptrofs) (m m' : Mem) (b : Block) (m'' : Mem) :
      Mem.alloc m (-MemoryChunk.Mptr.size) (Ptrofs.unsigned sz) = (m', b) →
      Mem.store MemoryChunk.Mptr m' b (-MemoryChunk.Mptr.size) (Val.Vptrofs sz) = some m'' →
      ExtcallMallocSem ge [Val.Vptrofs sz] m E0 (.Vptr b Ptrofs.zero) m''

inductive ExtcallFreeSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | extcall_free_sem_ptr (b : Block) (lo : Ptrofs) (sz : Ptrofs) (m m' : Mem) :
      Mem.load MemoryChunk.Mptr m b (Ptrofs.unsigned lo - MemoryChunk.Mptr.size)
        = some (Val.Vptrofs sz) →
      Mem.free m b (Ptrofs.unsigned lo - MemoryChunk.Mptr.size)
        (Ptrofs.unsigned lo + Ptrofs.unsigned sz) = some m' →
      ExtcallFreeSem ge [.Vptr b lo] m E0 .Vundef m'
  | extcall_free_sem_null (m : Mem) :
      ExtcallFreeSem ge [Val.Vnullptr] m E0 .Vundef m

inductive ExtcallMemcpySem (sz al : Int) (ge : Senv) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | extcall_memcpy_sem_intro (bdst : Block) (odst : Ptrofs) (bsrc : Block) (osrc : Ptrofs)
      (m : Mem) (bytes : List Memval) (m' : Mem) :
      (al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8) → sz ≥ 0 → zdivides al sz = true →
      (sz > 0 → zdivides al (Ptrofs.unsigned osrc) = true) →
      (sz > 0 → zdivides al (Ptrofs.unsigned odst) = true) →
      (bsrc ≠ bdst ∨ Ptrofs.unsigned osrc = Ptrofs.unsigned odst
                   ∨ Ptrofs.unsigned osrc + sz ≤ Ptrofs.unsigned odst
                   ∨ Ptrofs.unsigned odst + sz ≤ Ptrofs.unsigned osrc) →
      Mem.loadbytes m bsrc (Ptrofs.unsigned osrc) sz = some bytes →
      Mem.storebytes m bdst (Ptrofs.unsigned odst) bytes = some m' →
      ExtcallMemcpySem sz al ge [.Vptr bdst odst, .Vptr bsrc osrc] m E0 .Vundef m'

inductive ExtcallAnnotSem (text : String) (targs : List Typ) (ge : Senv) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | extcall_annot_sem_intro (vargs : List Val) (m : Mem) (args : List Eventval) :
      EventvalListMatch ge args targs vargs →
      ExtcallAnnotSem text targs ge vargs m [.Event_annot text args] .Vundef m

inductive ExtcallAnnotValSem (text : String) (targ : Typ) (ge : Senv) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | extcall_annot_val_sem_intro (varg : Val) (m : Mem) (arg : Eventval) :
      EventvalMatch ge arg targ varg →
      ExtcallAnnotValSem text targ ge [varg] m [.Event_annot text [arg]] varg m

inductive ExtcallDebugSem (ge : Senv) : List Val → Mem → Trace → Val → Mem → Prop where
  | extcall_debug_sem_intro (vargs : List Val) (m : Mem) :
      ExtcallDebugSem ge vargs m E0 .Vundef m

inductive KnownBuiltinSem (bf : StandardBuiltin) (ge : Senv) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | known_builtin_sem_intro (vargs : List Val) (vres : Val) (m : Mem) :
      builtinFunctionSem bf vargs = some vres →
      KnownBuiltinSem bf ge vargs m E0 vres m

/-- The two abstract external semantics from CompCert's `Events.v`. -/
structure ExtSpec where
  externalFunctionsSem : String → Signature → ExtcallSem
  inlineAssemblySem : String → Signature → ExtcallSem

def builtinOrExternalSem (S : ExtSpec) (name : String) (sg : Signature) : ExtcallSem :=
  match lookupBuiltinFunction name sg with
  | some bf => KnownBuiltinSem bf
  | none => S.externalFunctionsSem name sg

def externalCall (S : ExtSpec) (ef : ExternalFunction) : ExtcallSem :=
  match ef with
  | .EF_external name sg => S.externalFunctionsSem name sg
  | .EF_builtin name sg => builtinOrExternalSem S name sg
  | .EF_runtime name sg => builtinOrExternalSem S name sg
  | .EF_vload chunk => VolatileLoadSem chunk
  | .EF_vstore chunk => VolatileStoreSem chunk
  | .EF_malloc => ExtcallMallocSem
  | .EF_free => ExtcallFreeSem
  | .EF_memcpy sz al => ExtcallMemcpySem sz al
  | .EF_annot _ text targs => ExtcallAnnotSem text targs
  | .EF_annot_val _ text targ => ExtcallAnnotValSem text targ
  | .EF_inline_asm text sg _ => S.inlineAssemblySem text sg
  | .EF_debug _ _ _ => ExtcallDebugSem

namespace ExtSpec

/-- The trace-length fragment of CompCert's external-call properties. -/
def SingleEvents (S : ExtSpec) : Prop :=
  (∀ name sg ge vargs m t vres m',
    S.externalFunctionsSem name sg ge vargs m t vres m' → t.length ≤ 1) ∧
  (∀ text sg ge vargs m t vres m',
    S.inlineAssemblySem text sg ge vargs m t vres m' → t.length ≤ 1)

end ExtSpec

private theorem volatileLoad_trace_length {ge : Senv} {chunk : MemoryChunk}
    {m : Mem} {b : Block} {ofs : Ptrofs} {t : Trace} {v : Val}
    (h : VolatileLoad ge chunk m b ofs t v) : t.length ≤ 1 := by
  cases h <;> simp [E0]

private theorem volatileStore_trace_length {ge : Senv} {chunk : MemoryChunk}
    {m : Mem} {b : Block} {ofs : Ptrofs} {v : Val} {t : Trace} {m' : Mem}
    (h : VolatileStore ge chunk m b ofs v t m') : t.length ≤ 1 := by
  cases h <;> simp [E0]

/-- Every external call emits at most one event when the two abstract external
    semantics do. -/
theorem externalCall_trace_length {S : ExtSpec} (hS : S.SingleEvents)
    {ef : ExternalFunction} {ge : Senv} {vargs : List Val} {m : Mem}
    {t : Trace} {vres : Val} {m' : Mem}
    (h : externalCall S ef ge vargs m t vres m') : t.length ≤ 1 := by
  cases ef with
  | EF_external name sg => exact hS.1 name sg ge vargs m t vres m' h
  | EF_builtin name sg =>
      cases heq : lookupBuiltinFunction name sg with
      | none =>
          apply hS.1 name sg ge vargs m t vres m'
          simpa [externalCall, builtinOrExternalSem, heq] using h
      | some bf =>
          have hk : KnownBuiltinSem bf ge vargs m t vres m' := by
            simpa [externalCall, builtinOrExternalSem, heq] using h
          cases hk
          simp [E0]
  | EF_runtime name sg =>
      cases heq : lookupBuiltinFunction name sg with
      | none =>
          apply hS.1 name sg ge vargs m t vres m'
          simpa [externalCall, builtinOrExternalSem, heq] using h
      | some bf =>
          have hk : KnownBuiltinSem bf ge vargs m t vres m' := by
            simpa [externalCall, builtinOrExternalSem, heq] using h
          cases hk
          simp [E0]
  | EF_vload => cases h with | volatile_load_sem_intro _ _ _ _ _ hv =>
      exact volatileLoad_trace_length hv
  | EF_vstore => cases h with | volatile_store_sem_intro _ _ _ _ _ _ hv =>
      exact volatileStore_trace_length hv
  | EF_malloc => cases h; simp [E0]
  | EF_free => cases h <;> simp [E0]
  | EF_memcpy => cases h; simp [E0]
  | EF_annot => cases h; simp
  | EF_annot_val => cases h; simp
  | EF_inline_asm text sg _ => exact hS.2 text sg ge vargs m t vres m' h
  | EF_debug => cases h; simp [E0]

end CompCert
