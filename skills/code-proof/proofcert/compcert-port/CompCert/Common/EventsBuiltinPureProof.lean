/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Events.v` of CompCert 3.17.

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

MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file was translated from Coq into Lean 4
and modified (adapted to Lean 4, with definitions and proofs added or changed for the port) for
the CompCert port of the development repository of this package; changes made
from 2026-09-26 to 2026-11-11 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.EventsMemoryProof

namespace CompCert

private theorem normalize_inject {f : MemInj} {v tv : Val} (ty : Typ)
    (h : Val.Inject f v tv) :
    Val.Inject f (Val.normalize v ty) (Val.normalize tv ty) := by
  cases h with
  | int i => cases ty <;> simp [Val.normalize] <;> constructor
  | long i => cases ty <;> simp [Val.normalize] <;> constructor
  | float x => cases ty <;> simp [Val.normalize] <;> constructor
  | single x => cases ty <;> simp [Val.normalize] <;> constructor
  | undef tv => cases ty <;> simp [Val.normalize] <;> exact .undef _
  | ptr b ofs tb tofs delta hm ho =>
      cases ty <;> simp [Val.normalize, Archi.ptr64]
      all_goals first | exact .undef _ | exact .ptr b ofs tb tofs delta hm ho

theorem addl_inject {f : MemInj} {v₁ tv₁ v₂ tv₂ : Val}
    (h₁ : Val.Inject f v₁ tv₁) (h₂ : Val.Inject f v₂ tv₂) :
    Val.Inject f (Val.addl v₁ v₂) (Val.addl tv₁ tv₂) := by
  cases h₁ with
  | long n₁ =>
      cases h₂ with
      | ptr b ofs tb tofs delta hm ho =>
          simpa only [Val.addl, Archi.ptr64, if_pos, Val.offsetPtr,
            Ptrofs.add, Wrd.add] using
            (Val.offsetPtr_inject (f := f) (Ptrofs.ofInt64 n₁)
              (.ptr b ofs tb tofs delta hm ho))
      | _ => simp [Val.addl, Archi.ptr64] <;> constructor
  | ptr b ofs tb tofs delta hm ho =>
      cases h₂ with
      | long n₂ =>
          simpa only [Val.addl, Archi.ptr64, if_pos, Val.offsetPtr,
            Ptrofs.add, Wrd.add] using
            (Val.offsetPtr_inject (f := f) (Ptrofs.ofInt64 n₂)
              (.ptr b ofs tb tofs delta hm ho))
      | _ => simp [Val.addl, Archi.ptr64] <;> exact .undef _
  | _ => cases h₂ <;> simp [Val.addl, Archi.ptr64] <;>
      first | constructor | exact .undef _

theorem subl_inject {f : MemInj} {v₁ tv₁ v₂ tv₂ : Val}
    (h₁ : Val.Inject f v₁ tv₁) (h₂ : Val.Inject f v₂ tv₂) :
    Val.Inject f (Val.subl v₁ v₂) (Val.subl tv₁ tv₂) := by
  cases h₁ with
  | ptr b ofs tb tofs delta hm ho =>
      cases h₂ with
      | long n₂ =>
          simpa only [Val.subl, Archi.ptr64, if_pos, Val.offsetPtr,
            Ptrofs.sub, Ptrofs.add, Ptrofs.neg, Wrd.sub, Wrd.add, Wrd.neg,
            BitVec.sub_eq_add_neg] using
            (Val.offsetPtr_inject (f := f) (Ptrofs.neg (Ptrofs.ofInt64 n₂))
              (.ptr b ofs tb tofs delta hm ho))
      | ptr b' ofs' tb' tofs' delta' hm' ho' =>
          by_cases hb : b = b'
          · subst b'
            rw [hm] at hm'
            cases hm'
            simp only [Val.subl, Archi.ptr64, Bool.not_true, Bool.false_eq_true,
              if_false, beq_iff_eq, if_pos]
            rw [ho, ho']
            have hbveq : (ofs.add (Ptrofs.repr delta)).sub
                (ofs'.add (Ptrofs.repr delta)) = ofs.sub ofs' := by
              simp only [Ptrofs.add, Ptrofs.sub, Wrd.add, Wrd.sub]
              bv_omega
            rw [hbveq]
            exact .long _
          · simp only [Val.subl, Archi.ptr64, Bool.not_true, Bool.false_eq_true,
              if_false, beq_iff_eq, if_neg hb]
            exact .undef _
      | _ => simp [Val.subl, Archi.ptr64] <;> exact .undef _
  | _ => cases h₂ <;> simp [Val.subl, Archi.ptr64] <;>
      first | constructor | exact .undef _

theorem mull_inject {f : MemInj} {v₁ tv₁ v₂ tv₂ : Val}
    (h₁ : Val.Inject f v₁ tv₁) (h₂ : Val.Inject f v₂ tv₂) :
    Val.Inject f (Val.mull' v₁ v₂) (Val.mull' tv₁ tv₂) := by
  cases h₁ <;> cases h₂ <;> simp [Val.mull'] <;>
    first | constructor | exact .undef _

theorem divls_inject {f : MemInj} {v₁ tv₁ v₂ tv₂ : Val}
    {res : Val} (h₁ : Val.Inject f v₁ tv₁) (h₂ : Val.Inject f v₂ tv₂)
    (hsem : Val.divls v₁ v₂ = some res) :
    ∃ tres, Val.divls tv₁ tv₂ = some tres ∧ Val.Inject f res tres := by
  cases h₁ <;> cases h₂ <;> simp_all [Val.divls] <;> try constructor
  all_goals rcases hsem with ⟨_, rfl⟩; constructor

theorem divlu_inject {f : MemInj} {v₁ tv₁ v₂ tv₂ : Val}
    {res : Val} (h₁ : Val.Inject f v₁ tv₁) (h₂ : Val.Inject f v₂ tv₂)
    (hsem : Val.divlu v₁ v₂ = some res) :
    ∃ tres, Val.divlu tv₁ tv₂ = some tres ∧ Val.Inject f res tres := by
  cases h₁ <;> cases h₂ <;> simp_all [Val.divlu] <;> try constructor
  all_goals rcases hsem with ⟨_, rfl⟩; constructor

theorem modls_inject {f : MemInj} {v₁ tv₁ v₂ tv₂ : Val}
    {res : Val} (h₁ : Val.Inject f v₁ tv₁) (h₂ : Val.Inject f v₂ tv₂)
    (hsem : Val.modls v₁ v₂ = some res) :
    ∃ tres, Val.modls tv₁ tv₂ = some tres ∧ Val.Inject f res tres := by
  cases h₁ <;> cases h₂ <;> simp_all [Val.modls] <;> try constructor
  all_goals rcases hsem with ⟨_, rfl⟩; constructor

theorem modlu_inject {f : MemInj} {v₁ tv₁ v₂ tv₂ : Val}
    {res : Val} (h₁ : Val.Inject f v₁ tv₁) (h₂ : Val.Inject f v₂ tv₂)
    (hsem : Val.modlu v₁ v₂ = some res) :
    ∃ tres, Val.modlu tv₁ tv₂ = some tres ∧ Val.Inject f res tres := by
  cases h₁ <;> cases h₂ <;> simp_all [Val.modlu] <;> try constructor
  all_goals rcases hsem with ⟨_, rfl⟩; constructor

private theorem injectLongOption (f : MemInj) (x : Option I64) (op : I64 → I64) :
    Val.Inject f (match x with | some k => .Vlong (op k) | none => .Vundef)
      (match x with | some k => .Vlong (op k) | none => .Vundef) := by
  cases x with
  | none => exact .undef _
  | some k => exact .long _

set_option maxHeartbeats 1000000 in
theorem shll_inject {f : MemInj} {v₁ tv₁ v₂ tv₂ : Val}
    {res : Val} (h₁ : Val.Inject f v₁ tv₁) (h₂ : Val.Inject f v₂ tv₂)
    (hres : Val.shll v₁ v₂ = res) :
    Val.Inject f res (Val.shll tv₁ tv₂) := by
  cases h₁ with
  | long n =>
      cases h₂ with
      | int i =>
          rw [← hres]
          exact injectLongOption f _ (fun k => Wrd.shl n k)
      | _ => rw [← hres]; change Val.Inject f .Vundef _; exact .undef _
  | _ => rw [← hres]; change Val.Inject f .Vundef _; exact .undef _

set_option maxHeartbeats 1000000 in
theorem shrlu_inject {f : MemInj} {v₁ tv₁ v₂ tv₂ : Val}
    {res : Val} (h₁ : Val.Inject f v₁ tv₁) (h₂ : Val.Inject f v₂ tv₂)
    (hres : Val.shrlu v₁ v₂ = res) :
    Val.Inject f res (Val.shrlu tv₁ tv₂) := by
  cases h₁ with
  | long n =>
      cases h₂ with
      | int i =>
          rw [← hres]
          exact injectLongOption f _ (fun k => Wrd.shru n k)
      | _ => rw [← hres]; change Val.Inject f .Vundef _; exact .undef _
  | _ => rw [← hres]; change Val.Inject f .Vundef _; exact .undef _

set_option maxHeartbeats 1000000 in
theorem shrl_inject {f : MemInj} {v₁ tv₁ v₂ tv₂ : Val}
    {res : Val} (h₁ : Val.Inject f v₁ tv₁) (h₂ : Val.Inject f v₂ tv₂)
    (hres : Val.shrl v₁ v₂ = res) :
    Val.Inject f res (Val.shrl tv₁ tv₂) := by
  cases h₁ with
  | long n =>
      cases h₂ with
      | int i =>
          rw [← hres]
          exact injectLongOption f _ (fun k => Wrd.shr n k)
      | _ => rw [← hres]; change Val.Inject f .Vundef _; exact .undef _
  | _ => rw [← hres]; change Val.Inject f .Vundef _; exact .undef _

private theorem v1t_inject {f : MemInj} {op : Val → Val}
    (hop : ∀ {v tv}, Val.Inject f v tv → Val.Inject f (op v) (op tv))
    {args targs : List Val} {res : Val}
    (hargs : Val.InjectList f args targs)
    (hsem : Builtin.v1t op args = some res) :
    ∃ tres, Builtin.v1t op targs = some tres ∧ Val.Inject f res tres := by
  cases hargs with
  | nil => simp [Builtin.v1t] at hsem
  | cons h₁ ht =>
      cases ht with
      | nil =>
          simp only [Builtin.v1t] at hsem ⊢
          cases hsem
          exact ⟨_, rfl, hop h₁⟩
      | cons h₂ ht₂ => cases ht₂ <;> simp [Builtin.v1t] at hsem

private theorem v2t_inject {f : MemInj} {op : Val → Val → Val}
    (hop : ∀ {v₁ tv₁ v₂ tv₂}, Val.Inject f v₁ tv₁ →
      Val.Inject f v₂ tv₂ → Val.Inject f (op v₁ v₂) (op tv₁ tv₂))
    {args targs : List Val} {res : Val}
    (hargs : Val.InjectList f args targs)
    (hsem : Builtin.v2t op args = some res) :
    ∃ tres, Builtin.v2t op targs = some tres ∧ Val.Inject f res tres := by
  cases hargs with
  | nil => simp [Builtin.v2t] at hsem
  | cons h₁ ht =>
      cases ht with
      | nil => simp [Builtin.v2t] at hsem
      | cons h₂ ht₂ =>
          cases ht₂ with
          | nil =>
              simp only [Builtin.v2t] at hsem ⊢
              cases hsem
              exact ⟨_, rfl, hop h₁ h₂⟩
          | cons h₃ ht₃ => cases ht₃ <;> simp [Builtin.v2t] at hsem

private theorem v1p_inject {f : MemInj} {op : Val → Option Val}
    (hop : ∀ {v tv res}, Val.Inject f v tv → op v = some res →
      ∃ tres, op tv = some tres ∧ Val.Inject f res tres)
    {args targs : List Val} {res : Val}
    (hargs : Val.InjectList f args targs)
    (hsem : Builtin.v1p op args = some res) :
    ∃ tres, Builtin.v1p op targs = some tres ∧ Val.Inject f res tres := by
  cases hargs with
  | nil => simp [Builtin.v1p] at hsem
  | cons h₁ ht =>
      cases ht with
      | nil => exact hop h₁ hsem
      | cons h₂ ht₂ => cases ht₂ <;> simp [Builtin.v1p] at hsem

private theorem v2p_inject {f : MemInj} {op : Val → Val → Option Val}
    (hop : ∀ {v₁ tv₁ v₂ tv₂ res}, Val.Inject f v₁ tv₁ →
      Val.Inject f v₂ tv₂ → op v₁ v₂ = some res →
      ∃ tres, op tv₁ tv₂ = some tres ∧ Val.Inject f res tres)
    {args targs : List Val} {res : Val}
    (hargs : Val.InjectList f args targs)
    (hsem : Builtin.v2p op args = some res) :
    ∃ tres, Builtin.v2p op targs = some tres ∧ Val.Inject f res tres := by
  cases hargs with
  | nil => simp [Builtin.v2p] at hsem
  | cons h₁ ht =>
      cases ht with
      | nil => simp [Builtin.v2p] at hsem
      | cons h₂ ht₂ =>
          cases ht₂ with
          | nil => exact hop h₁ h₂ hsem
          | cons h₃ ht₃ => cases ht₃ <;> simp [Builtin.v2p] at hsem

private theorem n1t_inject {f : MemInj} (ty : Typ) {op : Val → Val}
    (hop : ∀ {v tv}, Val.Inject f v tv → Val.Inject f (op v) (op tv))
    {args targs : List Val} {res : Val}
    (hargs : Val.InjectList f args targs)
    (hsem : Builtin.n1t ty op args = some res) :
    ∃ tres, Builtin.n1t ty op targs = some tres ∧ Val.Inject f res tres := by
  unfold Builtin.n1t at hsem ⊢
  apply v1t_inject (hargs := hargs) (hsem := hsem)
  intro v tv h
  cases h with
  | int i => cases ty <;> simp <;> first | exact hop (.int i) | exact .undef _
  | long i => cases ty <;> simp <;> first | exact hop (.long i) | exact .undef _
  | float x => cases ty <;> simp <;> first | exact hop (.float x) | exact .undef _
  | single x => cases ty <;> simp <;> first | exact hop (.single x) | exact .undef _
  | undef tv => cases ty <;> simp <;> exact .undef _
  | ptr b ofs tb tofs delta hm ho => cases ty <;> simp <;> exact .undef _

private theorem n2t_inject {f : MemInj} (ty₁ ty₂ : Typ)
    {op : Val → Val → Val}
    (hop : ∀ {v₁ tv₁ v₂ tv₂}, Val.Inject f v₁ tv₁ →
      Val.Inject f v₂ tv₂ → Val.Inject f (op v₁ v₂) (op tv₁ tv₂))
    {args targs : List Val} {res : Val}
    (hargs : Val.InjectList f args targs)
    (hsem : Builtin.n2t ty₁ ty₂ op args = some res) :
    ∃ tres, Builtin.n2t ty₁ ty₂ op targs = some tres ∧ Val.Inject f res tres := by
  unfold Builtin.n2t at hsem ⊢
  apply v2t_inject (hargs := hargs) (hsem := hsem)
  intro v₁ tv₁ v₂ tv₂ h₁ h₂
  cases h₁ <;> cases ty₁ <;> (try simp only) <;> (try exact .undef _) <;>
    cases h₂ <;> cases ty₂ <;> (try simp only) <;>
    first | exact hop (by constructor) (by constructor) | exact .undef _

private theorem n1p_inject {f : MemInj} (ty : Typ) {op : Val → Option Val}
    (hop : ∀ {v tv res}, Val.Inject f v tv → op v = some res →
      ∃ tres, op tv = some tres ∧ Val.Inject f res tres)
    {args targs : List Val} {res : Val}
    (hargs : Val.InjectList f args targs)
    (hsem : Builtin.n1p ty op args = some res) :
    ∃ tres, Builtin.n1p ty op targs = some tres ∧ Val.Inject f res tres := by
  cases hargs with
  | nil => simp [Builtin.n1p, Builtin.v1p] at hsem
  | cons h₁ ht =>
      cases ht with
      | cons h₂ ht₂ => cases ht₂ <;> simp [Builtin.n1p, Builtin.v1p] at hsem
      | nil =>
          cases h₁ <;> cases ty <;>
            simp only [Builtin.n1p, Builtin.v1p] at hsem ⊢
          all_goals first
            | exact hop (by constructor) hsem
            | contradiction

private theorem select_inject {f : MemInj} (ty : Typ)
    {args targs : List Val} {res : Val}
    (hargs : Val.InjectList f args targs)
    (hsem : standardBuiltinSem (.BI_select ty) args = some res) :
    ∃ tres, standardBuiltinSem (.BI_select ty) targs = some tres ∧
      Val.Inject f res tres := by
  cases hargs with
  | nil => simp [standardBuiltinSem] at hsem
  | cons hc ht =>
      cases ht with
      | nil => simp [standardBuiltinSem] at hsem
      | cons h₁ ht₁ =>
          cases ht₁ with
          | nil => simp [standardBuiltinSem] at hsem
          | cons h₂ ht₂ =>
              cases ht₂ with
              | cons h₃ ht₃ => cases ht₃ <;> simp [standardBuiltinSem] at hsem
              | nil =>
                  cases hc with
                  | int i =>
                      simp only [standardBuiltinSem] at hsem ⊢
                      cases hsem
                      split <;> exact ⟨_, rfl, normalize_inject ty (by assumption)⟩
                  | _ => simp [standardBuiltinSem] at hsem

theorem builtinFunctionSem_inject (f : MemInj) (bf : StandardBuiltin)
    {args targs : List Val} {res : Val}
    (hargs : Val.InjectList f args targs)
    (hsem : builtinFunctionSem bf args = some res) :
    ∃ tres, builtinFunctionSem bf targs = some tres ∧ Val.Inject f res tres := by
  cases bf with
  | BI_select ty => exact select_inject ty hargs hsem
  | BI_fabs =>
      apply n1t_inject .Tfloat (hargs := hargs) (hsem := hsem)
      intro v tv h; cases h <;> simp <;> first | constructor | exact .undef _
  | BI_fabsf =>
      apply n1t_inject .Tsingle (hargs := hargs) (hsem := hsem)
      intro v tv h; cases h <;> simp <;> first | constructor | exact .undef _
  | BI_fsqrt =>
      apply n1t_inject .Tfloat (hargs := hargs) (hsem := hsem)
      intro v tv h; cases h <;> simp <;> first | constructor | exact .undef _
  | BI_negl =>
      apply n1t_inject .Tlong (hargs := hargs) (hsem := hsem)
      intro v tv h; cases h <;> simp <;> first | constructor | exact .undef _
  | BI_addl => exact v2t_inject addl_inject hargs hsem
  | BI_subl => exact v2t_inject subl_inject hargs hsem
  | BI_mull => exact v2t_inject mull_inject hargs hsem
  | BI_i16_bswap =>
      apply n1t_inject .Tint (hargs := hargs) (hsem := hsem)
      intro v tv h; cases h <;> simp <;> first | constructor | exact .undef _
  | BI_i32_bswap =>
      apply n1t_inject .Tint (hargs := hargs) (hsem := hsem)
      intro v tv h; cases h <;> simp <;> first | constructor | exact .undef _
  | BI_i64_bswap =>
      apply n1t_inject .Tlong (hargs := hargs) (hsem := hsem)
      intro v tv h; cases h <;> simp <;> first | constructor | exact .undef _
  | BI_unreachable => simp [builtinFunctionSem, standardBuiltinSem] at hsem
  | BI_i64_umulh =>
      apply n2t_inject .Tlong .Tlong (hargs := hargs) (hsem := hsem)
      intro v₁ tv₁ v₂ tv₂ h₁ h₂
      cases h₁ <;> cases h₂ <;> simp <;> first | constructor | exact .undef _
  | BI_i64_smulh =>
      apply n2t_inject .Tlong .Tlong (hargs := hargs) (hsem := hsem)
      intro v₁ tv₁ v₂ tv₂ h₁ h₂
      cases h₁ <;> cases h₂ <;> simp <;> first | constructor | exact .undef _
  | BI_i64_sdiv => exact v2p_inject divls_inject hargs hsem
  | BI_i64_udiv => exact v2p_inject divlu_inject hargs hsem
  | BI_i64_smod => exact v2p_inject modls_inject hargs hsem
  | BI_i64_umod => exact v2p_inject modlu_inject hargs hsem
  | BI_i64_shl =>
      apply v2t_inject (hargs := hargs) (hsem := hsem)
      intro v₁ tv₁ v₂ tv₂ h₁ h₂
      exact shll_inject h₁ h₂ rfl
  | BI_i64_shr =>
      apply v2t_inject (hargs := hargs) (hsem := hsem)
      intro v₁ tv₁ v₂ tv₂ h₁ h₂
      exact shrlu_inject h₁ h₂ rfl
  | BI_i64_sar =>
      apply v2t_inject (hargs := hargs) (hsem := hsem)
      intro v₁ tv₁ v₂ tv₂ h₁ h₂
      exact shrl_inject h₁ h₂ rfl
  | BI_i64_dtos =>
      apply n1p_inject .Tfloat (hargs := hargs) (hsem := hsem)
      intro v tv result h hresult
      cases h <;> simp at hresult ⊢
      rename_i x
      rcases hresult with ⟨a, ha, rfl⟩
      exact ⟨.Vlong a, ⟨a, ha, rfl⟩, .long a⟩
  | BI_i64_dtou =>
      apply n1p_inject .Tfloat (hargs := hargs) (hsem := hsem)
      intro v tv result h hresult
      cases h <;> simp at hresult ⊢
      rename_i x
      rcases hresult with ⟨a, ha, rfl⟩
      exact ⟨.Vlong a, ⟨a, ha, rfl⟩, .long a⟩
  | BI_i64_stod =>
      apply n1t_inject .Tlong (hargs := hargs) (hsem := hsem)
      intro v tv h; cases h <;> simp <;> first | constructor | exact .undef _
  | BI_i64_utod =>
      apply n1t_inject .Tlong (hargs := hargs) (hsem := hsem)
      intro v tv h; cases h <;> simp <;> first | constructor | exact .undef _
  | BI_i64_stof =>
      apply n1t_inject .Tlong (hargs := hargs) (hsem := hsem)
      intro v tv h; cases h <;> simp <;> first | constructor | exact .undef _
  | BI_i64_utof =>
      apply n1t_inject .Tlong (hargs := hargs) (hsem := hsem)
      intro v tv h; cases h <;> simp <;> first | constructor | exact .undef _
  | BI_fmin =>
      apply n2t_inject .Tfloat .Tfloat (hargs := hargs) (hsem := hsem)
      intro v₁ tv₁ v₂ tv₂ h₁ h₂
      cases h₁ <;> cases h₂ <;>
        simp [Builtin.floatMin] <;> first | constructor | exact .undef _
  | BI_fmax =>
      apply n2t_inject .Tfloat .Tfloat (hargs := hargs) (hsem := hsem)
      intro v₁ tv₁ v₂ tv₂ h₁ h₂
      cases h₁ <;> cases h₂ <;>
        simp [Builtin.floatMax] <;> first | constructor | exact .undef _

private theorem injectSeparated_refl (f : MemInj) (m₁ m₂ : Mem) :
    Mem.InjectSeparated f f m₁ m₂ := by
  intro b₁ b₂ delta hn hm
  rw [hn] at hm
  contradiction

theorem knownBuiltinSem_inject_wf (bf : StandardBuiltin) :
    ExtcallInjectWf (KnownBuiltinSem bf) := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂
    hs hcall hm hargs hwf₁ hwf₁'
  cases hcall with
  | known_builtin_sem_intro vres m hsem =>
      obtain ⟨tres, htsem, hinj⟩ := builtinFunctionSem_inject f bf hargs hsem
      refine ⟨f, tres, m₁', .known_builtin_sem_intro vargs₂ tres m₁' htsem,
        hinj, hm, Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _,
        MemInj.incr_refl f, injectSeparated_refl f m₁ m₁', hwf₁, hwf₁'⟩

private theorem pmapGetSetNe {A : Type} {p q : Positive} (h : p ≠ q)
    (v : A) (m : PMap A) : PMap.get p (PMap.set q v m) = PMap.get p m := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_ne h]

private theorem pmapGetSetSame {A : Type} {p : Positive} (hp : 1 ≤ p)
    (v : A) (m : PMap A) : PMap.get p (PMap.set p v m) = v := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_same hp]
  simp

theorem storeUnchangedOn {P : Mem.LocPred} {chunk : MemoryChunk}
    {m m' : Mem} {stored : Block} {ofs : Int} {v : Val}
    (hpos : 1 ≤ stored) (hs : Mem.store chunk m stored ofs v = some m')
    (hout : ∀ i, ofs ≤ i → i < ofs + chunk.size → ¬ P stored i) :
    Mem.UnchangedOn P m m' where
  nextblock := by rw [Mem.nextblock_store hs]; exact Nat.le_refl _
  perm := by intros; exact (Mem.perm_store hs).symm
  contents := by
    intro b i hP _ _
    unfold Mem.store at hs
    split at hs
    · cases hs
      simp only
      by_cases heq : b = stored
      · subst b
        rw [pmapGetSetSame hpos]
        apply Mem.get_setN_outside
        by_cases hlo : i < ofs
        · exact Or.inl hlo
        · right
          have hlen : ((encodeVal chunk v).length : Int) = chunk.size := by
            rw [Mem.encodeVal_length]
            cases chunk <;> rfl
          rw [hlen]
          by_cases hhi : ofs + chunk.size ≤ i
          · exact hhi
          · exact absurd hP (hout i (by omega) (by omega))
      · apply congrArg (ZMap.get i)
        exact pmapGetSetNe heq _ _
    · contradiction

theorem rangePermAt {m : Mem} {b : Block} {lo hi i : Int}
    {k : PermKind} {p : Permission}
    (hr : Mem.rangePerm m b lo hi k p = true) (hlo : lo ≤ i) (hhi : i < hi) :
    Mem.perm m b i k p = true := by
  rw [Mem.rangePerm] at hr
  split at hr
  · simp only [Bool.and_eq_true] at hr
    by_cases heq : i = lo
    · subst i
      exact hr.1
    · exact rangePermAt hr.2 (by omega) hhi
  · omega
termination_by (hi - lo).toNat
decreasing_by omega

theorem volatileStoreSem_inject_wf (chunk : MemoryChunk) :
    ExtcallInjectWf (VolatileStoreSem chunk) := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f tm₁ vargs₂
    hs hcall hinj hargs hwf htwf
  cases hcall with
  | volatile_store_sem_intro b ofs m v t m₂ hstore =>
      cases hargs with
      | cons hp htail =>
          rename_i tptr ttail
          cases htail with
          | cons hv hnil =>
              rename_i tv tvtail
              cases hnil
              cases hstore with
              | volatile_store_vol id ev v hvol hfind hevent =>
                  cases hp with
                  | ptr _ _ tb tofs delta hmap hoff =>
                      have hsource : VolatileStore ge₁ chunk m₁ b ofs v
                          [.Event_vstore chunk id ofs ev] m₁ :=
                        .volatile_store_vol chunk m₁ b ofs id ev v hvol hfind hevent
                      obtain ⟨htarget, hmem⟩ :=
                        volatileStore_inject_of_volatile hs hsource hvol
                          (.ptr b ofs tb tofs delta hmap hoff) hv hinj
                      refine ⟨f, .Vundef, tm₁,
                        .volatile_store_sem_intro _ _ _ _ _ _ htarget,
                        .undef _, hmem, Mem.unchangedOn_refl _ _,
                        Mem.unchangedOn_refl _ _, MemInj.incr_refl f,
                        injectSeparated_refl f m₁ tm₁, hwf, htwf⟩
              | volatile_store_nonvol v m₂ hnon hstore =>
                  cases hp with
                  | ptr _ _ tb tofs delta hmap hoff =>
                      have hva : Mem.validAccess m₁ chunk b
                          (Ptrofs.unsigned ofs) .Writable = true := by
                        unfold Mem.store at hstore
                        split at hstore
                        · assumption
                        · contradiction
                      have hvaParts : Mem.rangePerm m₁ b (Ptrofs.unsigned ofs)
                          (Ptrofs.unsigned ofs + chunk.size) .Cur .Writable = true ∧
                          zdivides chunk.align (Ptrofs.unsigned ofs) = true := by
                        simpa only [Mem.validAccess, Bool.and_eq_true] using hva
                      have hmax := hwf.cur_range_implies_max hvaParts.1
                      have htva := Mem.validAccess_inject hinj hmap hmax hva
                      have hsize : 0 < chunk.size := by cases chunk <;> decide
                      have hfirst := Mem.rangePerm_first
                        (show Ptrofs.unsigned ofs < Ptrofs.unsigned ofs + chunk.size by omega)
                        hvaParts.1
                      have hfirstMax := hwf.readable_max_nonempty (by
                        unfold Mem.perm permOrder' Permission.order Permission.rank at hfirst ⊢
                        cases hacc : PMap.get b m₁.memAccess (Ptrofs.unsigned ofs) .Cur with
                        | none => simp [hacc] at hfirst
                        | some p => cases p <;> simp [hacc] at hfirst ⊢)
                      have haddr := Mem.address_inject hinj ofs hmap (Or.inl hfirstMax)
                      have htargetOfs : Ptrofs.unsigned tofs =
                          Ptrofs.unsigned ofs + delta := by rw [hoff]; exact haddr
                      have htva' : Mem.validAccess tm₁ chunk tb
                          (Ptrofs.unsigned tofs) .Writable = true := by
                        rw [htargetOfs]
                        exact htva
                      obtain ⟨tm₂, htstore⟩ : ∃ tm₂,
                          Mem.store chunk tm₁ tb (Ptrofs.unsigned tofs) tv = some tm₂ := by
                        unfold Mem.store
                        rw [if_pos htva']
                        exact ⟨_, rfl⟩
                      have htargetPoint := hinj.core.perm b tb delta
                        (Ptrofs.unsigned ofs) .Cur .Writable hmap hfirst
                      have hmem := Mem.store_mapped_inject_wf hwf
                        (hwf.block_pos_of_perm hfirst)
                        (htwf.block_pos_of_perm htargetPoint) hinj hstore
                        (show Mem.store chunk tm₁ tb
                            (Ptrofs.unsigned ofs + delta) tv = some tm₂ by
                          rw [← htargetOfs]
                          exact htstore)
                        hmap hv
                      have htargetNonvol : ge₂.blockIsVolatile tb = false := by
                        rw [hs.volatileSymbols b tb delta hmap]
                        exact hnon
                      refine ⟨f, .Vundef, tm₂,
                        .volatile_store_sem_intro _ _ _ _ _ _
                          (.volatile_store_nonvol chunk tm₁ tb tofs tv tm₂
                            htargetNonvol htstore),
                        .undef _, hmem, ?_, ?_, MemInj.incr_refl f,
                        injectSeparated_refl f m₁ tm₁,
                        volatileStoreSem_preservesWf chunk ge₁ _ m₁ E0 .Vundef m₂
                          (.volatile_store_sem_intro _ _ _ _ _ _
                            (.volatile_store_nonvol chunk m₁ b ofs v m₂ hnon hstore)) hwf,
                        volatileStoreSem_preservesWf chunk ge₂ _ tm₁ E0 .Vundef tm₂
                          (.volatile_store_sem_intro _ _ _ _ _ _
                            (.volatile_store_nonvol chunk tm₁ tb tofs tv tm₂
                              htargetNonvol htstore)) htwf⟩
                      · apply storeUnchangedOn (hwf.block_pos_of_perm hfirst) hstore
                        intro i _ _ hunmapped
                        unfold Mem.LocUnmapped MemInj.Unmapped at hunmapped
                        rw [hmap] at hunmapped
                        contradiction
                      · apply storeUnchangedOn (htwf.block_pos_of_perm htargetPoint) htstore
                        intro i hlo hhi hout
                        have hsourceRange := hwf.writable_range_max_nonempty hvaParts.1
                        have hpmax : Mem.perm m₁ b (i - delta) .Max .Nonempty = true :=
                          rangePermAt hsourceRange (by rw [htargetOfs] at hlo; omega)
                            (by rw [htargetOfs] at hhi; omega)
                        have hfalse := hout b delta hmap
                        rw [hpmax] at hfalse
                        contradiction

/-- Assemble the pure/volatile fields while keeping allocation-oriented calls
explicit.  This is useful independently of the memory-backed proof module. -/
theorem builtinExternalInjectWfOfAlloc
    (malloc : ExtcallInjectWf ExtcallMallocSem)
    (free : ExtcallInjectWf ExtcallFreeSem)
    (memcpy : ∀ sz al, ExtcallInjectWf (ExtcallMemcpySem sz al)) :
    BuiltinExternalInjectWf where
  knownBuiltin := knownBuiltinSem_inject_wf
  volatileLoad := volatileLoadSem_inject_wf
  volatileStore := volatileStoreSem_inject_wf
  malloc := malloc
  free := free
  memcpy := memcpy

end CompCert
