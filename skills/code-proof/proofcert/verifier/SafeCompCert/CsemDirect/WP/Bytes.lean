/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.WP.Vocab
import SafeCompCert.CsemDirect.WP.Loc
import SafeCompCert.CsemDirect.Mem.LoadBytes
import SafeCompCert.CsemDirect.LibMem.Perm

/-!
# `CsemWP`: byte buffers (`BytesIn`)

Reading the bytes of a caller's buffer `BytesIn m₀ b o bytes` from a body's memory (`Loc` with a
footprint that misses the buffer): the `unsigned char` load of byte `i` (`bytesIn_load`,
`loc_load_byte`), the permissions of the buffer and the validity of its pointer
(`bytesIn_perm`, `loc_weakValid`).  The facts about `Mem` alone (`decode_byte`, `bytesIn_load`,
`bytesIn_perm`, `perm_nonempty'`) are the library memory vocabulary's (`CsemDirect/LibMem/Perm.lean`,
track `csd-px2`); they are kept here under their names, as one-line instances.
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert

theorem decode_byte (d : UInt8) :
    decodeVal .Mint8unsigned [byteMv d] = .Vint (Wrd.repr 32 (d.toNat : Int)) :=
  LibMem.decodeVal_byte d

/-- Byte `i` of a `BytesIn` range, as an `unsigned char` load. -/
theorem bytesIn_load {m : Mem} {b : Block} {o : Int} {bs : List UInt8} (hB : BytesIn m b o bs)
    {i : Nat} (hi : i < bs.length) :
    Mem.load .Mint8unsigned m b (o + i) = some (.Vint (Wrd.repr 32 (bs[i].toNat : Int))) :=
  LibMem.load_byte_of_loadbytes hB hi

/-- The bytes of a `BytesIn` range are readable. -/
theorem bytesIn_perm {m : Mem} {b : Block} {o : Int} {bs : List UInt8} (hB : BytesIn m b o bs)
    {x : Int} (h1 : o ≤ x) (h2 : x < o + bs.length) : Mem.perm m b x .Cur .Readable = true :=
  LibMem.perm_of_loadbytes hB h1 h2

theorem perm_nonempty' {m : Mem} {b : Block} {o : Int} {k : PermKind} {p : Permission}
    (h : Mem.perm m b o k p = true) : Mem.perm m b o k .Nonempty = true :=
  LibMem.perm_nonempty h

variable {ge : CGenv} {f : Function} {e : CEnv} {m₀ m : Mem} {W : Mem.LocPred}
  {vs : List (Option Val)}

/-- Byte `i` of a caller's buffer, read in the body (`unsigned char` load at an address `P`
whose offset is `o + i`). -/
theorem loc_load_byte (hL : Loc ge f e m₀ W m vs) {b : Block} {o : Int} {bytes : List UInt8}
    (hB : BytesIn m₀ b o bytes) (hW : ∀ x, ¬ W b x) {P : Ptrofs} {i : Nat}
    (hP : Ptrofs.unsigned P = o + i) (hi : i < bytes.length) :
    Mem.loadv .Mint8unsigned m (.Vptr b P) = some (.Vint (Wrd.repr 32 (bytes[i].toNat : Int))) := by
  simp only [Mem.loadv, hP]
  exact loc_load hL (bytesIn_load hB hi) (fun _ _ _ => hW _)

/-- A pointer into (or one past) a caller's buffer is weakly valid in the body. -/
theorem loc_weakValid (hL : Loc ge f e m₀ W m vs) {b : Block} {o : Int}
    (hw : Mem.weakValidPointer m₀ b o = true) (hW : ∀ x, ¬ W b x) :
    Mem.weakValidPointer m b o = true := by
  simp only [Mem.weakValidPointer, Mem.validPointer, Bool.or_eq_true] at hw ⊢
  rcases hw with h | h
  · exact Or.inl (by rw [← hL.perm (lt_of_perm hL.wf₀ h) (hW _)]; exact h)
  · exact Or.inr (by rw [← hL.perm (lt_of_perm hL.wf₀ h) (hW _)]; exact h)

/-- The start of a non-empty caller's buffer is weakly valid in the body. -/
theorem loc_weakValid_bytes (hL : Loc ge f e m₀ W m vs) {b : Block} {o : Int}
    {bytes : List UInt8} (hB : BytesIn m₀ b o bytes) (hn : 0 < bytes.length) (hW : ∀ x, ¬ W b x) :
    Mem.weakValidPointer m b o = true := by
  refine loc_weakValid hL ?_ hW
  simp only [Mem.weakValidPointer, Mem.validPointer, Bool.or_eq_true]
  exact Or.inl (perm_nonempty' (bytesIn_perm hB (Int.le_refl _) (by omega)))

/-- `p == NULL` for a weakly valid pointer `p` (both operands of pointer type): `0`. -/
theorem cmp_eq_null {ce : CompositeEnv} {m : Mem} {b : Block} {o : Ptrofs} {n : Wrd 64}
    {t1 t2 : CType} {a1 a2 : Attr} (hn : n = Wrd.repr 64 0)
    (hw : Mem.weakValidPointer m b (Ptrofs.unsigned o) = true) :
    semBinaryOperation ce .Oeq (.Vptr b o) (.Tpointer t1 a1) (.Vlong n) (.Tpointer t2 a2) m =
      some (Val.ofBool false) := by
  subst hn
  simp only [Mem.weakValidPointer] at hw
  simp only [semBinaryOperation, semCmp, classifyCmp, typeconv, cmpPtr, Archi.ptr64, if_true,
    Val.cmpluBool, Bool.not_true, Bool.false_eq_true, if_false, hw, Bool.and_true]
  rfl

end WP
end CsemDirect
end SafeCompCert
