/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcPure
import CompCert.Common.ValuesArithmeticRettypeProof

/-!
# `ntohl`, `ntohs`, `htonl`, `htons` as external-call specifications

POSIX `<arpa/inet.h>`: `htonl` / `htons` convert a 32-bit / 16-bit value
from host to network byte order (big-endian), `ntohl` / `ntohs` the reverse.
x86-64 is little-endian, so each of the four functions reverses the bytes of
its argument: `ntohl = htonl = bswap32`, `ntohs = htons = bswap16`.

The exporter compiles a call to these functions declared by
`<arpa/inet.h>` on x86-64 to `EF_external`s with the signatures
`(sig (xint) xint (cc none f f))` for `ntohl` / `htonl` (`uint32_t`,
`sig32`) and `(sig (xint16u) xint16u (cc none f f))` for `ntohs` / `htons`
(`uint16_t`, `sig16`).

With `LibcPure.PureSem`: the argument is `Vint a`; `ntohl` / `htonl` return
the four bytes of `a` in reverse order; `ntohs` / `htons` return the two low
bytes of `a` swapped, as a value of `0 … 65535` (the result is zero-extended
from 16 bits, as the `uint16_t` result type requires; the high half of the
argument is ignored, as with the `uint16_t` parameter, which the caller has
already converted).  These functions are total on integers: the only stuck
call is one whose argument is not an integer (e.g. `Vundef`).  Memory is
unchanged and no event is emitted.

Results: `ntohlSem_props`, `ntohsSem_props` (also used for `htonl`, `htons`);
the executable versions are `LibcPure.pureExec`; `byteOrder_nonvacuous`:
`ntohl(0x01020304) = 0x04030201`, `ntohs(0x0102) = 0x0201`, and an
undefined argument is stuck.
-/

namespace SafeCompCert
namespace LibcByteOrder

open CompCert
open LibcExtSpec
open LibcPure

/-- The CompCert signature of `uint32_t ntohl(uint32_t)` and `htonl`. -/
def sig32 : Signature := ⟨[.Xint], .Xint, ccDefault⟩

/-- The CompCert signature of `uint16_t ntohs(uint16_t)` and `htons`. -/
def sig16 : Signature := ⟨[.Xint16unsigned], .Xint16unsigned, ccDefault⟩

/-- Byte `k` (from the least significant) of a non-negative integer. -/
def byteAt (u : Int) (k : Nat) : Int := (u / 2 ^ (8 * k)) % 256

/-- The four bytes of a 32-bit integer in reverse order. -/
def bswap32 (a : I32) : I32 :=
  let u := Wrd.unsigned a
  Wrd.repr 32 (byteAt u 0 * 2 ^ 24 + byteAt u 1 * 2 ^ 16 + byteAt u 2 * 2 ^ 8 + byteAt u 3)

/-- The two low bytes of a 32-bit integer swapped, zero-extended from 16
bits. -/
def bswap16 (a : I32) : I32 :=
  let u := Wrd.unsigned a
  Wrd.zeroExt 16 (Wrd.repr 32 (byteAt u 0 * 2 ^ 8 + byteAt u 1))

def fn32 (a : I32) : Option I32 := some (bswap32 a)
def fn16 (a : I32) : Option I32 := some (bswap16 a)

/-- The table entries. -/
def ntohlSpec : FunSpec := ⟨"ntohl", sig32, PureSem fn32⟩
def ntohsSpec : FunSpec := ⟨"ntohs", sig16, PureSem fn16⟩
def htonlSpec : FunSpec := ⟨"htonl", sig32, PureSem fn32⟩
def htonsSpec : FunSpec := ⟨"htons", sig16, PureSem fn16⟩

theorem ntohlSem_props : FunPropsDet (PureSem fn32) sig32 :=
  pureSem_props fn32 sig32 (fun _ _ _ => rfl)

theorem ntohsSem_props : FunPropsDet (PureSem fn16) sig16 :=
  pureSem_props fn16 sig16 (by
    intro a r h
    simp only [fn16, Option.some.injEq] at h
    subst h
    simp [sig16, Val.hasRettype, Val.hasXTypeCommon, bswap16, Val.zeroExtIdem16])

theorem exec32_sound {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : pureExec fn32 vargs m = some (v, m')) (ge : Senv) :
    PureSem fn32 ge vargs m E0 v m' := pureExec_sound h ge

theorem exec32_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : PureSem fn32 ge vargs m t v m') :
    t = E0 ∧ pureExec fn32 vargs m = some (v, m') := pureExec_complete h

theorem exec16_sound {vargs : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : pureExec fn16 vargs m = some (v, m')) (ge : Senv) :
    PureSem fn16 ge vargs m E0 v m' := pureExec_sound h ge

theorem exec16_complete {ge : Senv} {vargs : List Val} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (h : PureSem fn16 ge vargs m t v m') :
    t = E0 ∧ pureExec fn16 vargs m = some (v, m') := pureExec_complete h

/-! ## Non-vacuity -/

theorem undef_stuck (fn : I32 → Option I32) (ge : Senv) (m : Mem) (t : Trace) (v : Val)
    (m' : Mem) : ¬ PureSem fn ge [.Vundef] m t v m' := by
  intro h; cases h

/-- **Non-vacuity**: `ntohl(0x01020304)` is `0x04030201` and `ntohs(0x0102)`
is `0x0201`; a call with an undefined argument has no transition. -/
theorem byteOrder_nonvacuous (ge : Senv) :
    Mem.Wf Mem.empty ∧
      PureSem fn32 ge [.Vint 0x01020304] Mem.empty E0 (.Vint 0x04030201) Mem.empty ∧
      PureSem fn16 ge [.Vint 0x0102] Mem.empty E0 (.Vint 0x0201) Mem.empty ∧
      (∀ v m', ¬ PureSem fn32 ge [.Vundef] Mem.empty E0 v m') ∧
      (∀ v m', ¬ PureSem fn16 ge [.Vundef] Mem.empty E0 v m') :=
  ⟨Mem.wf_empty, .intro _ _ _ (by decide +kernel), .intro _ _ _ (by decide +kernel),
    undef_stuck _ ge _ _, undef_stuck _ ge _ _⟩

end LibcByteOrder
end SafeCompCert
