/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.LocalStore.Step
import SafeCompCert.LibcExtSpec
import SafeCompCert.LibcStrlen
import SafeCompCert.LibcMemcpy
import SafeCompCert.LibcMemset
import SafeCompCert.LibcPutchar

/-!
# Local store: libc functions satisfy the external-call hypothesis

A non-trivial witness of `ExtHides`: the external specification `libcMini` built with
`LibcExtSpec.ofTable` from the verifier's relational specifications of
`strlen`, `memcpy`, `memset` and `putchar`, with no other external function.

* `strlen_hides`, `putchar_hides`: the memory is unchanged and the result is an integer;
* `memcpy_hides`, `memset_hides`: bytes read from memory (or constant bytes) are stored into the
  destination, which is a clean pointer argument, and the destination is returned;
* `ofTable_hides`: the table dispatch inherits `ExtHides` from its entries and its fallback;
* `libcMini_hides : ExtHides libcMini`.

The other entries of `LibcSpec.libc` follow the same patterns (pure functions, byte stores into an
argument block, `EF_malloc`-like allocation, output events).
-/

namespace SafeCompCert
namespace CsemDirect
namespace LocalStore

open CompCert
open LibcExtSpec

theorem strlen_hides : ExtcallHidesSet LibcStrlen.StrlenSem :=
  extcallHidesSet_of_pure fun _ _ _ _ _ _ h => by cases h; exact ⟨rfl, by simp⟩

theorem putchar_hides : ExtcallHidesSet LibcPutchar.PutcharSem :=
  extcallHidesSet_of_pure fun _ _ _ _ _ _ h => by cases h; exact ⟨rfl, by simp⟩

theorem memcpy_libc_hides : ExtcallHidesSet LibcMemcpy.MemcpySem := by
  intro B ge vargs m t vres m' hs hwf hok hargs _ _
  cases hs with
  | intro bd od bs os n _ bytes _ _ _ _ hl hst =>
      have hd : ValOk B m.nextblock (.Vptr bd od) := hargs _ List.mem_cons_self
      obtain ⟨h1, h2, h3, h4⟩ := storebytes_facts hst hwf hok (loadbytes_ok hok hl)
      exact ⟨h1, h2, by rw [h3]; exact hd, h4 B (valOk_ptr.1 hd).2⟩

theorem memset_hides : ExtcallHidesSet LibcMemset.MemsetSem := by
  intro B ge vargs m t vres m' hs hwf hok hargs _ _
  cases hs with
  | intro bd od c n _ _ _ hst =>
      have hd : ValOk B m.nextblock (.Vptr bd od) := hargs _ List.mem_cons_self
      have hb : ∀ x ∈ LibcMemset.fillBytes c n, MvOk B m.nextblock x := by
        intro x hx
        simp only [LibcMemset.fillBytes, List.mem_map] at hx
        obtain ⟨_, _, rfl⟩ := hx
        exact .byte _
      obtain ⟨h1, h2, h3, h4⟩ := storebytes_facts hst hwf hok hb
      exact ⟨h1, h2, by rw [h3]; exact hd, h4 B (valOk_ptr.1 hd).2⟩

theorem noExternals_hides : ExtHides ExtSpecNonVacuity.noExternals :=
  ⟨fun _ _ => extcallHidesSet_of_noTransition fun _ _ _ _ _ _ h => h,
   fun _ _ => extcallHidesSet_of_noTransition fun _ _ _ _ _ _ h => h⟩

/-- The table dispatch keeps the protected blocks hidden if its entries and its fallback do. -/
theorem ofTable_hides {tbl : List FunSpec} {fallback : ExtSpec}
    (he : ∀ e ∈ tbl, ExtcallHidesSet e.sem) (hf : ExtHides fallback) :
    ExtHides (ofTable tbl fallback) :=
  ⟨ofTable_forall (fun _ sem => ExtcallHidesSet sem) he hf.1, hf.2⟩

/-- `strlen`, `memcpy`, `memset`, `putchar`; no other external function. -/
def libcMini : ExtSpec :=
  ofTable [LibcStrlen.strlenSpec, LibcMemcpy.memcpySpec, LibcMemset.memsetSpec,
    LibcPutchar.putcharSpec] ExtSpecNonVacuity.noExternals

theorem libcMini_hides : ExtHides libcMini := by
  apply ofTable_hides _ noExternals_hides
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact strlen_hides
  · exact memcpy_libc_hides
  · exact memset_hides
  · exact putchar_hides

end LocalStore
end CsemDirect
end SafeCompCert
