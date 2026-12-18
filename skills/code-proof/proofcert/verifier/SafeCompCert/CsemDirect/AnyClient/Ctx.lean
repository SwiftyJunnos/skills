/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.AnyClient.Contains
import SafeCompCert.CsemDirect.WP.LocalMem

/-!
# Proof contexts generic in the client program

Track `csd-px1` (journal `docs/csemdirect/JOURNAL-px1.md`).

The program logic's context `WP.Ctx` already has the program as a field; what fixed it in the
pilots is how the context was built (`genvOk_p` from a kernel computation on one `p`) and the
program facts the proofs consumed (`entryCheck`/`frameCheck` decided on `p`'s composite
environment, callee symbols and pointers as concrete blocks). Here, for **any** program `p` that
passes the local-store check (the second half of the approved scope premise):

* `Ctx.ofClient S hS p hp` (no callee hypothesis) and `Ctx.ofClientTable S p hS hp fds sp` (a table
  of mutually recursive functions): the contexts of `WP.Ctx`/`WP.Ctx.ofTable` with
  `GenvOk (globalenvC p)` from `LocalStore.genvOk_of_check`;
* `table_ok_client`: `WP.table_ok` in such a client;
* entry rules taking the checks on a **reference** composite environment `ce₀` (e.g. that of the
  library's own program, where `decide` computes them) and the agreement of the client's environment
  with `ce₀` on the top-level tags of the function's declarations (`CeAgree`, trivial for scalar
  declarations): `wp_entry_loc_client`, `table_entry_loc_client`, `wp_entry_locA_client`,
  `table_entry_locA_client`.

Body proofs then take the program as a variable; the callee facts (`LibCallee`, from
`containsC_fun`) enter the local context, where `csp_fact` (`assumption`) finds them.
-/

namespace SafeCompCert
namespace CsemDirect
namespace AnyClient

open CompCert
open WP

universe u v

/-- The context of the non-recursive proofs in a client `p` (no callee hypothesis). -/
def Ctx.ofClient (S : ExtSpec) (hS : LocalStore.ExtHides S) (p : CsyntaxProgram)
    (hp : LocalStore.checkProgram p = true) : WP.Ctx :=
  { S := S, p := p, hS := hS, hge := LocalStore.genvOk_of_check hp, E := fun _ => True,
    E_mono := fun _ h => h }

@[simp] theorem Ctx.ofClient_S {S : ExtSpec} {hS : LocalStore.ExtHides S} {p : CsyntaxProgram}
    {hp : LocalStore.checkProgram p = true} : (Ctx.ofClient S hS p hp).S = S := rfl

@[simp] theorem Ctx.ofClient_p {S : ExtSpec} {hS : LocalStore.ExtHides S} {p : CsyntaxProgram}
    {hp : LocalStore.checkProgram p = true} : (Ctx.ofClient S hS p hp).p = p := rfl

/-- The context of a table of (mutually recursive) functions in a client `p`. -/
def Ctx.ofClientTable (S : ExtSpec) (p : CsyntaxProgram) (hS : LocalStore.ExtHides S)
    (hp : LocalStore.checkProgram p = true) {ι : Sort v} (fds : ι → CFundefC)
    (sp : ι → Spec.{u}) : WP.Ctx :=
  WP.Ctx.ofTable S p hS (LocalStore.genvOk_of_check hp) fds sp

/-- `callOK_of_wp`-style conclusion in a client: body judgements at every index give `SpecOK`. -/
theorem specOK_client {S : ExtSpec} {hS : LocalStore.ExtHides S} {p : CsyntaxProgram}
    {hp : LocalStore.checkProgram p = true} {fd : CFundefC} {sp : Spec.{u}}
    (h : ∀ m args x, sp.Pre m args x → Flat (globalenvC p) fd m args → ∀ n,
      Wp (Ctx.ofClient S hS p hp) (sp.Post x args m) n E0 (.Callstate fd args .Kstop m)) :
    Transport.SpecOK S p fd (sp.full (globalenvC p) fd) :=
  specOK_of_wp (c := Ctx.ofClient S hS p hp) (fun _ => trivial) h

/-- `WP.table_ok` in a client. -/
theorem table_ok_client {S : ExtSpec} {p : CsyntaxProgram} {hS : LocalStore.ExtHides S}
    {hp : LocalStore.checkProgram p = true} {ι : Sort v} {fds : ι → CFundefC}
    {sp : ι → Spec.{u}}
    (h : ∀ i m args x, (sp i).Pre m args x → Flat (globalenvC p) (fds i) m args →
      (∃ t' s', Cstrategy.Step S (globalenvC p) (.Callstate (fds i) args .Kstop m) t' s') ∧
      ∀ t' s', Cstrategy.Step S (globalenvC p) (.Callstate (fds i) args .Kstop m) t' s' →
        ∀ n, Wp (Ctx.ofClientTable S p hS hp fds sp) ((sp i).Post x args m) n t' s') :
    ∀ i, Transport.SpecOK S p (fds i) ((sp i).full (globalenvC p) (fds i)) :=
  WP.table_ok (hge := LocalStore.genvOk_of_check hp) h

/-! ## Entry rules from checks on a reference composite environment -/

variable {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace} {k : Cont}
  {f : Function} {m₀ : Mem}

theorem entryCheck_client {ce₀ : CompositeEnv} (hchk : entryCheck ce₀ f = true)
    (hag : CeAgree c.ge.genvCenv ce₀ (declTags f)) : entryCheck c.ge.genvCenv f = true := by
  rw [entryCheck_agree hag]; exact hchk

theorem frameCheck_client {ce₀ : CompositeEnv} (hfc : frameCheck ce₀ f = true)
    (hag : CeAgree c.ge.genvCenv ce₀ (declTags f)) : frameCheck c.ge.genvCenv f = true := by
  rw [frameCheck_agree hag]; exact hfc

/-- **Function entry in a client** (`WP.wp_entry_loc`), the checks computed on `ce₀`. -/
theorem wp_entry_loc_client {ce₀ : CompositeEnv} {args : List Val}
    (hchk : entryCheck ce₀ f = true) (hfc : frameCheck ce₀ f = true)
    (hag : CeAgree c.ge.genvCenv ce₀ (declTags f))
    (hlen : args.length = f.fnParams.length) (hwf : Mem.Wf m₀)
    (hw : ∀ e m₂, Loc c.ge f e m₀ (fun _ _ => False) m₂ (entryVals f args) →
      Wp c Q n t (.State f f.fnBody k e m₂)) :
    Wp c Q n t (.Callstate (.Internal f) args k m₀) :=
  wp_entry_loc (entryCheck_client hchk hag) (frameCheck_client hfc hag) hlen hwf hw

/-- **Function entry in a client, table form** (`WP.table_entry_loc`). -/
theorem table_entry_loc_client {ce₀ : CompositeEnv} {args : List Val}
    (hchk : entryCheck ce₀ f = true) (hfc : frameCheck ce₀ f = true)
    (hag : CeAgree c.ge.genvCenv ce₀ (declTags f))
    (hlen : args.length = f.fnParams.length) (hwf : Mem.Wf m₀)
    (hw : ∀ e m₂, Loc c.ge f e m₀ (fun _ _ => False) m₂ (entryVals f args) → ∀ n,
      Wp c Q n E0 (.State f f.fnBody .Kstop e m₂)) :
    (∃ t' s', Cstrategy.Step c.S c.ge (.Callstate (.Internal f) args .Kstop m₀) t' s') ∧
      ∀ t' s', Cstrategy.Step c.S c.ge (.Callstate (.Internal f) args .Kstop m₀) t' s' →
        ∀ n, Wp c Q n t' s' :=
  table_entry_loc (entryCheck_client hchk hag) (frameCheck_client hfc hag) hlen hwf hw

/-- **Function entry with memory-resident locals in a client** (`WP.wp_entry_locA`). -/
theorem wp_entry_locA_client {ce₀ : CompositeEnv} {args : List Val}
    (hchk : entryCheck ce₀ f = true) (hag : CeAgree c.ge.genvCenv ce₀ (declTags f))
    (hlen : args.length = f.fnParams.length) (hwf : Mem.Wf m₀)
    (hw : ∀ e m₂, Loc c.ge f e m₀ (fun _ _ => False) m₂ (entryVals f args) →
      UndefVars c.ge f m₀.nextblock m₂ → Wp c Q n t (.State f f.fnBody k e m₂)) :
    Wp c Q n t (.Callstate (.Internal f) args k m₀) :=
  wp_entry_locA (entryCheck_client hchk hag) hlen hwf hw

/-- **Function entry with memory-resident locals in a client, table form**
(`WP.table_entry_locA`). -/
theorem table_entry_locA_client {ce₀ : CompositeEnv} {args : List Val}
    (hchk : entryCheck ce₀ f = true) (hag : CeAgree c.ge.genvCenv ce₀ (declTags f))
    (hlen : args.length = f.fnParams.length) (hwf : Mem.Wf m₀)
    (hw : ∀ e m₂, Loc c.ge f e m₀ (fun _ _ => False) m₂ (entryVals f args) →
      UndefVars c.ge f m₀.nextblock m₂ → ∀ n, Wp c Q n E0 (.State f f.fnBody .Kstop e m₂)) :
    (∃ t' s', Cstrategy.Step c.S c.ge (.Callstate (.Internal f) args .Kstop m₀) t' s') ∧
      ∀ t' s', Cstrategy.Step c.S c.ge (.Callstate (.Internal f) args .Kstop m₀) t' s' →
        ∀ n, Wp c Q n t' s' :=
  table_entry_locA (entryCheck_client hchk hag) hlen hwf hw

end AnyClient
end CsemDirect
end SafeCompCert
