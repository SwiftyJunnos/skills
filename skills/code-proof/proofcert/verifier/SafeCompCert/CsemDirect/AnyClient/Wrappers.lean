/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.AnyClient.TCBAny
import SafeCompCert.CsemDirect.WP.Call
import SafeCompCert.CsemDirect.EntryInv.Theorems
import SafeCompCert.CsemDirect.AnyClient.Contains

/-!
# From per-function judgements to the any-client and library-contract statements

Track `csd-px1` (journal `docs/csemdirect/JOURNAL-px1.md`).

Conclusions in the trusted vocabulary (`CsemTCB.CSem_fun_safe`, `CSem_fun_spec_holds`,
`CSem_lib_contract`, `ContainsC`, `libView`, `LawFamily`, `FunContract`) and in the
any-client forms of `AnyClient/TCBAny.lean` (`TCB.CSem_fun_safe_any`, `TCB.CSem_fun_spec_holds_any`,
`TCB.CSem_lib_contract_any`, over the approved premise `TCB.SafeCAcceptedWF`):

* **fixed program** (`fun_safe_of_specOK`, `fun_spec_holds_of_specOK`; with an extra entry
  invariant `R`: `specWithInv`, `specOK_withInv`, `fun_safe_of_specOK_inv`,
  `fun_spec_holds_of_specOK_inv`): a `Transport.SpecOK` of a
  program-logic specification (`WP.Spec.full`, flat entry facts added) at the function found under
  the name `f` gives the trusted statement, through the generic transport and the entry invariant
  `EntryInv.reachCallInv_kstop` (no open hypothesis);
* **any client** (`fun_safe_any_of_specOK`, `fun_spec_holds_any_of_specOK`): the same for a library
  function `e ∈ F.funs`, from `SpecOK` in every client satisfying the premise and containing `F`;
  `fun_safe_any_of`, `fun_spec_holds_any_of`: the general forms (any producer of `CallSafeS` /
  `CallSpecS` with an entry invariant `R`);
* **library contracts**: `BundleOK S p F C r` (every entry of `C` safe and correct relative to the
  representation `r`), the **bundling lemmas** `bundleOK_nil`, `bundleOK_cons`, `bundleOK_append`,
  `bundleOK_of_specOK` (each entry from a `SpecOK` of its specification `contractSpec`), and with
  entry invariants `entryOK_of_specOK_inv`, `bundleOK_of_specOK_inv`, `lib_contract_any_of_specOK_inv`,
  `lib_contract_of_bundle` (fixed program), `lib_contract_any_of`, `lib_contract_any_of_specOK`
  (any client);
* **instances** (`fun_safe_of_any`, `fun_spec_holds_of_any`, `lib_contract_of_any`): an any-client
  statement and a covered client (`SafeCAcceptedWF p`, `ContainsC p F`, both decided by the kernel
  on a concrete program) give the fixed-program statement; `*_any_mono`: a statement for `F` holds
  for any library `G` whose clients contain `F`.
-/

namespace SafeCompCert
namespace CsemDirect
namespace AnyClient

open CompCert
open SafeCompCert.CsemTCB
open WP

universe u

/-! ## Fixed program -/

section Fixed

variable {S : ExtSpec} {p : CsyntaxProgram} {f : String} {fd : CFundefC} {fu : Ident}
  {sp : Spec.{u}}

/-- Partial correctness of the function named `f` from the `SpecOK` of its definition. -/
theorem fun_spec_holds_of_specOK (hwf : VerifierWF.Wf fu p) (hp : LocalStore.checkProgram p = true)
    (hS : LocalStore.ExtHides S)
    (hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b →
      Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' → fd' = fd)
    (hok : Transport.SpecOK S p fd (sp.full (globalenvC p) fd)) :
    CSem_fun_spec_holds S p f sp.Pre sp.Post :=
  Transport.fun_spec_holds_of_callSpecS_inv hwf
    (R := fun m args => LocalStore.Inv (globalenvC p) (.Callstate fd args .Kstop m))
    fun b fd' hb hf => by
    rw [hfd b fd' hb hf]
    exact ⟨EntryInv.reachCallInv_kstop hp hS fd,
      hok.2.pre fun _ _ _ hq => ⟨hq.1, flat_of_inv hq.2⟩⟩

/-- Safety of the calls of the function named `f` from the `SpecOK` of its definition. -/
theorem fun_safe_of_specOK (hwf : VerifierWF.Wf fu p) (hp : LocalStore.checkProgram p = true)
    (hS : LocalStore.ExtHides S)
    (hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b →
      Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' → fd' = fd)
    (hok : Transport.SpecOK S p fd (sp.full (globalenvC p) fd)) :
    CSem_fun_safe S p f sp.Pre :=
  Transport.fun_safe_of_callSafeS_inv hwf
    (R := fun m args => LocalStore.Inv (globalenvC p) (.Callstate fd args .Kstop m))
    fun b fd' hb hf => by
    rw [hfd b fd' hb hf]
    exact ⟨EntryInv.reachCallInv_kstop hp hS fd,
      hok.1.pre fun _ _ x hq => ⟨x, hq.1, flat_of_inv hq.2⟩⟩

/-- The specification `sp` with the extra entry invariant `R` conjoined to its precondition. -/
def specWithInv (sp : Spec.{u}) (R : Mem → List Val → Prop) : Spec.{u} :=
  ⟨sp.X, fun m a x => sp.Pre m a x ∧ R m a, sp.Post⟩

/-- A judgement against `sp` gives one against `specWithInv sp R` (stronger precondition). -/
theorem specOK_withInv {R : Mem → List Val → Prop}
    (hok : Transport.SpecOK S p fd (sp.full (globalenvC p) fd)) :
    Transport.SpecOK S p fd ((specWithInv sp R).full (globalenvC p) fd) :=
  ⟨hok.1.pre fun _ _ x hq => ⟨x, hq.1.1, hq.2⟩, hok.2.pre fun _ _ _ hq => ⟨hq.1.1, hq.2⟩⟩

/-- **Partial correctness with an extra entry invariant** `R` at the reachable calls of `fd`
(facts no client can break, e.g. the contents of `const` globals): the judgement may assume `R`
on entry; the trusted statement does not mention it. -/
theorem fun_spec_holds_of_specOK_inv (hwf : VerifierWF.Wf fu p)
    (hp : LocalStore.checkProgram p = true) (hS : LocalStore.ExtHides S)
    (hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b →
      Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' → fd' = fd)
    {R : Mem → List Val → Prop} (hR : Transport.ReachCallInv S p fd R)
    (hok : Transport.SpecOK S p fd ((specWithInv sp R).full (globalenvC p) fd)) :
    CSem_fun_spec_holds S p f sp.Pre sp.Post :=
  Transport.fun_spec_holds_of_callSpecS_inv hwf
    (R := fun m args => R m args ∧ LocalStore.Inv (globalenvC p) (.Callstate fd args .Kstop m))
    fun b fd' hb hf => by
    rw [hfd b fd' hb hf]
    exact ⟨Transport.reachCallInv_and hR (EntryInv.reachCallInv_kstop hp hS fd),
      hok.2.pre fun _ _ _ hq => ⟨⟨hq.1, hq.2.1⟩, flat_of_inv hq.2.2⟩⟩

/-- **Safety with an extra entry invariant** (see `fun_spec_holds_of_specOK_inv`). -/
theorem fun_safe_of_specOK_inv (hwf : VerifierWF.Wf fu p)
    (hp : LocalStore.checkProgram p = true) (hS : LocalStore.ExtHides S)
    (hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b →
      Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' → fd' = fd)
    {R : Mem → List Val → Prop} (hR : Transport.ReachCallInv S p fd R)
    (hok : Transport.SpecOK S p fd ((specWithInv sp R).full (globalenvC p) fd)) :
    CSem_fun_safe S p f sp.Pre :=
  Transport.fun_safe_of_callSafeS_inv hwf
    (R := fun m args => R m args ∧ LocalStore.Inv (globalenvC p) (.Callstate fd args .Kstop m))
    fun b fd' hb hf => by
    rw [hfd b fd' hb hf]
    exact ⟨Transport.reachCallInv_and hR (EntryInv.reachCallInv_kstop hp hS fd),
      hok.1.pre fun _ _ x hq => ⟨x, ⟨hq.1, hq.2.1⟩, flat_of_inv hq.2.2⟩⟩

end Fixed

/-! ## Any client -/

section Any

variable {S : ExtSpec} {F : CLib} {f : String} {e : CFunDef}

/-- **The any-client partial-correctness statement, general form**: for every client satisfying
the premise and containing `F`, an entry invariant `R` at the reachable calls of the library
function `e` (`e.name = f`) and the judgement `CallSpecS` under `Pre ∧ R`. -/
theorem fun_spec_holds_any_of {X : Type u} {Pre : Mem → List Val → X → Prop}
    {Post : X → List Val → Mem → Trace → Val → Mem → Prop} (he : e ∈ F.funs) (hname : e.name = f)
    (h : ∀ p, TCB.SafeCAcceptedWF p → ContainsC p F → ∃ R : Mem → List Val → Prop,
      Transport.ReachCallInv S p e.fd R ∧
        Transport.CallSpecS S p e.fd (fun m args x => Pre m args x ∧ R m args) Post) :
    TCB.CSem_fun_spec_holds_any S F f Pre Post := by
  intro p hacc hc
  subst hname
  obtain ⟨R, hR, hok⟩ := h p hacc hc
  exact Transport.fun_spec_holds_of_callSpecS_inv (R := R) hacc.wf fun b fd hb hf => by
    obtain rfl := containsC_fd hc he hb hf
    exact ⟨hR, hok⟩

/-- **The any-client safety statement, general form** (see `fun_spec_holds_any_of`). -/
theorem fun_safe_any_of {X : Type u} {Pre : Mem → List Val → X → Prop} (he : e ∈ F.funs)
    (hname : e.name = f)
    (h : ∀ p, TCB.SafeCAcceptedWF p → ContainsC p F → ∃ R : Mem → List Val → Prop,
      Transport.ReachCallInv S p e.fd R ∧
        Transport.CallSafeS S p e.fd (fun m args x => Pre m args x ∧ R m args)) :
    TCB.CSem_fun_safe_any S F f Pre := by
  intro p hacc hc
  subst hname
  obtain ⟨R, hR, hok⟩ := h p hacc hc
  exact Transport.fun_safe_of_callSafeS_inv (R := R) hacc.wf fun b fd hb hf => by
    obtain rfl := containsC_fd hc he hb hf
    exact ⟨hR, hok⟩

/-- **The any-client partial-correctness statement from program-logic judgements**: `SpecOK` of
the library function `e` in every client satisfying the premise and containing `F`. -/
theorem fun_spec_holds_any_of_specOK {sp : Spec.{u}} (hS : LocalStore.ExtHides S)
    (he : e ∈ F.funs) (hname : e.name = f)
    (hok : ∀ p, TCB.SafeCAcceptedWF p → ContainsC p F →
      Transport.SpecOK S p e.fd (sp.full (globalenvC p) e.fd)) :
    TCB.CSem_fun_spec_holds_any S F f sp.Pre sp.Post := fun p hacc hc =>
  fun_spec_holds_of_specOK hacc.wf hacc.check hS
    (fun _ _ hb hf => containsC_fd hc he (hname ▸ hb) hf) (hok p hacc hc)

/-- **The any-client safety statement from program-logic judgements.** -/
theorem fun_safe_any_of_specOK {sp : Spec.{u}} (hS : LocalStore.ExtHides S)
    (he : e ∈ F.funs) (hname : e.name = f)
    (hok : ∀ p, TCB.SafeCAcceptedWF p → ContainsC p F →
      Transport.SpecOK S p e.fd (sp.full (globalenvC p) e.fd)) :
    TCB.CSem_fun_safe_any S F f sp.Pre := fun p hacc hc =>
  fun_safe_of_specOK hacc.wf hacc.check hS
    (fun _ _ hb hf => containsC_fd hc he (hname ▸ hb) hf) (hok p hacc hc)

/-- A statement for the library `F` holds for every library whose clients contain `F`. -/
theorem fun_spec_holds_any_mono {G : CLib} {X : Type u} {Pre : Mem → List Val → X → Prop}
    {Post : X → List Val → Mem → Trace → Val → Mem → Prop}
    (hFG : ∀ p, ContainsC p G → ContainsC p F) (h : TCB.CSem_fun_spec_holds_any S F f Pre Post) :
    TCB.CSem_fun_spec_holds_any S G f Pre Post := fun p hacc hc => h p hacc (hFG p hc)

theorem fun_safe_any_mono {G : CLib} {X : Type u} {Pre : Mem → List Val → X → Prop}
    (hFG : ∀ p, ContainsC p G → ContainsC p F) (h : TCB.CSem_fun_safe_any S F f Pre) :
    TCB.CSem_fun_safe_any S G f Pre := fun p hacc hc => h p hacc (hFG p hc)

/-- Change of logical variables and consequence, at the any-client level (the shape of the
conversions between the program logic's specifications and the trusted ones). -/
theorem fun_spec_holds_any_conv {X Y : Type u} {Pre : Mem → List Val → X → Prop}
    {Post : X → List Val → Mem → Trace → Val → Mem → Prop} {Pre' : Mem → List Val → Y → Prop}
    {Post' : Y → List Val → Mem → Trace → Val → Mem → Prop}
    (g : Y → X) (hpre : ∀ m args y, Pre' m args y → Pre m args (g y))
    (hpost : ∀ y args m t v m', Post (g y) args m t v m' → Post' y args m t v m')
    (h : TCB.CSem_fun_spec_holds_any S F f Pre Post) :
    TCB.CSem_fun_spec_holds_any S F f Pre' Post' :=
  fun p hacc hc b fd hb hf s₀ t₀ k m args y h₀ hr hq t v m' he =>
    hpost _ _ _ _ _ _ (h p hacc hc b fd hb hf s₀ t₀ k m args (g y) h₀ hr (hpre _ _ _ hq) t v m' he)

/-- Change of logical variables, at the any-client level (safety). -/
theorem fun_safe_any_conv {X Y : Type u} {Pre : Mem → List Val → X → Prop}
    {Pre' : Mem → List Val → Y → Prop} (g : Y → X)
    (hpre : ∀ m args y, Pre' m args y → Pre m args (g y)) (h : TCB.CSem_fun_safe_any S F f Pre) :
    TCB.CSem_fun_safe_any S F f Pre' :=
  fun p hacc hc b fd hb hf s₀ t₀ k m args y h₀ hr hq t s he =>
    h p hacc hc b fd hb hf s₀ t₀ k m args (g y) h₀ hr (hpre _ _ _ hq) t s he

/-! ### Instances: from an any-client statement to a covered client -/

theorem fun_spec_holds_of_any {X : Type u} {Pre : Mem → List Val → X → Prop}
    {Post : X → List Val → Mem → Trace → Val → Mem → Prop}
    (h : TCB.CSem_fun_spec_holds_any S F f Pre Post) {p : CsyntaxProgram}
    (hacc : TCB.SafeCAcceptedWF p) (hc : ContainsC p F) : CSem_fun_spec_holds S p f Pre Post :=
  h p hacc hc

theorem fun_safe_of_any {X : Type u} {Pre : Mem → List Val → X → Prop}
    (h : TCB.CSem_fun_safe_any S F f Pre) {p : CsyntaxProgram}
    (hacc : TCB.SafeCAcceptedWF p) (hc : ContainsC p F) : CSem_fun_safe S p f Pre :=
  h p hacc hc

end Any

/-! ## Library contracts -/

section Lib

variable {S : ExtSpec} {p : CsyntaxProgram} {F : CLib} {R σ : Type} {L : LawFamily R σ}

/-- The program-logic specification of a contract entry, for the view `V` and representation `r`. -/
def contractSpec (c : FunContract R) (V : LibView) (r : R) :
    Spec.{0} :=
  ⟨c.X, c.Pre V r, c.Post V r⟩

/-- One entry of a library contract in `p`, relative to the representation `r`: the function named
`c.f` is safe and satisfies the contract (the conjunct of `CSem_lib_contract` for `c`). -/
def EntryOK (S : ExtSpec) (p : CsyntaxProgram) (F : CLib) (c : FunContract R) (r : R) : Prop :=
  CSem_fun_safe S p c.f (c.Pre (libView p F) r) ∧
    CSem_fun_spec_holds S p c.f (c.Pre (libView p F) r) (c.Post (libView p F) r)

/-- Every entry of the list `C`, relative to the same representation `r`. -/
def BundleOK (S : ExtSpec) (p : CsyntaxProgram) (F : CLib) (C : List (FunContract R)) (r : R) :
    Prop :=
  ∀ c ∈ C, EntryOK S p F c r

theorem bundleOK_nil {r : R} : BundleOK S p F ([] : List (FunContract R)) r := fun _ h => by
  cases h

theorem bundleOK_cons {c : FunContract R} {C : List (FunContract R)} {r : R}
    (h₁ : EntryOK S p F c r) (h₂ : BundleOK S p F C r) : BundleOK S p F (c :: C) r := by
  intro c' hc'
  rcases List.mem_cons.1 hc' with rfl | hc'
  · exact h₁
  · exact h₂ c' hc'

theorem bundleOK_append {C C' : List (FunContract R)} {r : R} (h₁ : BundleOK S p F C r)
    (h₂ : BundleOK S p F C' r) : BundleOK S p F (C ++ C') r := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact h₁ c hc
  · exact h₂ c hc

/-- One entry from the `SpecOK` of the library function `e` (named `c.f`) against the contract's
specification (`contractSpec`), in a client containing `F`. -/
theorem entryOK_of_specOK {fu : Ident} (hwf : VerifierWF.Wf fu p)
    (hp : LocalStore.checkProgram p = true) (hS : LocalStore.ExtHides S) (hc : ContainsC p F)
    {c : FunContract R} {r : R} {e : CFunDef} (he : e ∈ F.funs) (hname : e.name = c.f)
    (hok : Transport.SpecOK S p e.fd ((contractSpec c (libView p F) r).full (globalenvC p) e.fd)) :
    EntryOK S p F c r :=
  have hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString c.f) = some b →
      Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' → fd' = e.fd :=
    fun _ _ hb hf => containsC_fd hc he (hname ▸ hb) hf
  ⟨fun_safe_of_specOK (sp := contractSpec c (libView p F) r) hwf hp hS hfd hok,
    fun_spec_holds_of_specOK (sp := contractSpec c (libView p F) r) hwf hp hS hfd hok⟩

/-- **Bundling lemma**: every entry of `C` from the `SpecOK` of a library function of the same
name. -/
theorem bundleOK_of_specOK {fu : Ident} (hwf : VerifierWF.Wf fu p)
    (hp : LocalStore.checkProgram p = true) (hS : LocalStore.ExtHides S) (hc : ContainsC p F)
    {C : List (FunContract R)} {r : R}
    (h : ∀ c ∈ C, ∃ e ∈ F.funs, e.name = c.f ∧
      Transport.SpecOK S p e.fd ((contractSpec c (libView p F) r).full (globalenvC p) e.fd)) :
    BundleOK S p F C r := fun c hc' => by
  obtain ⟨e, he, hname, hok⟩ := h c hc'
  exact entryOK_of_specOK hwf hp hS hc he hname hok

/-- One entry with an extra entry invariant `R` at the reachable calls of the library function
`e` (the counterpart of `fun_spec_holds_any_of` for library contracts: library facts that the
representation cannot carry, e.g. `const` globals outside the state variables of
`libStateLaws`). -/
theorem entryOK_of_specOK_inv {fu : Ident} (hwf : VerifierWF.Wf fu p)
    (hp : LocalStore.checkProgram p = true) (hS : LocalStore.ExtHides S) (hc : ContainsC p F)
    {c : FunContract R} {r : R} {e : CFunDef} (he : e ∈ F.funs) (hname : e.name = c.f)
    {I : Mem → List Val → Prop} (hI : Transport.ReachCallInv S p e.fd I)
    (hok : Transport.SpecOK S p e.fd
      ((specWithInv (contractSpec c (libView p F) r) I).full (globalenvC p) e.fd)) :
    EntryOK S p F c r :=
  have hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString c.f) = some b →
      Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' → fd' = e.fd :=
    fun _ _ hb hf => containsC_fd hc he (hname ▸ hb) hf
  ⟨fun_safe_of_specOK_inv (sp := contractSpec c (libView p F) r) hwf hp hS hfd hI hok,
    fun_spec_holds_of_specOK_inv (sp := contractSpec c (libView p F) r) hwf hp hS hfd hI hok⟩

/-- **Bundling lemma with entry invariants**: every entry of `C` from the `SpecOK` of a library
function of the same name under an entry invariant of its own. -/
theorem bundleOK_of_specOK_inv {fu : Ident} (hwf : VerifierWF.Wf fu p)
    (hp : LocalStore.checkProgram p = true) (hS : LocalStore.ExtHides S) (hc : ContainsC p F)
    {C : List (FunContract R)} {r : R}
    (h : ∀ c ∈ C, ∃ e ∈ F.funs, e.name = c.f ∧ ∃ I : Mem → List Val → Prop,
      Transport.ReachCallInv S p e.fd I ∧ Transport.SpecOK S p e.fd
        ((specWithInv (contractSpec c (libView p F) r) I).full (globalenvC p) e.fd)) :
    BundleOK S p F C r := fun c hc' => by
  obtain ⟨e, he, hname, I, hI, hok⟩ := h c hc'
  exact entryOK_of_specOK_inv hwf hp hS hc he hname hI hok

/-- **A library contract in `p`** from a lawful representation and its bundle. -/
theorem lib_contract_of_bundle {C : List (FunContract R)} {r : R}
    (hl : L.laws p (libView p F) r) (hb : BundleOK S p F C r) : CSem_lib_contract S p F L C :=
  ⟨r, hl, hb⟩

/-- **A library contract in every client**: a lawful representation and its bundle in every client
satisfying the premise and containing `F`. -/
theorem lib_contract_any_of {C : List (FunContract R)}
    (h : ∀ p, TCB.SafeCAcceptedWF p → ContainsC p F →
      ∃ r : R, L.laws p (libView p F) r ∧ BundleOK S p F C r) :
    TCB.CSem_lib_contract_any S F L C := fun p hacc hc => by
  obtain ⟨r, hl, hb⟩ := h p hacc hc
  exact lib_contract_of_bundle hl hb

/-- **A library contract in every client, from program-logic judgements**: in every client
satisfying the premise and containing `F`, a lawful representation `r` and, for each entry of `C`,
the `SpecOK` of the library function of the same name against the entry's specification. -/
theorem lib_contract_any_of_specOK (hS : LocalStore.ExtHides S) {C : List (FunContract R)}
    (h : ∀ p, TCB.SafeCAcceptedWF p → ContainsC p F →
      ∃ r : R, L.laws p (libView p F) r ∧ ∀ c ∈ C, ∃ e ∈ F.funs, e.name = c.f ∧
        Transport.SpecOK S p e.fd ((contractSpec c (libView p F) r).full (globalenvC p) e.fd)) :
    TCB.CSem_lib_contract_any S F L C :=
  lib_contract_any_of fun p hacc hc => by
    obtain ⟨r, hl, hb⟩ := h p hacc hc
    exact ⟨r, hl, bundleOK_of_specOK hacc.wf hacc.check hS hc hb⟩

/-- **A library contract in every client, with entry invariants**: as
`lib_contract_any_of_specOK`, each entry's judgement assuming an entry invariant `I` that holds at
every reachable call of its function in the client. -/
theorem lib_contract_any_of_specOK_inv (hS : LocalStore.ExtHides S) {C : List (FunContract R)}
    (h : ∀ p, TCB.SafeCAcceptedWF p → ContainsC p F →
      ∃ r : R, L.laws p (libView p F) r ∧ ∀ c ∈ C, ∃ e ∈ F.funs, e.name = c.f ∧
        ∃ I : Mem → List Val → Prop, Transport.ReachCallInv S p e.fd I ∧ Transport.SpecOK S p e.fd
          ((specWithInv (contractSpec c (libView p F) r) I).full (globalenvC p) e.fd)) :
    TCB.CSem_lib_contract_any S F L C :=
  lib_contract_any_of fun p hacc hc => by
    obtain ⟨r, hl, hb⟩ := h p hacc hc
    exact ⟨r, hl, bundleOK_of_specOK_inv hacc.wf hacc.check hS hc hb⟩

/-- The instance of a library contract at a covered client. -/
theorem lib_contract_of_any {C : List (FunContract R)} (h : TCB.CSem_lib_contract_any S F L C)
    (hacc : TCB.SafeCAcceptedWF p) (hc : ContainsC p F) : CSem_lib_contract S p F L C :=
  h p hacc hc

end Lib

end AnyClient
end CsemDirect
end SafeCompCert
