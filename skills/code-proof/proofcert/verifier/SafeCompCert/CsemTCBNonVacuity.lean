/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemTCB

/-!
# Non-vacuity of a precondition (trusted vocabulary of the non-vacuity check)

Part of the **trusted base** (`docs/TOOLCHAIN.md`, "Trusted base"), definitions only.

A partial-correctness statement `CSem_fun_spec_holds S p f Pre Post` (or a per-call safety
statement `CSem_fun_safe S p f Pre`) is only as strong as `Pre`: with `Pre = False`, or with a
`Pre` that no reachable call satisfies, it holds vacuously.  `CSem_fun_pre_reached S p f Pre`
says that this is not the case: **some reachable call of the function named `f` satisfies
`Pre`, and it returns**.

`tests/calldag/check_tcb.sh` (`#pre_reached_check` in `tests/calldag/TcbProvenance.lean`)
requires, for every `CSem_fun_spec_holds S p "<f>" Pre Post` and every `CSem_fun_safe S p "<f>"
Pre` theorem of a trusted `CD<Alg>Csem` module, a theorem of a non-trusted module whose type is
literally `CSem_fun_pre_reached S p "<f>" Pre` with syntactically the same `S`, `p`, name,
variable type and `Pre` (by convention `<fn>_pre_reached` in `CD<Alg>CsemRun`), whose proof
uses only the standard axioms.  So the non-vacuity of every trusted per-function statement is
enforced, not only documented.
-/

namespace SafeCompCert
namespace CsemTCB

open CompCert
open CompCert.Smallstep

universe u

/-- **A reachable, returning call satisfying `Pre`.**  The function named `f` (the global of `p`
with the identifier `NameIdent.ofString f`) is a function definition `fd` at block `b`; from an
initial state `s₀` of `p`, Csem reaches a call state `Callstate fd args k m` of it (arguments
`args`, memory `m` at entry, caller continuation `k`) at which `Pre m args x` holds for some
logical variable `x`; and this call returns (`CSem_call_returns`: a run up to its own return, with
trace `t`, result `v`, final memory `m'`).  So `CSem_fun_spec_holds S p f Pre Post` and
`CSem_fun_safe S p f Pre` speak about at least one actual call and one actual run of it. -/
def CSem_fun_pre_reached (S : ExtSpec) (p : CsyntaxProgram) (f : String) {X : Type u}
    (Pre : Mem → List Val → X → Prop) : Prop :=
  ∃ (b : Block) (fd : CFundefC) (s₀ : CState) (t₀ : Trace) (k : Cont) (m : Mem)
    (args : List Val) (x : X) (t : Trace) (v : Val) (m' : Mem),
    Genv.findSymbol (globalenvC p).genvGenv (NameIdent.ofString f) = some b ∧
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd ∧
    CompCert.InitialState p s₀ ∧
    Star (CompCert.Step S (globalenvC p)) s₀ t₀ (.Callstate fd args k m) ∧
    Pre m args x ∧
    CSem_call_returns S p fd args k m t v m'

end CsemTCB
end SafeCompCert
