/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.WP.Goto

/-!
# `switch` in the statement layer (M4b fix round)

* `conts_switch2` (alias `conts_switch2G`): the continuation `Kswitch2 k` of the selected arms:
  falling off the end and `break` go to the normal exit of the `switch`, `continue` goes to the
  enclosing loop. It is also the builder for labels inside a structured `switch`
  (`findLabelLs` gives `Kseq (seqOfLabeledStatement sl') (Kswitch2 k)`: `conts_seqG` then
  `conts_switch2G`).
* `triple_switch`, `tripleG_switch`: the scrutinee is an `ETriple`; its value selects the arms
  (`semSwitchArg`, `selectSwitch`), and the arms from the selected case to the end
  (`seqOfLabeledStatement`, fall-through included) end normally or by `break` in the
  postcondition `Qn` of the `switch`.
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert LocalStore

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {f : Function} {e : CEnv}
  {G : Label → Trace → Mem → Prop} {P Qn Qb Qc : Trace → Mem → Prop} {x : Expr}
  {sl : LabeledStatements}

/-- The continuation `Kswitch2 k` of the selected arms. -/
theorem conts_switch2 {k : Cont} {N : Nat} (hC : Conts c Q f e k N Qn Qb Qc) :
    Conts c Q f e (.Kswitch2 k) N Qn Qn Qc :=
  ⟨fun t m hq => wpA_det det_skip_switch (hC.normal t m hq),
    fun t m hq => wpA_det det_break_switch (hC.normal t m hq),
    fun t m hq => wpA_det det_continue_switch (hC.cont t m hq)⟩

/-- `conts_switch2` under its name in the goto layer (labels inside a `switch`). -/
theorem conts_switch2G {k : Cont} {N : Nat} (hC : Conts c Q f e k N Qn Qb Qc) :
    Conts c Q f e (.Kswitch2 k) N Qn Qn Qc := conts_switch2 hC

/-- **`switch (x) sl`**: the value of `x` selects the arms; they end normally or by `break` in
`Qn`. -/
theorem triple_switch {Qv : Val → Trace → Mem → Prop} {Ps : Int → Trace → Mem → Prop}
    (hE : ETriple c Q f e P x Qv)
    (hsel : ∀ v t m, Qv v t m → ∃ z, semSwitchArg v x.typeof = some z ∧ Ps z t m)
    (harms : ∀ z, Triple c Q f e (Ps z) (seqOfLabeledStatement (selectSwitch z sl)) Qn Qn Qc) :
    Triple c Q f e P (.Sswitch x sl) Qn Qb Qc := by
  intro k N hk hC t m hp
  refine wpA_det det_switch (hE (.Kswitch1 sl k) N (fun v t m hq => ?_) t m hp)
  obtain ⟨z, hz, hps⟩ := hsel v t m hq
  exact wpA_det (det_val_switch hz) (harms z (.Kswitch2 k) N hk (conts_switch2 hC) t m hps)

/-- **`switch (x) sl`** in the goto layer. -/
theorem tripleG_switch {Qv : Val → Trace → Mem → Prop} {Ps : Int → Trace → Mem → Prop}
    (hE : ETriple c Q f e P x Qv)
    (hsel : ∀ v t m, Qv v t m → ∃ z, semSwitchArg v x.typeof = some z ∧ Ps z t m)
    (harms : ∀ z, TripleG c Q f e G (Ps z) (seqOfLabeledStatement (selectSwitch z sl)) Qn Qn Qc) :
    TripleG c Q f e G P (.Sswitch x sl) Qn Qb Qc := by
  intro k N hk hL hC t m hp
  refine wpA_det det_switch (hE (.Kswitch1 sl k) N (fun v t m hq => ?_) t m hp)
  obtain ⟨z, hz, hps⟩ := hsel v t m hq
  exact wpA_det (det_val_switch hz) (harms z (.Kswitch2 k) N hk hL (conts_switch2 hC) t m hps)

end WP
end CsemDirect
end SafeCompCert
