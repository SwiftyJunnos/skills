/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# `CsemWP`: the simp set `csp_int_simp`

Registered in its own module (a simp attribute can be used only in modules that import the one
declaring it). The lemmas are in `WP/Ints.lean`; a library proof can add its own with
`attribute [csp_int_simp] …`.
-/

register_simp_attr csp_int_simp
