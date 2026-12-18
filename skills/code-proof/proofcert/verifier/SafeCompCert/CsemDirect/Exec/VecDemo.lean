/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.Exec.Run
import SafeCompCert.CsemDirect.Exec.Libc
import SafeCompCert.Testing.E2EVecSrc

/-!
# Executable Cstrategy, demonstration on `tests/e2e/vec.c`

Track `csd-exec` (plan `docs/PLAN_CSEM_DIRECT.md`, §2.4, M6).

`p` is the CompCert C program of `tests/e2e/vec.c`, built directly from the generated
`Testing.E2EVecSrc` (`makeProgram types defs pub mainId`, as `Testing.E2EVec` builds it; that
module is not used because it also computes the translation passes).  The program was exported
without name-based identifiers, so its functions are designated by their identifiers
(`sum` is `47`, `label_len` is `61`: the identifier table of `E2EVecSrc`).

Non-vacuity statements, each proved by one kernel evaluation (`decide +kernel`) of a boolean
check of `Exec.Run` and the generic soundness theorems:

* `sum_pre_reached`: a reachable call of `sum` (from `vec_sum(&v)`) whose arguments are a pointer
  to a readable `int` array `l` and its length, within the bounds of the precondition of the
  existing C-level contract `Testing.E2EVecCsem.sumC_callSpec_reachable`, and that call returns;
  for every external-call specification (`sum` and its callers before it call no external
  function).
* `label_len_pre_reached`: a reachable, returning call of `label_len` (which calls `strlen`), for
  every specification giving `strlen` its `LibcStrlen` semantics (`HasStrlen`).
* `vec_main_returns_zero_run`: a complete run of the program, from its initial state to the
  return of `main` with the value `0` (non-vacuity of
  `Testing.E2EVecCsem.vec_main_returns_zero`).
-/

namespace SafeCompCert.CsemDirect.Exec.VecDemo

open CompCert SafeCompCert.Testing.E2EVecSrc

set_option maxRecDepth 100000

/-- The program built successfully. -/
def isOK {A : Type} : Res A → Bool
  | .OK _ => true
  | .Error _ => false

def getOK {A : Type} : (r : Res A) → isOK r = true → A
  | .OK a, _ => a
  | .Error _, h => absurd h (by simp [isOK])

theorem mk_ok : isOK (makeProgram types defs pub mainId) = true := by decide +kernel

/-- The CompCert C program of `tests/e2e/vec.c`. -/
def p : CsyntaxProgram := getOK _ mk_ok

/-! ## Arrays of `int` -/

/-- Load `n` consecutive `int`s from `ofs + 4 * i`. -/
def loadInts (m : Mem) (b : Block) (ofs : Ptrofs) : Nat → Nat → Option (List I32)
  | _, 0 => some []
  | i, n + 1 =>
      match Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs (Ptrofs.repr (4 * i)))) with
      | some (.Vint c) =>
          match loadInts m b ofs (i + 1) n with
          | some l => some (c :: l)
          | none => none
      | _ => none

theorem loadInts_sound {m : Mem} {b : Block} {ofs : Ptrofs} :
    ∀ (i n : Nat) {l : List I32}, loadInts m b ofs i n = some l →
      l.length = n ∧ ∀ (j : Nat) (hj : j < l.length),
        Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs (Ptrofs.repr (4 * (i + j))))) =
          some (.Vint l[j])
  | i, 0, l, h => by
      simp only [loadInts, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun j hj => absurd hj (by simp)⟩
  | i, n + 1, l, h => by
      simp only [loadInts] at h
      split at h
      · rename_i c hc
        split at h
        · rename_i l' hl'
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨hlen, hl⟩ := loadInts_sound (i + 1) n hl'
          refine ⟨by simp [hlen], fun j hj => ?_⟩
          cases j with
          | zero => simpa using hc
          | succ j =>
              have := hl j (by simpa using hj)
              rw [show ((i + 1 : Nat) : Int) + (j : Int) = (i : Int) + ((j + 1 : Nat) : Int) by
                omega] at this
              simpa using this
        · cases h
      · cases h

/-! ## `sum` -/

/-- A precondition of `sum(a, n)` (the content of the hypotheses of
`Testing.E2EVecCsem.sumC_callSpec_reachable`, with the array given by its loads): `a` points to
`n` readable `int`s `l`, the array does not wrap around, `n ≤ INT_MAX`. -/
def SumPre (m : Mem) (args : List Val) (l : List I32) : Prop :=
  ∃ b ofs, args = [.Vptr b ofs, .Vint (Wrd.repr 32 l.length)] ∧
    (∀ (i : Nat) (hi : i < l.length),
      Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs (Ptrofs.repr (4 * i)))) = some (.Vint l[i])) ∧
    Ptrofs.unsigned ofs + 4 * l.length ≤ Ptrofs.maxUnsigned + 1 ∧
    l.length ≤ 2147483647

/-- The boolean check of `SumPre`. -/
def sumChk (m : Mem) (args : List Val) : Bool :=
  match args with
  | [.Vptr b ofs, .Vint n] =>
      match loadInts m b ofs 0 n.toNat with
      | some l =>
          Wrd.repr 32 l.length == n &&
            decide (Ptrofs.unsigned ofs + 4 * l.length ≤ Ptrofs.maxUnsigned + 1) &&
            decide (l.length ≤ 2147483647)
      | none => false
  | _ => false

theorem sumChk_sound (m : Mem) (args : List Val) (h : sumChk m args = true) :
    ∃ l, SumPre m args l := by
  unfold sumChk at h
  split at h
  · rename_i b ofs n
    split at h
    · rename_i l hl
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨hn, hb⟩, hlen⟩ := h
      obtain ⟨_, hload⟩ := loadInts_sound 0 n.toNat hl
      exact ⟨l, b, ofs, by rw [hn], fun i hi => by simpa using hload i hi, hb, hlen⟩
    · cases h
  · cases h

/-- **Non-vacuity of the precondition of `sum`**: a reachable call of `sum` (identifier `47`)
satisfies `SumPre`, and it returns.  For every external-call specification. -/
theorem sum_pre_reached (S : ExtSpec) : FunPreReachedId S p 47 SumPre :=
  preReachedId_of_check (noExt_sound S) sumChk_sound
    (by decide +kernel : checkPreReachedId noExt p 47 sumChk 200 200 = true)

/-! ## `label_len` (calls `strlen`) -/

/-- `label_len()` takes no argument. -/
def NoArgs (_m : Mem) (args : List Val) (_x : Unit) : Prop := args = []

theorem noArgs_chk (m : Mem) (args : List Val) (h : args.isEmpty = true) : ∃ x, NoArgs m args x :=
  ⟨(), List.isEmpty_iff.mp h⟩

/-- **A reachable call of `label_len` returns**, `strlen` being executed by the libc context. -/
theorem label_len_pre_reached {S : ExtSpec} (hS : HasStrlen S) :
    FunPreReachedId S p 61 NoArgs :=
  preReachedId_of_check (libcExt_sound hS 64) (fun m args h => noArgs_chk m args h)
    (by decide +kernel :
      checkPreReachedId (libcExt 64) p 61 (fun _ args => args.isEmpty) 400 100 = true)

/-! ## The whole program -/

/-- The value `0`. -/
def isZero : Val → Bool
  | .Vint n => n == 0
  | _ => false

theorem isZero_eq {v : Val} (h : isZero v = true) : v = .Vint (Wrd.repr 32 0) := by
  unfold isZero at h
  split at h
  · simp only [beq_iff_eq] at h
    subst h
    rfl
  · cases h

/-- **A complete run of `vec.c`**: from the initial state of `p`, a Csem run reaches the return
of `main` (its first return to `Kstop`), with the value `0`. -/
theorem vec_main_returns_zero_run {S : ExtSpec} (hS : HasStrlen S) :
    ∃ s₀ t v m', CompCert.InitialState p s₀ ∧
      CallRun.RunUntil (CompCert.Step S (globalenvC p))
        (fun s => ∃ v m', s = .Returnstate v .Kstop m') s₀ t (.Returnstate v .Kstop m') ∧
      v = .Vint (Wrd.repr 32 0) := by
  obtain ⟨s₀, t, v, m', h₀, hrun, hv⟩ := mainReturns_of_check (libcExt_sound hS 64)
    (by decide +kernel : checkMainReturns (libcExt 64) p 400 isZero = true)
  exact ⟨s₀, t, v, m', h₀, hrun, isZero_eq hv⟩

end SafeCompCert.CsemDirect.Exec.VecDemo
