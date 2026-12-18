/-
Worked example: `withdraw.c` with the check and the subtraction in one
critical section, proved for every interleaving with the rely-guarantee
logic `LHLConc.RG` (`Triple`, `Triple.par_bool`, `Triple.cholds`, the
tactics `rg_seq`, `rg_if`, `rg_simp`).  `withdraw-c` is the same program
with the critical section split in two, and refuted.
-/
import LHLConc.Notation
import LHLConc.WfCheck
import LHLConc.RG

namespace Breeze.Examples.WithdrawLocked

open LHL LHL.Conc

/-! ## Encoding

The shared variable `balance` is the global `x`, the mutex `m` a global
flag (`LOCK "m"` waits for `m = 0` and sets it to `1` in one step,
`UNLOCK "m"` resets it).  The two `pthread_create`/`pthread_join` pairs
are combined into a single `∥`.  The harness stores the result of
`two_withdrawals` in the local `r` of `main`, which the postcondition
reads. -/

/-- `lock(m); if (balance >= 60) balance -= 60; unlock(m);` -/
def worker : CCmd :=
  LOCK "m" ;;; CMD (WHEN (G "x" >=? 60) (G "x" ::= G "x" - 60)) ;;; UNLOCK "m"

/-- `balance = 100; worker ∥ worker; r = balance;` -/
def main : CCmd := CMD (G "x" ::= 100) ;;; (worker ∥ worker) ;;; CMD ("r" ::= G "x")

def prog : CProgram := { ints := ["x", "m"], arrays := [], procs := [], locals := ["r"], main }

example : WfCProgram prog := by decide

/-! ## Specification

The mutex begins unlocked (`PTHREAD_MUTEX_INITIALIZER`: `m = 0`);
"return the balance: never negative (no overdraft)": `r ≥ 0`.
`two_withdrawals` sets the balance itself, so nothing else is assumed. -/

def spec : CSpec := { pre := fun σ => σ.gv "m" = 0, post := fun _ σ => σ.lv "r" ≥ 0 }

/-! ## Proof

Rely-guarantee with a ghost: which worker holds `m`, if any.  Thread `b`
relies on the other's guarantee `Gc (!b)`: it never makes or unmakes `b`
the holder, writes `x` only while holding `m`, and keeps the invariant
`I`, `x ≥ 0`.  Inside its critical section thread `b` tests `x ≥ 60`,
which stays true until it subtracts, since nobody else writes `x`. -/

open LHL.Conc.RG

/-- The worker holding `m`, if any. -/
abbrev Gh := Option Bool

/-- `x` is never negative; `m` is set exactly when someone holds it. -/
def I (g : Gh) (γ : GlobalState) : Prop :=
  γ.gv "x" ≥ 0 ∧ (γ.gv "m" = 0 ∧ g = none ∨ γ.gv "m" = 1 ∧ g ≠ none)

/-- What thread `b` may do to the ghost and the shared state. -/
def Gc (b : Bool) : Act Gh := fun g γ g' γ' =>
  (g' = some (!b) ↔ g = some (!b)) ∧ (g ≠ some b → γ'.gv "x" = γ.gv "x") ∧ (I g γ → I g' γ')

/-- Thread `b` holds `m` iff `held`, and `I` holds. -/
def At (b : Bool) (held : Prop) : GAssn Gh := fun g σ => (g = some b ↔ held) ∧ I g σ.glob

/-- Inside the lock, past the test: `x` covers the withdrawal. -/
def Covered (b : Bool) : GAssn Gh := fun g σ => At b True g σ ∧ σ.gv "x" ≥ 60

/-- The other thread's step, from thread `b`'s side. -/
theorem rely {b : Bool} {g g' : Gh} {γ γ' : GlobalState} (h : Gc (!b) g γ g' γ') :
    (g' = some b ↔ g = some b) ∧ (g = some b → γ'.gv "x" = γ.gv "x") ∧ (I g γ → I g' γ') := by
  obtain ⟨hh, hx, hI⟩ := h
  simp only [Bool.not_not] at hh
  exact ⟨hh, fun e => hx (by cases b <;> simp [e]), hI⟩

theorem stable_At {b : Bool} {held : Prop} : Stable (Gc (!b)) (At b held) :=
  fun _ _ _ _ ⟨hh, hI⟩ hr =>
    let ⟨hh', _, hI'⟩ := rely hr
    ⟨hh'.trans hh, hI' hI⟩

theorem stable_Covered {b : Bool} : Stable (Gc (!b)) (Covered b) :=
  fun _ _ _ _ ⟨ha, hx⟩ hr =>
    ⟨stable_At _ _ _ _ ha hr, by
      have e := (rely hr).2.1 (ha.1.2 ⟨⟩)
      rg_simp at e hx ⊢
      omega⟩

/-- `lock(m); if (balance >= 60) balance -= 60; unlock(m);`, as thread `b`. -/
theorem worker_rg (b : Bool) :
    Triple prog.table RGTable.empty (Gc (!b)) (Gc b) (At b False) worker (At b False)
      (fun _ => At b False) := by
  rg_seq [At b True, At b True]
  · -- lock(m): `m` was free, so nobody held it; now `b` does
    refine Triple.await stable_At nofun fun g σ ⟨_, hx, hm⟩ => ⟨_, rfl, fun hb => ?_⟩
    have hm0 : σ.gv "m" = 0 := by simpa [IntCmpOp.apply] using hb
    have hfree : g = none := by rcases hm with ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
    refine AtomicPost.gassign (v := 1) (g' := some b) rfl
      (.of_gu ⟨?_, fun h => ?_, fun _ => ?_⟩) ⟨by simp, ?_⟩
    all_goals rg_simp [I, hx, hfree] <;> cases b <;> simp_all
  · -- if (balance >= 60): the true branch knows `x ≥ 60`
    rg_if (Covered b) (At b True)
    · exact stable_At
    · intro g σ hp
      exact ⟨_, rfl, fun h => ⟨hp, by simpa [evalBExpr, evalExpr, IntCmpOp.apply] using h⟩,
        fun _ => hp⟩
    · -- balance -= 60: `b` holds `m`, and `x - 60 ≥ 0`
      refine Triple.gassign stable_Covered fun g σ ⟨⟨hh, hx, hm⟩, h60⟩ => ?_
      have hb : g = some b := hh.2 ⟨⟩
      refine ⟨_, rfl, g, .of_gu ⟨Iff.rfl, fun h => (h hb).elim, fun _ => ?_⟩, ⟨hh, ?_⟩⟩
      all_goals rg_simp [I, IntBinOp.apply, hb] at hm h60 ⊢ <;> omega
    · exact Triple.skip stable_At fun _ _ h => h
  · -- unlock(m): nobody holds `m`
    refine Triple.gassign stable_At fun g σ ⟨hh, hx, hm⟩ => ?_
    have hb : g = some b := hh.2 ⟨⟩
    refine ⟨_, rfl, none, .of_gu ⟨?_, fun h => (h hb).elim, fun _ => ?_⟩, ⟨?_, ?_⟩⟩
    all_goals rg_simp [I, hx, hb] <;> cases b <;> simp_all

/-- `balance = 100`, both workers in parallel, each relying on the other's guarantee,
then `r = balance`, which `I` keeps non-negative. -/
theorem two_withdrawals_ok : CHolds spec prog :=
  Triple.cholds (Rl := ⊥) (Gu := ⊤) Valid.empty (fun _ g σ => g = none ∧ σ.gv "m" = 0)
    (fun _ _ hm => ⟨none, rfl, hm⟩) fun _ _ _ => by
      rg_seq [fun g σ => ∀ b, At b False g σ, fun _ σ => σ.gv "x" ≥ 0]
      · -- balance = 100
        refine Triple.gassign Stable.bot fun g σ ⟨hg, hm⟩ =>
          ⟨_, rfl, g, .of_gu trivial, fun b => ⟨?_, ?_⟩⟩
        all_goals rg_simp [I, hg, hm]
      · -- worker ∥ worker
        exact Triple.par_bool (T := fun _ => worker) (Rs := (Gc !·)) (Gs := Gc)
          worker_rg (fun _ => stable_At) (fun _ => Act.bot_le _) (fun _ => Act.le_refl _)
          (fun _ => Act.le_top _) Stable.bot (fun _ _ h => h)
          fun _ σ _ ⟨_, hx, _⟩ _ => hx
      · -- r = balance
        refine Triple.lassign Stable.bot fun g σ hx => ⟨_, rfl, g, .updLocal, ?_⟩
        rg_simp [spec] at hx ⊢
        exact hx

end Breeze.Examples.WithdrawLocked
