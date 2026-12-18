/-
Worked example: `counter.c` guarded by a mutex, proved for every
interleaving with the rely-guarantee logic `LHLConc.RG` (`Triple`,
`Triple.par_bool`, `Triple.cholds`, the tactics `rg_seq`, `rg_step`).
-/
import LHLConc.Notation
import LHLConc.WfCheck
import LHLConc.RG

namespace Breeze.Examples.CounterMutex

open LHL LHL.Conc

/-! ## Encoding

The shared variable `counter` is the global `x`, the mutex `m` a global
flag (`LOCK "m"` waits for `m = 0` and sets it to `1` in one step,
`UNLOCK "m"` resets it), and each worker's `t` is a local (a `par`
branch runs on its own copy of the locals).  The two
`pthread_create`/`pthread_join` pairs are combined into a single `∥`. -/

/-- `lock(m); int t = counter; counter = t + 1; unlock(m);` -/
def worker : CCmd :=
  LOCK "m" ;;; CMD ("t" ::= G "x") ;;; CMD (G "x" ::= V "t" + 1) ;;; UNLOCK "m"

/-- `worker ∥ worker`, joined. -/
def main : CCmd := worker ∥ worker

def prog : CProgram := { ints := ["x", "m"], arrays := [], procs := [], locals := ["t"], main }

example : WfCProgram prog := by decide

/-! ## Specification

"Called once, with counter at 0": `x = 0` and the mutex begins unlocked
(`m = 0`); "return counter: 2": `x = 2` once both workers have ended. -/

def spec : CSpec :=
  { pre := fun σ => σ.gv "x" = 0 ∧ σ.gv "m" = 0, post := fun _ σ => σ.gv "x" = 2 }

/-! ## Proof

Rely-guarantee with a ghost: each worker's tally of increments, and
which worker holds `m`.  Thread `b` relies on the other's guarantee
`Gc (!b)`: it leaves `b`'s tally alone, never makes or unmakes `b` the
holder, writes `x` only while holding `m`, and keeps the invariant `I`. -/

open LHL.Conc.RG

structure Gh where
  cnt : Bool → Int
  holder : Option Bool

/-- `x` is the sum of the tallies; `m` is set exactly when someone holds it. -/
def I (g : Gh) (γ : GlobalState) : Prop :=
  γ.gv "x" = g.cnt false + g.cnt true ∧
    (γ.gv "m" = 0 ∧ g.holder = none ∨ γ.gv "m" = 1 ∧ g.holder ≠ none)

/-- What thread `b` may do to the ghost and the shared state. -/
def Gc (b : Bool) : Act Gh := fun g γ g' γ' =>
  g'.cnt (!b) = g.cnt (!b) ∧ (g'.holder = some (!b) ↔ g.holder = some (!b)) ∧
    (g.holder ≠ some b → γ'.gv "x" = γ.gv "x") ∧ (I g γ → I g' γ')

/-- Thread `b` has done `k` increments and holds `m` iff `held`, and `I` holds. -/
def At (b : Bool) (k : Int) (held : Prop) : GAssn Gh := fun g σ =>
  g.cnt b = k ∧ (g.holder = some b ↔ held) ∧ I g σ.glob

/-- After `t = counter`, inside the lock: `t` is `x`, which nobody else can write. -/
def Read (b : Bool) : GAssn Gh := fun g σ => At b 0 True g σ ∧ σ.lv "t" = σ.gv "x"

/-- The other thread's step, from thread `b`'s side. -/
theorem rely {b : Bool} {g g' : Gh} {γ γ' : GlobalState} (h : Gc (!b) g γ g' γ') :
    g'.cnt b = g.cnt b ∧ (g'.holder = some b ↔ g.holder = some b) ∧
      (g.holder = some b → γ'.gv "x" = γ.gv "x") ∧ (I g γ → I g' γ') := by
  obtain ⟨hc, hh, hx, hI⟩ := h
  simp only [Bool.not_not] at hc hh
  exact ⟨hc, hh, fun e => hx (by cases b <;> simp [e]), hI⟩

theorem stable_At {b : Bool} {k : Int} {held : Prop} : Stable (Gc (!b)) (At b k held) :=
  fun _ _ _ _ ⟨hk, hh, hI⟩ hr =>
    let ⟨hc, hh', _, hI'⟩ := rely hr
    ⟨hc.trans hk, hh'.trans hh, hI' hI⟩

theorem stable_Read {b : Bool} : Stable (Gc (!b)) (Read b) :=
  fun _ _ _ _ ⟨ha, ht⟩ hr =>
    ⟨stable_At _ _ _ _ ha hr, ht.trans ((rely hr).2.2.1 (ha.2.1.2 ⟨⟩)).symm⟩

/-- `lock(m); int t = counter; counter = t + 1; unlock(m);`, as thread `b`. -/
theorem worker_rg (b : Bool) :
    Triple prog.table RGTable.empty (Gc (!b)) (Gc b) (At b 0 False) worker (At b 1 False)
      (fun _ => At b 1 False) := by
  rg_seq [At b 0 True, Read b, At b 1 True]
  · -- lock(m): `m` was free, so nobody held it; now `b` does
    refine Triple.await stable_At nofun fun g σ ⟨h0, _, hx, hm⟩ => ⟨_, rfl, fun hb => ?_⟩
    have hm0 : σ.gv "m" = 0 := by simpa [IntCmpOp.apply] using hb
    have hfree : g.holder = none := by rcases hm with ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
    refine AtomicPost.gassign (v := 1) (g' := { g with holder := some b }) rfl
      (.of_gu ⟨rfl, ?_, fun _ => ?_, fun _ => ?_⟩) ⟨h0, by simp, ?_⟩
    all_goals rg_simp [I, hx, hfree]
  · -- t = counter: a local write
    refine Triple.lassign stable_At fun g σ hp => ⟨_, rfl, g, .updLocal, hp, by rg_simp⟩
  · -- counter = t + 1: `b`'s tally goes to 1
    refine Triple.gassign stable_Read fun g σ ⟨⟨h0, hh, hx, hm⟩, ht⟩ => ?_
    have hb : g.holder = some b := hh.2 ⟨⟩
    have hm1 : σ.gv "m" = 1 := by rcases hm with ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
    refine ⟨_, rfl, { g with cnt := fun c => if c = b then 1 else g.cnt c },
      .of_gu ⟨?_, by simp, fun h => (h hb).elim, fun _ => ?_⟩, ?_⟩
    all_goals cases b <;> rg_simp [I, At, IntBinOp.apply, ht, hx, hm1, h0, hb] <;> omega
  · -- unlock(m): nobody holds `m`
    refine Triple.gassign stable_At fun g σ ⟨h1, hh, hx, hm⟩ => ?_
    have hb : g.holder = some b := hh.2 ⟨⟩
    refine ⟨_, rfl, { g with holder := none },
      .of_gu ⟨rfl, ?_, fun h => (h hb).elim, fun _ => ?_⟩, ?_⟩
    all_goals rg_simp [I, At, hx, hb, h1]

/-- Both workers in parallel, each relying on the other's guarantee; at the join both
tallies are 1, so `x = 2`. -/
theorem count_twice_ok : CHolds spec prog :=
  Triple.cholds (Rl := ⊥) (Gu := ⊤) Valid.empty (fun _ g σ => ∀ b, At b 0 False g σ)
    (fun _ _ ⟨hx, hm⟩ => ⟨⟨fun _ => 0, none⟩, fun _ => ⟨rfl, by simp, by simp [I, hx, hm]⟩⟩)
    fun _ _ _ => Triple.par_bool (T := fun _ => worker) (Rs := (Gc !·)) (Gs := Gc)
      worker_rg (fun _ => stable_At) (fun _ => Act.bot_le _) (fun _ => Act.le_refl _)
      (fun _ => Act.le_top _) Stable.bot (fun _ _ h => h)
      fun _ σ _ ⟨h1, _, hx, _⟩ ⟨h2, _⟩ => show σ.gv "x" = 2 by simp_all

end Breeze.Examples.CounterMutex
