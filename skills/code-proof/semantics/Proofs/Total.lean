-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

module

public import Proofs.NoUB

/-! Termination. `Tot F o s`: the fuel-indexed computation `F` finishes at some
fuel, without `ub`/`stuck`. With fuel monotonicity it then gives the same result
at every larger fuel, and never ends in `ub`/`stuck` at any fuel (`Tot.noUB`),
so a `Tot` proof is fault-avoiding total correctness's run-time half.
Combinators, one per construct. -/

@[expose] public section

namespace Proofs
open Cxx

/-- Finished, and neither `ub` nor `stuck`. -/
def Fin {α} (r : Except Abrupt α × St) : Prop := Done r ∧ NoUB r.1

def Tot {α} (F : Nat → M α) (o : Nat → Nat) (s : St) : Prop := ∃ N, Fin (runM (F N) o s)

/-- More fuel never changes a finished result. -/
def MonoF {α} (F : Nat → M α) : Prop := ∀ n, Le (F n) (F (n + 1))

theorem MonoF.le {α} {F : Nat → M α} (h : MonoF F) {n m : Nat} (hnm : n ≤ m) : Le (F n) (F m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  clear hnm
  induction k with
  | zero => exact Le.refl _
  | succ k ih => exact Le.trans ih (h (n + k))

theorem MonoF.const {α} (x : M α) : MonoF (fun _ => x) := fun _ => Le.refl _

section families
variable (P : Program) (L : Lib)
theorem monoF_exec (st : Stmt) : MonoF (exec P L · st) := fun n => (mono P L n).2.2.2.2.2.1 st
theorem monoF_execList (ss : List Stmt) : MonoF (execList P L · ss) := fun n => (mono P L n).2.2.2.2.2.2.1 ss
theorem monoF_eval (e : Expr) : MonoF (eval P L · e) := fun n => (mono P L n).1 e
theorem monoF_evalList (es : List Expr) : MonoF (evalList P L · es) := fun n => (mono P L n).2.1 es
theorem monoF_callFunc (f : String) (vs : List Val) : MonoF (callFunc P L · f vs) := fun n => (mono P L n).2.2.1 f vs
theorem monoF_forEachLoop (x : Nat) (vs : List Val) (b : Stmt) : MonoF (forEachLoop P L · x vs b) :=
  fun n => (mono P L n).2.2.2.2.2.2.2 x vs b
theorem monoF_elements (v : Val) : MonoF (elements · v) := fun n => elements_mono n v
end families

section general
variable {o : Nat → Nat}

theorem Tot.of_run {α} {F : Nat → M α} {s s' : St} {N : Nat} {r : Except Abrupt α}
    (h : runM (F N) o s = (r, s')) (hd : Done (r, s')) (hn : NoUB r) : Tot F o s := ⟨N, by rw [h]; exact ⟨hd, hn⟩⟩

/-- A finished run agrees with the `Tot` witness. -/
theorem Tot.agree {α} {F : Nat → M α} (hF : MonoF F) {s : St} {N n : Nat} (hN : Done (runM (F N) o s))
    (hn : Done (runM (F n) o s)) : runM (F n) o s = runM (F N) o s := by
  rcases Nat.le_total n N with h | h
  · exact (hF.le h o s hn).symm
  · exact hF.le h o s hN

theorem Tot.noUB {α} {F : Nat → M α} (hF : MonoF F) {s : St} (h : Tot F o s) (n : Nat) :
    NoUB (runM (F n) o s).1 := by
  obtain ⟨N, hd, hu⟩ := h
  by_cases hn : Done (runM (F n) o s)
  · rw [Tot.agree hF hd hn]; exact hu
  · have : (runM (F n) o s).1 = .error .outOfFuel := by simpa [Done] using hn
    rw [this]; exact NoUB.oof

theorem Tot.done {α} {F : Nat → M α} (hF : MonoF F) {s : St} (h : Tot F o s) :
    ∃ N, ∀ n, N ≤ n → Done (runM (F n) o s) := by
  obtain ⟨N, hd, -⟩ := h
  exact ⟨N, fun n hn => by rw [hF.le hn o s hd]; exact hd⟩

theorem tot_andThen {α β} {F : Nat → M α} {G : Nat → α → M β} (hF : MonoF F) (hG : ∀ a, MonoF (G · a))
    {s : St} (h1 : Tot F o s) (h2 : ∀ n a s₁, runM (F n) o s = (.ok a, s₁) → Tot (G · a) o s₁) :
    ∃ N, Fin (andThen (runM (F N) o s) fun a s₁ => runM (G N a) o s₁) := by
  obtain ⟨N₁, hd₁, hu₁⟩ := h1
  rcases hr : runM (F N₁) o s with ⟨r, s₁⟩
  rw [hr] at hd₁ hu₁
  rcases r with e | a
  · refine ⟨N₁, ?_⟩
    rw [hr]
    exact ⟨by simpa [Done, andThen] using hd₁, by simp only [andThen]; exact NoUB.error_cast hu₁⟩
  · obtain ⟨N₂, hd₂, hu₂⟩ := h2 N₁ a s₁ hr
    refine ⟨max N₁ N₂, ?_⟩
    have e1 : runM (F (max N₁ N₂)) o s = (.ok a, s₁) := by
      rw [(hF.le (Nat.le_max_left N₁ N₂)) o s (by rw [hr]; simp [Done]), hr]
    rw [e1, andThen_ok, (hG a).le (Nat.le_max_right N₁ N₂) o s₁ hd₂]
    exact ⟨hd₂, hu₂⟩

variable {P : Program} {L : Lib}

theorem tot_decl {x : Nat} {e : Expr} {s : St} (h : Tot (eval P L · e) o s) : Tot (exec P L · (.decl x e)) o s := by
  obtain ⟨N, hN⟩ := tot_andThen (G := fun _ v => setLocal x v) (monoF_eval P L e) (fun _ => MonoF.const _) h
    (fun _ v s₁ _ => ⟨0, by simp [runM_setLocal, Fin, Done]; exact NoUB.ok ()⟩)
  exact ⟨N + 1, by rw [sym_decl]; exact hN⟩

theorem tot_block {ss : List Stmt} {s : St} (h : Tot (execList P L · ss) o s) : Tot (exec P L · (.block ss)) o s := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N + 1, by rw [sym_block]; exact hN⟩

theorem tot_nil {s : St} : Tot (execList P L · []) o s := ⟨1, by rw [sym_listNil]; exact ⟨by simp [Done], NoUB.ok ()⟩⟩

theorem tot_cons {x : Stmt} {xs : List Stmt} {s : St} (h1 : Tot (exec P L · x) o s)
    (h2 : ∀ n s₁, runM (exec P L n x) o s = (.ok (), s₁) → Tot (execList P L · xs) o s₁) :
    Tot (execList P L · (x :: xs)) o s := by
  obtain ⟨N, hN⟩ := tot_andThen (G := fun n _ => execList P L n xs) (monoF_exec P L x)
    (fun _ => monoF_execList P L xs) h1 (fun n u s₁ h => by cases u; exact h2 n s₁ h)
  exact ⟨N + 1, by rw [sym_listCons]; exact hN⟩

theorem tot_skip {s : St} : Tot (exec P L · .skip) o s := ⟨1, by rw [sym_skip]; exact ⟨by simp [Done], NoUB.ok ()⟩⟩

theorem tot_brk {s : St} : Tot (exec P L · .brk) o s :=
  ⟨1, by rw [sym_brk]; exact ⟨by simp [Done], fun _ => ⟨by simp, by simp⟩⟩⟩

theorem tot_ite {c : Expr} {t e : Stmt} {s : St} (h1 : Tot (eval P L · c) o s)
    (h2 : ∀ n v s₁, runM (eval P L n c) o s = (.ok v, s₁) → ∃ b, v = .bool b ∧
      Tot (exec P L · (if b then t else e)) o s₁) : Tot (exec P L · (.ite c t e)) o s := by
  have hG : ∀ v, MonoF (fun n => (do if ← asBool v then exec P L n t else exec P L n e : M Unit)) := by
    intro v n o' s'
    cases v
    case bool b =>
      cases b <;> simp only [asBool, runM_bind', runM_pure, andThen_ok, Bool.false_eq_true, ite_true, ite_false] <;>
        first | exact monoF_exec P L t n o' s' | exact monoF_exec P L e n o' s'
    all_goals (intro _; simp only [asBool, runM_bind', runM_throw, andThen_error])
  have h2' : ∀ n v s₁, runM (eval P L n c) o s = (.ok v, s₁) →
      Tot (fun n => (do if ← asBool v then exec P L n t else exec P L n e : M Unit)) o s₁ := by
    intro n v s₁ h
    obtain ⟨b, rfl, M, hM⟩ := h2 n v s₁ h
    refine ⟨M, ?_⟩
    simp only [asBool, runM_bind', runM_pure, andThen_ok]
    cases b <;> simpa using hM
  obtain ⟨N, hN⟩ := tot_andThen (monoF_eval P L c) hG h1 h2'
  refine ⟨N + 1, ?_⟩
  have hfun : (fun v s₁ => andThen (runM (asBool v) o s₁) fun b s₂ =>
      if b = true then runM (exec P L N t) o s₂ else runM (exec P L N e) o s₂) =
      (fun v s₁ => runM (do if ← asBool v then exec P L N t else exec P L N e) o s₁) := by
    funext v s₁; rw [runM_bind']; congr 1; funext b s₂; split <;> rfl
  rw [sym_ite, hfun]; exact hN

theorem tot_call {f : String} {args : List Expr} {s : St} (h1 : Tot (evalList P L · args) o s)
    (h2 : ∀ n vs s₁, runM (evalList P L n args) o s = (.ok vs, s₁) → Tot (callFunc P L · f vs) o s₁) :
    Tot (eval P L · (.call f args)) o s := by
  obtain ⟨N, hN⟩ := tot_andThen (G := fun n vs => callFunc P L n f vs) (monoF_evalList P L args)
    (fun vs => monoF_callFunc P L f vs) h1 h2
  exact ⟨N + 1, by rw [sym_call]; exact hN⟩

theorem tot_lib {f : String} {args : List Expr} {s : St} (h1 : Tot (evalList P L · args) o s)
    (h2 : ∀ n vs s₁, runM (evalList P L n args) o s = (.ok vs, s₁) → Fin (runM (L f vs) o s₁)) :
    Tot (eval P L · (.lib f args)) o s := by
  obtain ⟨N, hN⟩ := tot_andThen (G := fun _ vs => L f vs) (monoF_evalList P L args)
    (fun _ => MonoF.const _) h1 (fun n vs s₁ h => ⟨0, h2 n vs s₁ h⟩)
  exact ⟨N + 1, by rw [sym_lib]; exact hN⟩

theorem tot_forEach {x : Nat} {e : Expr} {b : Stmt} {s : St} (h1 : Tot (eval P L · e) o s)
    (h2 : ∀ n v s₁, runM (eval P L n e) o s = (.ok v, s₁) → Tot (elements · v) o s₁ ∧
      ∀ k xs s₂, runM (elements k v) o s₁ = (.ok xs, s₂) → Tot (forEachLoop P L · x xs b) o s₂) :
    Tot (exec P L · (.forEach x e b)) o s := by
  have hG : ∀ v, MonoF (fun n => elements n v >>= fun xs => forEachLoop P L n x xs b) := by
    intro v n o' s' hd
    simp only [runM_bind'] at hd ⊢
    rcases he : runM (elements n v) o' s' with ⟨r, s₂⟩
    rw [he] at hd
    rw [(monoF_elements v n) o' s' (by rw [he]; rcases r with _ | _ <;> simp_all [Done, andThen]), he]
    rcases r with e | xs
    · simp only [andThen_error]
    · simp only [andThen_ok] at hd ⊢
      exact monoF_forEachLoop P L x xs b n o' s₂ hd
  have h2' : ∀ n v s₁, runM (eval P L n e) o s = (.ok v, s₁) →
      Tot (fun n => elements n v >>= fun xs => forEachLoop P L n x xs b) o s₁ := by
    intro n v s₁ h
    obtain ⟨he, hl⟩ := h2 n v s₁ h
    obtain ⟨M, hM⟩ := tot_andThen (G := fun k xs => forEachLoop P L k x xs b) (monoF_elements v)
      (fun xs => monoF_forEachLoop P L x xs b) he hl
    exact ⟨M, by rw [runM_bind']; exact hM⟩
  obtain ⟨N, hN⟩ := tot_andThen (monoF_eval P L e) hG h1 h2'
  refine ⟨N + 1, ?_⟩
  have hfun : (fun v s₁ => andThen (runM (elements N v) o s₁) fun xs s₂ => runM (forEachLoop P L N x xs b) o s₂) =
      (fun v s₁ => runM (elements N v >>= fun xs => forEachLoop P L N x xs b) o s₁) := by
    funext v s₁; rw [runM_bind']
  rw [sym_forEach, hfun]; exact hN

/-- `permute` finishes once its fuel exceeds the list's length. -/
theorem fin_permute {α} : ∀ (n : Nat) (xs : List α), xs.length < n → ∀ s, Fin (runM (permute n xs) o s) := by
  intro n
  induction n with
  | zero => intro xs h; omega
  | succ n ih =>
    intro xs hlen s
    cases xs with
    | nil => simp [permute, runM_pure, Fin, Done]; exact NoUB.ok _
    | cons x xs =>
      simp only [permute, runM_bind, runM_choose]
      have hl : ((x :: xs).eraseIdx (o s.tick % (x :: xs).length % (x :: xs).length)).length < n := by
        have hm := Nat.mod_lt (o s.tick % (x :: xs).length) (List.length_pos_of_ne_nil (List.cons_ne_nil x xs))
        rw [List.length_eraseIdx]; simp only [List.length_cons] at hlen hm ⊢
        split <;> omega
      obtain ⟨hd, hu⟩ := ih _ hl { s with tick := s.tick + 1 }
      rcases hr : runM (permute n ((x :: xs).eraseIdx (o s.tick % (x :: xs).length % (x :: xs).length))) o
          { s with tick := s.tick + 1 } with ⟨r, s₁⟩
      rw [hr] at hd hu
      rcases r with e | rest
      · exact ⟨by simpa [Done] using hd, by simpa using NoUB.error_cast hu⟩
      · simp [runM_pure, Fin, Done]; exact NoUB.ok _

theorem tot_permute {α} (xs : List α) (s : St) : Tot (permute · xs) o s := ⟨_, fin_permute _ xs (Nat.lt_succ_self _) s⟩

/-- A range-`for`'s loop with an invariant indexed by the elements left. -/
theorem tot_forEachLoop {x : Nat} {b : Stmt} (Inv : List Val → St → Prop)
    (hb : ∀ v vs s, Inv (v :: vs) s →
      Tot (exec P L · b) o { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x } ∧
      ∀ n r s', runM (exec P L n b) o
        { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x } = (r, s') →
        Normal r → Inv vs s') :
    ∀ vs s, Inv vs s → Tot (forEachLoop P L · x vs b) o s := by
  intro vs
  induction vs with
  | nil => intro s _; exact ⟨1, by simp [forEachLoop, runM_pure, Fin, Done]; exact NoUB.ok ()⟩
  | cons v vs ih =>
    intro s hs
    obtain ⟨⟨N₁, hd₁, hu₁⟩, hinv⟩ := hb v vs s hs
    set s₀ : St := { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x }
    rcases hr : runM (exec P L N₁ b) o s₀ with ⟨r, s₁⟩
    rw [hr] at hd₁ hu₁
    have hstep : ∀ N, N₁ ≤ N → runM (exec P L N b) o s₀ = (r, s₁) := fun N hN => by
      rw [(monoF_exec P L b).le hN o s₀ (by rw [hr]; exact hd₁), hr]
    have key : ∀ N, N₁ ≤ N → (∀ s', Normal r → s' = s₁ → Fin (runM (forEachLoop P L N x vs b) o s')) →
        Fin (runM (forEachLoop P L (N + 1) x (v :: vs) b) o s) := by
      intro N hN hk
      simp only [forEachLoop, runM_bind, runM_setLocal, runM_tryCatch]
      rw [hstep N hN]
      rcases r with a | u
      · cases a <;> simp [runM_pure, runM_throw, Fin, Done]
        all_goals first
          | exact NoUB.ok ()
          | exact hu₁
          | exact NoUB.error_cast hu₁
          | exact hk s₁ (Or.inr (Or.inr rfl)) rfl
          | exact absurd rfl hd₁
      · simp [runM_pure]
        exact hk s₁ (Or.inl rfl) rfl
    by_cases hn : Normal r
    · obtain ⟨N₂, hd₂, hu₂⟩ := ih s₁ (hinv N₁ r s₁ hr hn)
      refine ⟨max N₁ N₂ + 1, key _ (Nat.le_max_left _ _) (fun s' _ hs' => ?_)⟩
      rw [hs', (monoF_forEachLoop P L x vs b).le (Nat.le_max_right N₁ N₂) o s₁ hd₂]
      exact ⟨hd₂, hu₂⟩
    · refine ⟨N₁ + 1, key _ le_rfl (fun s' h => absurd h hn)⟩

/-- A loop with a variant: `Inv k` at the head, `InvB k` once the condition held, and
the step lowers `k`. -/
theorem tot_loop {c : Expr} {b st : Stmt} (Inv InvB : Nat → St → Prop)
    (hc : ∀ k s, Inv k s → Tot (eval P L · c) o s ∧
      ∀ n v s', runM (eval P L n c) o s = (.ok v, s') → ∃ bv, v = .bool bv ∧ (bv = true → InvB k s'))
    (hb : ∀ k s, InvB k s → Tot (exec P L · b) o s ∧
      ∀ n r s', runM (exec P L n b) o s = (r, s') → Normal r → InvB k s')
    (hst : ∀ k s, InvB k s → Tot (exec P L · st) o s ∧
      ∀ n s', runM (exec P L n st) o s = (.ok (), s') → ∃ k', k' < k ∧ Inv k' s') :
    ∀ k s, Inv k s → Tot (exec P L · (.loop c b st)) o s := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hs
  obtain ⟨⟨Nc, hdc, huc⟩, hcv⟩ := hc k s hs
  rcases hce : runM (eval P L Nc c) o s with ⟨rc, s₁⟩
  rw [hce] at hdc huc
  have lc : ∀ N, Nc ≤ N → runM (eval P L N c) o s = (rc, s₁) := fun N h => by
    rw [(monoF_eval P L c).le h o s (by rw [hce]; exact hdc), hce]
  -- the condition's outcome
  rcases rc with e | v
  · exact ⟨Nc + 1, by
      beta_reduce; rw [exec]; simp only [runM_bind]; rw [lc Nc le_rfl]
      exact ⟨by simpa [Done] using hdc, NoUB.error_cast huc⟩⟩
  obtain ⟨bv, rfl, hB⟩ := hcv Nc _ _ hce
  cases bv
  · exact ⟨Nc + 1, by
      beta_reduce; rw [exec]; simp only [runM_bind]; rw [lc Nc le_rfl]
      simp [asBool, runM_pure, Fin, Done]; exact NoUB.ok ()⟩
  have hs₁ := hB rfl
  obtain ⟨⟨Nb, hdb, hub⟩, hbi⟩ := hb k s₁ hs₁
  rcases hbr : runM (exec P L Nb b) o s₁ with ⟨rb, s₂⟩
  rw [hbr] at hdb hub
  have lb : ∀ N, Nb ≤ N → runM (exec P L N b) o s₁ = (rb, s₂) := fun N h => by
    rw [(monoF_exec P L b).le h o s₁ (by rw [hbr]; exact hdb), hbr]
  -- the loop at fuel `N + 1` once the body's outcome is known
  have unfold : ∀ N, Nc ≤ N → Nb ≤ N → runM (exec P L (N + 1) (.loop c b st)) o s =
      match rb with
      | .ok () => andThen (runM (exec P L N st) o s₂) fun _ s₃ => runM (exec P L N (.loop c b st)) o s₃
      | .error .cont => andThen (runM (exec P L N st) o s₂) fun _ s₃ => runM (exec P L N (.loop c b st)) o s₃
      | .error .brk => (.ok (), s₂)
      | .error e => (.error e, s₂) := by
    intro N h1 h2
    rw [exec]; simp only [runM_bind]; rw [lc N h1]
    simp only [asBool, runM_pure, ite_true, runM_tryCatch, runM_bind]
    rw [lb N h2]
    rcases rb with e | u
    · cases e <;> simp [runM_pure, runM_throw, runM_bind']
    · simp [runM_pure, runM_bind']
  -- after the body, a normal end runs the step and the loop again
  have cont : Normal rb → rb ≠ .error .brk → Tot (exec P L · (.loop c b st)) o s := by
    intro hn hnb
    have hs₂ := hbi Nb rb s₂ hbr hn
    obtain ⟨⟨Ns, hds, hus⟩, hsi⟩ := hst k s₂ hs₂
    rcases hsr : runM (exec P L Ns st) o s₂ with ⟨rs, s₃⟩
    rw [hsr] at hds hus
    have ls : ∀ N, Ns ≤ N → runM (exec P L N st) o s₂ = (rs, s₃) := fun N h => by
      rw [(monoF_exec P L st).le h o s₂ (by rw [hsr]; exact hds), hsr]
    have key : ∀ N, Nc ≤ N → Nb ≤ N → Ns ≤ N → runM (exec P L (N + 1) (.loop c b st)) o s =
        andThen (rs, s₃) fun _ s₄ => runM (exec P L N (.loop c b st)) o s₄ := by
      intro N h1 h2 h3
      rw [unfold N h1 h2, ← ls N h3]
      rcases hn with rfl | rfl | rfl
      · rfl
      · exact absurd rfl hnb
      · rfl
    rcases rs with e | u
    · exact ⟨max Nc (max Nb Ns) + 1, by
        rw [key _ (by omega) (by omega) (by omega)]
        exact ⟨by simpa [Done, andThen] using hds, by simp only [andThen]; exact hus⟩⟩
    · obtain ⟨k', hk', hinv⟩ := hsi Ns s₃ hsr
      obtain ⟨NL, hdL, huL⟩ := ih k' hk' s₃ hinv
      refine ⟨max Nc (max Nb (max Ns NL)) + 1, ?_⟩
      rw [key _ (by omega) (by omega) (by omega), andThen_ok,
        (monoF_exec P L _).le (by omega : NL ≤ max Nc (max Nb (max Ns NL))) o s₃ hdL]
      exact ⟨hdL, huL⟩
  rcases rb with e | u
  · cases e
    case brk => exact ⟨max Nc Nb + 1, by rw [unfold _ (by omega) (by omega)]; simp [Fin, Done]; exact NoUB.ok ()⟩
    case cont => exact cont (Or.inr (Or.inr rfl)) (by simp)
    all_goals exact ⟨max Nc Nb + 1, by
      rw [unfold _ (by omega) (by omega)]
      first
        | exact ⟨hdb, hub⟩
        | exact ⟨by simpa using hdb, hub⟩⟩
  · exact cont (Or.inl rfl) (by simp)

/-- A call whose body finishes without `ub`/`stuck` and never ends in `break`/`continue`. -/
theorem tot_callFunc {f : String} {vs : List Val} {fn : Func} (hl : P.lookup f = some fn)
    (hlen : fn.params.length = vs.length) {st : St}
    (hb : Tot (exec P L · fn.body) o { st with locals := fn.params.zip vs, uninit := [] })
    (hnb : ∀ m, NB (exec P L m fn.body)) : Tot (callFunc P L · f vs) o st := by
  obtain ⟨N, hd, hu⟩ := hb
  refine ⟨N + 1, ?_⟩
  simp only [callFunc, hl, hlen, bne_self_eq_false, Bool.false_eq_true, ite_false, runM_bind, runM_tryCatch,
    runM_get, runM_modify]
  rcases hr : runM (exec P L N fn.body) o { st with locals := fn.params.zip vs, uninit := [] } with ⟨r, s₁⟩
  have h2 := hnb N o { st with locals := fn.params.zip vs, uninit := [] }
  rw [hr] at hd hu h2
  rcases r with e | u
  · cases e <;> simp [runM_pure, runM_throw, runM_bind, runM_modify, Fin, Done]
    all_goals first
      | exact NoUB.ok _
      | exact NoUB.exn _
      | exact absurd rfl h2.1
      | exact absurd rfl h2.2
      | exact NoUB.error_cast hu
      | exact absurd rfl hd
  · simp [runM_pure, Fin, Done]; exact NoUB.ok _

/-- `tot_forEachLoop` with an invariant on the state and the elements drawn from `vs₀`. -/
theorem tot_forEachLoop_mem {x : Nat} {b : Stmt} (Inv : St → Prop) (vs₀ : List Val)
    (hb : ∀ v s, v ∈ vs₀ → Inv s →
      Tot (exec P L · b) o { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x } ∧
      ∀ n r s', runM (exec P L n b) o
        { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x } = (r, s') →
        Normal r → Inv s') :
    ∀ vs s, (∀ v ∈ vs, v ∈ vs₀) → Inv s → Tot (forEachLoop P L · x vs b) o s := by
  intro vs s hsub hs
  refine tot_forEachLoop (fun vs s => (∀ v ∈ vs, v ∈ vs₀) ∧ Inv s) (fun v vs s ⟨hsub, hs⟩ => ?_) vs s ⟨hsub, hs⟩
  obtain ⟨ht, hi⟩ := hb v s (hsub v (by simp)) hs
  exact ⟨ht, fun n r s' h hn => ⟨fun w hw => hsub w (by simp [hw]), hi n r s' h hn⟩⟩

/-- Two finished runs of a monotone family agree. -/
theorem fin_agree {α} {F : Nat → M α} (hF : MonoF F) {s s₀ s₁ : St} {N n : Nat} {r₀ r₁ : Except Abrupt α}
    (h₀ : runM (F N) o s = (r₀, s₀)) (hd : Done (r₀, s₀)) (h₁ : runM (F n) o s = (r₁, s₁)) (hd₁ : Done (r₁, s₁)) :
    r₁ = r₀ ∧ s₁ = s₀ := by
  have := Tot.agree hF (N := N) (n := n) (s := s) (by rw [h₀]; exact hd) (by rw [h₁]; exact hd₁)
  rw [h₀, h₁] at this
  simpa using this

theorem tot_call_known {f : String} {args : List Expr} {N : Nat} {vs : List Val} {s s₀ : St}
    (hargs : runM (evalList P L N args) o s = (.ok vs, s₀)) (hc : Tot (callFunc P L · f vs) o s₀) :
    Tot (eval P L · (.call f args)) o s :=
  tot_call (Tot.of_run hargs (by simp [Done]) (NoUB.ok _)) (fun n ws s₁ h => by
    obtain ⟨hh, rfl⟩ := fin_agree (monoF_evalList P L args) hargs (by simp [Done]) h (by simp [Done])
    cases hh
    simpa using hc)

theorem tot_lib_known {f : String} {args : List Expr} {N : Nat} {vs : List Val} {s s₀ : St}
    (hargs : runM (evalList P L N args) o s = (.ok vs, s₀)) (hc : Fin (runM (L f vs) o s₀)) :
    Tot (eval P L · (.lib f args)) o s :=
  tot_lib (Tot.of_run hargs (by simp [Done]) (NoUB.ok _)) (fun n ws s₁ h => by
    obtain ⟨hh, rfl⟩ := fin_agree (monoF_evalList P L args) hargs (by simp [Done]) h (by simp [Done])
    cases hh
    simpa using hc)

theorem tot_ite_known {c : Expr} {t e : Stmt} {N : Nat} {b : Bool} {s s₀ : St}
    (hc : runM (eval P L N c) o s = (.ok (.bool b), s₀)) (hb : Tot (exec P L · (if b then t else e)) o s₀) :
    Tot (exec P L · (.ite c t e)) o s :=
  tot_ite (Tot.of_run hc (by simp [Done]) (NoUB.ok _)) (fun n v s₁ h => by
    obtain ⟨hh, rfl⟩ := fin_agree (monoF_eval P L c) hc (by simp [Done]) h (by simp [Done])
    cases hh
    exact ⟨b, rfl, hb⟩)

theorem tot_forEach_known {x : Nat} {e : Expr} {b : Stmt} {N : Nat} {v : Val} {s s₀ : St}
    (hev : runM (eval P L N e) o s = (.ok v, s₀)) (hel : Tot (elements · v) o s₀)
    (hl : ∀ k xs s₂, runM (elements k v) o s₀ = (.ok xs, s₂) → Tot (forEachLoop P L · x xs b) o s₂) :
    Tot (exec P L · (.forEach x e b)) o s :=
  tot_forEach (Tot.of_run hev (by simp [Done]) (NoUB.ok _)) (fun n w s₁ h => by
    obtain ⟨hh, rfl⟩ := fin_agree (monoF_eval P L e) hev (by simp [Done]) h (by simp [Done])
    cases hh
    exact ⟨hel, hl⟩)

theorem tot_elements_seq {t : Ty} {vs : List Val} {s : St} : Tot (elements · (.seq t vs)) o s :=
  ⟨0, by rw [sym_elements_seq]; exact ⟨by simp [Done], NoUB.ok _⟩⟩

theorem tot_elements_uset {t : Ty} {vs : List Val} {s : St} : Tot (elements · (.uset t vs)) o s :=
  tot_permute vs s

end general

end Proofs
