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

public import Core.Env

/-! Environment answers a C++ environment can give. Not used by the interpreter (`callEnv`
takes any answer): a tool for theorems that exhibit an environment.

A theorem quantified over every environment needs nothing here: an answer no C++ object can
hold (an `int` above `INT_MAX`, an element of another type than its container's) only adds
runs, so the theorem holds of the real environments a fortiori. A theorem that exhibits an
environment (a non-vacuity witness, a back-test, a refutation) must not rest on such an
answer: no real environment gives it, and the run it shows may be impossible in C++. Such a
theorem uses `rangedEnv fns`, which answers what `fns` answers when the answer is well formed
(`Val.wellFormed`) and crashes otherwise, so a run that still shows what the theorem claims
consumed only well-formed answers (`rangedEnv_wf`); every contract `fns` meets about its normal
answers carries over (`rangedEnv_ok`). Not checked: that a record's fields have the types its C++ class declares
(the value names the record, not its field types). -/

@[expose] public section

namespace Cxx

/-- The value has the shape of type `t` at the top: its constructor, the kind of an integer,
the name of a record, the element types of a container. -/
def Ty.tags : Ty → Val → Bool
  | .void, .unit | .bool, .bool _ | .bytes, .bytes _ | .f64, .f64 _ => true
  | .int k, .int k' _ => k == k'
  | .record n, .record n' _ => n == n'
  | .seq t, .seq t' _ | .opt t, .opt t' _ | .uset t, .uset t' _ => t == t'
  | .omap k v, .omap k' v' _ | .umap k v, .umap k' v' _ => k == k' && v == v'
  | _, _ => false

mutual
/-- Well formed: every integer within its kind's range, and every element of a container and
the stored value of a Thrift optional field of the type the container or field declares
(`Ty.tags`), at every depth. -/
def Val.wellFormed : Val → Bool
  | .int k z => k.inRange z
  | .record _ fs => Val.wellFormedList fs
  | .seq t vs => Val.wellFormedElems t vs
  | .opt _ none => true
  | .opt t (some v) => Ty.tags t v && Val.wellFormed v
  | .omap k v es => Val.wellFormedPairs k v es
  | .umap k v es => Val.wellFormedPairs k v es
  | .uset k es => Val.wellFormedElems k es
  | .tfield t _ v => Ty.tags t v && Val.wellFormed v
  | .unit | .bool _ | .bytes _ | .f64 _ => true
def Val.wellFormedList : List Val → Bool
  | [] => true
  | v :: vs => Val.wellFormed v && Val.wellFormedList vs
def Val.wellFormedElems (t : Ty) : List Val → Bool
  | [] => true
  | v :: vs => Ty.tags t v && Val.wellFormed v && Val.wellFormedElems t vs
def Val.wellFormedPairs (k t : Ty) : List (Val × Val) → Bool
  | [] => true
  | (a, b) :: es =>
      Ty.tags k a && Val.wellFormed a && Ty.tags t b && Val.wellFormed b && Val.wellFormedPairs k t es
end

/-- `fns`, with an answer that is not well formed turned into a crash. -/
def rangedEnv (fns : String → EnvFn) : String → EnvFn := fun f args =>
  (fns f args).bind fun v =>
    if Val.wellFormed v then .pure v else .stop (.fault s!"{f}: an answer no C++ object can hold")

theorem EnvM.run_bind {α β} (m : EnvM α) (k : α → EnvM β) (o : Nat → Nat) (t : Nat) :
    (m.bind k).run o t =
      match m.run o t with
      | (.ok a, t₁) => (k a).run o t₁
      | (.error e, t₁) => (.error e, t₁) := by
  induction m generalizing t with
  | pure a => rfl
  | stop e => rfl
  | choice n k' ih => exact ih _ _

/-- A normal answer of `rangedEnv fns` is one of `fns`, and well formed. -/
theorem rangedEnv_ok {fns : String → EnvFn} {f : String} {args : List Val} {o : Nat → Nat}
    {t t' : Nat} {v : Val} (h : (rangedEnv fns f args).run o t = (.ok v, t')) :
    (fns f args).run o t = (.ok v, t') ∧ Val.wellFormed v = true := by
  unfold rangedEnv at h
  rw [EnvM.run_bind] at h
  rcases hr : (fns f args).run o t with ⟨r, t₁⟩
  rw [hr] at h
  rcases r with e | a
  · cases h
  · by_cases hw : Val.wellFormed a = true
    · simp only [hw, ite_true, EnvM.run, Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hw⟩
    · simp only [hw, Bool.false_eq_true, ite_false, EnvM.run, Prod.mk.injEq] at h
      cases h.1

/-- The same, of the end alone (the form environment contracts take). -/
theorem rangedEnv_ok₁ {fns : String → EnvFn} {f : String} {args : List Val} {o : Nat → Nat}
    {t : Nat} {v : Val} (h : ((rangedEnv fns f args).run o t).1 = .ok v) :
    ((fns f args).run o t).1 = .ok v ∧ Val.wellFormed v = true := by
  rcases hr : (rangedEnv fns f args).run o t with ⟨r, t'⟩
  rw [hr] at h
  subst h
  obtain ⟨h1, h2⟩ := rangedEnv_ok hr
  rw [h1]
  exact ⟨rfl, h2⟩

/-- **Every normal answer of `rangedEnv fns` is well formed.** -/
theorem rangedEnv_wf (fns : String → EnvFn) :
    ∀ f args o t v t', (rangedEnv fns f args).run o t = (.ok v, t') → Val.wellFormed v = true :=
  fun _ _ _ _ _ _ h => (rangedEnv_ok h).2

/-! ## Answers of the entry's C++ type

A translation lists the Lean type of each environment entry's answer at its calls
(`envAnswers`, from the C++ type the frontend sees at each call: the result type, `$out`
for a call with out-arguments, an optional for an environment pointer). `typedEnv sigs fns`
also crashes on an answer whose top-level shape is none of the types `sigs` lists for its
entry (`Ty.tags`); an entry `sigs` does not list is checked for well-formedness alone. -/

/-- A well-formed answer of `f` whose top-level shape is one of the types `sigs` lists. -/
def answerOk (sigs : List (String × List Ty)) (f : String) (v : Val) : Bool :=
  Val.wellFormed v &&
    match sigs.lookup f with
    | some tys => tys.any fun t => Ty.tags t v
    | none => true

/-- `fns`, with an answer `answerOk` rejects turned into a crash. -/
def typedEnv (sigs : List (String × List Ty)) (fns : String → EnvFn) : String → EnvFn :=
  fun f args =>
    (fns f args).bind fun v =>
      if answerOk sigs f v then .pure v
      else .stop (.fault s!"{f}: an answer no C++ object of its type can hold")

/-- A normal answer of `typedEnv sigs fns` is one of `fns`, and `answerOk`. -/
theorem typedEnv_ok {sigs : List (String × List Ty)} {fns : String → EnvFn} {f : String}
    {args : List Val} {o : Nat → Nat} {t t' : Nat} {v : Val}
    (h : (typedEnv sigs fns f args).run o t = (.ok v, t')) :
    (fns f args).run o t = (.ok v, t') ∧ answerOk sigs f v = true := by
  unfold typedEnv at h
  rw [EnvM.run_bind] at h
  rcases hr : (fns f args).run o t with ⟨r, t₁⟩
  rw [hr] at h
  rcases r with e | a
  · cases h
  · by_cases hw : answerOk sigs f a = true
    · simp only [hw, ite_true, EnvM.run, Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hw⟩
    · simp only [hw, Bool.false_eq_true, ite_false, EnvM.run, Prod.mk.injEq] at h
      cases h.1

/-- The same, of the end alone (the form environment contracts take). -/
theorem typedEnv_ok₁ {sigs : List (String × List Ty)} {fns : String → EnvFn} {f : String}
    {args : List Val} {o : Nat → Nat} {t : Nat} {v : Val}
    (h : ((typedEnv sigs fns f args).run o t).1 = .ok v) :
    ((fns f args).run o t).1 = .ok v ∧ answerOk sigs f v = true := by
  rcases hr : (typedEnv sigs fns f args).run o t with ⟨r, t'⟩
  rw [hr] at h
  subst h
  obtain ⟨h1, h2⟩ := typedEnv_ok hr
  rw [h1]
  exact ⟨rfl, h2⟩

theorem answerOk_wf {sigs : List (String × List Ty)} {f : String} {v : Val}
    (h : answerOk sigs f v = true) : Val.wellFormed v = true := by
  unfold answerOk at h
  exact (Bool.and_eq_true _ _ ▸ h).1

theorem answerOk_tags {sigs : List (String × List Ty)} {f : String} {v : Val} {tys : List Ty}
    (h : answerOk sigs f v = true) (hf : sigs.lookup f = some tys) :
    tys.any (fun t => Ty.tags t v) = true := by
  unfold answerOk at h
  rw [hf] at h
  exact (Bool.and_eq_true _ _ ▸ h).2

/-- **Every normal answer of `typedEnv sigs fns` is well formed, of a listed type.** -/
theorem typedEnv_wf (sigs : List (String × List Ty)) (fns : String → EnvFn) :
    ∀ f args o t v t', (typedEnv sigs fns f args).run o t = (.ok v, t') →
      Val.wellFormed v = true ∧ ∀ tys, sigs.lookup f = some tys → tys.any (fun t => Ty.tags t v) = true :=
  fun _ _ _ _ _ _ h => ⟨answerOk_wf (typedEnv_ok h).2, fun _ hf => answerOk_tags (typedEnv_ok h).2 hf⟩

end Cxx
