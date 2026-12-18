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

public import Erlang.Semantics.Syntax
public import Erlang.Semantics.Float

@[expose] public section

namespace Erlang

inductive Abrupt where
  | exc (cls : String) (reason : Val)
  | stuck (why : String)
  | outOfFuel
  deriving Repr, Inhabited
abbrev Locals := List (Nat × Val)
structure St where
  locals : Locals
  steps : Nat
  deriving Inhabited
abbrev M := ExceptT Abrupt (StateM St)
def tick (k : Nat := 1) : M Unit := do
  let s ← get
  if s.steps < k then throw .outOfFuel
  set {s with steps := s.steps - k}
def err {α} (reason : String) : M α := throw (.exc "error" (.atom reason))
def errVal {α} (kind : String) (v : Val) : M α :=
  throw (.exc "error" (.tuple [.atom kind, v]))

mutual
def charge : Val → M Unit
  | .tuple vs => do tick; chargeList vs
  | .cons h t => do tick; charge h; charge t
  | .int z => tick (z.natAbs.log2 / 64 + 1)
  | .map ks vs => do tick; chargeList ks; chargeList vs
  | _ => tick
def chargeList : List Val → M Unit
  | [] => pure ()
  | v :: vs => do charge v; chargeList vs
end

def matchPat : Pat → Val → Locals → Option Locals
  | .wild, _, env => some env
  | .var x, v, env =>
      match env.lookup x with
      | some w => if w == v then some env else none
      | none => some ((x,v) :: env)
  | .lit w, v, env => if w == v then some env else none
  | .tuple ps, .tuple vs, env => matchPats ps vs env
  | .cons p q, .cons h t, env => do
      let env ← matchPat p h env
      matchPat q t env
  | .alias p q, v, env => do
      let env ← matchPat p v env
      matchPat q v env
  | .map ks ps, .map mks mvs, env => matchMap ks ps mks mvs env
  | _, _, _ => none
where
  matchMap : List Val → List Pat → List Val → List Val → Locals → Option Locals
    | [], [], _, _, env => some env
    | k :: ks, p :: ps, mks, mvs, env => do
        let v ← mapFind k mks mvs
        let env ← matchPat p v env
        matchMap ks ps mks mvs env
    | _, _, _, _, _ => none
  matchPats : List Pat → List Val → Locals → Option Locals
    | [], [], env => some env
    | p :: ps, v :: vs, env => do
        let env ← matchPat p v env
        matchPats ps vs env
    | _, _, _ => none

def mkInt (z : Int) : M Val := do
  if !integerFits z then err "system_limit"
  tick (z.natAbs.log2 / 64 + 1)
  pure (.int z)
def listLength : Val → Nat → M Nat
  | .nil, n => pure n
  | .cons _ t, n => do tick; listLength t (n+1)
  | _, _ => err "badarg"
def properRev : Val → List Val → M (List Val)
  | .nil, acc => pure acc
  | .cons h t, acc => do tick; properRev t (h :: acc)
  | _, _ => err "badarg"
def prependRev (vs : List Val) (tail : Val) : Val :=
  vs.foldl (fun t h => .cons h t) tail

/-- `X bsr N` for N ≥ 0 (arithmetic: rounds toward minus infinity). -/
def shiftRight (x : Int) (n : Nat) : M Val := do
  tick (x.natAbs.log2 / 64 + 1)
  if n > x.natAbs.log2 + 1 then pure (.int (if x < 0 then -1 else 0))
  else mkInt (x >>> n)
/-- `X bsl N` (a negative N shifts right). A nonzero X shifted by N ≥ 4194240 has a
magnitude of at least 2^4194240: system_limit, decided before computing it. -/
def shiftLeft (x n : Int) : M Val := do
  if n < 0 then shiftRight x n.natAbs
  else if x == 0 then pure (.int 0)
  else if n ≥ integerBits then err "system_limit"
  else mkInt (x * (2 ^ n.toNat : Nat))

/-- A number as a float: integers are rounded (badarith at 2^1024 and above). -/
def toFloat : Val → M Nat
  | .float b => pure b
  | .int z => do
      tick (z.natAbs.log2 / 64 + 1)
      match F64.ofInt z with
      | some b => pure b
      | none => err "badarith"
  | _ => err "badarith"

def evalBin (op : BinOp) (a b : Val) : M Val := do
  match op with
  | .eq | .ne =>
      charge a; charge b
      if a.hasFloat || b.hasFloat then throw (.stuck "float comparison")
      pure (boolean (if op matches .eq then a == b else a != b))
  | .lt | .le | .gt | .ge =>
      charge a; charge b
      if a.hasFn || b.hasFn then throw (.stuck "fun order")
      if a.hasFloat || b.hasFloat then throw (.stuck "float comparison")
      let c := a.compare b
      pure (boolean (match op with
        | .lt => c == .lt | .le => c != .gt
        | .gt => c == .gt | .ge => c != .lt | _ => false))
  | .append => pure (prependRev (← properRev a []) b)
  | .and | .or | .xor =>
      match a,b with
      | .atom x, .atom y =>
          if (x == "true" || x == "false") && (y == "true" || y == "false") then
            let x := x == "true"
            let y := y == "true"
            pure (boolean (match op with
              | .and => x && y | .or => x || y | _ => x != y))
          else err "badarg"
      | _, _ => err "badarg"
  | .fdiv => do
      let x ← toFloat a
      let y ← toFloat b
      tick
      match F64.div x y with
      | some r => pure (.float r)
      | none => err "badarith"
  | op =>
      match a,b with
      | .float _, _ | _, .float _ =>
          match op with
          | .add | .sub | .mul => do
              let x ← toFloat a
              let y ← toFloat b
              tick
              let r := match op with
                | .add => F64.add x y | .sub => F64.sub x y | _ => F64.mul x y
              match r with
              | some r => pure (.float r)
              | none => err "badarith"
          | _ => err "badarith"
      | .int x, .int y =>
          tick (x.natAbs.log2 / 64 + y.natAbs.log2 / 64 + 1)
          match op with
          | .add => mkInt (x+y) | .sub => mkInt (x-y) | .mul => mkInt (x*y)
          | .div => if y == 0 then err "badarith" else mkInt (Int.tdiv x y)
          | .rem => if y == 0 then err "badarith" else mkInt (Int.tmod x y)
          | .band => mkInt (land x y) | .bor => mkInt (lor x y) | .bxor => mkInt (lxor x y)
          | .bsl => shiftLeft x y
          | .bsr => shiftLeft x (-y)
          | _ => throw (.stuck "arithmetic operator")
      | _, _ => err "badarith"
def evalUn (op : UnOp) (a : Val) : M Val :=
  match op,a with
  | .plus, .int _ => pure a
  | .neg, .int x => mkInt (-x)
  | .plus, .float _ => pure a
  | .neg, .float b => pure (.float (F64.neg b))
  | .not, .atom "true" => pure (.atom "false")
  | .not, .atom "false" => pure (.atom "true")
  | .not, _ => err "badarg"
  | .bnot, .int x => mkInt (-x - 1)
  | _, _ => err "badarith"

/-- OTP `lists:nthtail`: at zero the argument must have a list constructor;
at positive N, N cons cells suffice, and the resulting tail may be improper. -/
def nthTail : Nat → Val → M Val
  | 0, v => if v.isList then pure v else err "function_clause"
  | 1, .cons _ t => do tick; pure t
  | n+2, .cons _ t => do tick; nthTail (n+1) t
  | _, _ => err "function_clause"
def sublistLoop : Nat → Val → List Val → M Val
  | 0, _, acc => pure (prependRev acc .nil)
  | _+1, .nil, acc => pure (prependRev acc .nil)
  | n+1, .cons h t, acc => do tick; sublistLoop n t (h :: acc)
  | _, _, _ => err "function_clause"

/-- `lists:member/2` (a BIF): exact equality, scanning until found; a non-list tail
raises badarg. Terms holding a float are stuck (as every float comparison). -/
def listMember (x : Val) : Val → M Val
  | .nil => pure (boolean false)
  | .cons h t => do
      tick
      if x.hasFloat || h.hasFloat then throw (.stuck "float comparison")
      if x == h then pure (boolean true) else listMember x t
  | _ => err "badarg"

/-- A proper list as a Lean list; none for an improper one. -/
def properList : Val → Option (List Val)
  | .nil => some []
  | .cons h t => (properList t).map (h :: ·)
  | _ => none

/-- Insert into a list sorted by `key`, after the elements whose key is not greater;
inserting the elements first to last is a stable sort. -/
def insertBy (key : Val → Val) (x : Val) : List Val → List Val
  | [] => [x]
  | y :: ys => if (key x).compare (key y) == .lt then x :: y :: ys else y :: insertBy key x ys
def sortBy (key : Val → Val) (l : List Val) : List Val := l.foldl (fun acc x => insertBy key x acc) []
/-- Drop each element whose key equals the previous kept one's (keep the first of a run). -/
theorem length_dropWhile_le' (p : Val → Bool) : (l : List Val) → (l.dropWhile p).length ≤ l.length
  | [] => Nat.le_refl _
  | x :: xs => by
    simp only [List.dropWhile]
    cases p x
    · exact Nat.le_refl _
    · have := length_dropWhile_le' p xs; simp only [List.length_cons]; omega
def dedupBy (key : Val → Val) : List Val → List Val
  | [] => []
  | x :: xs => x :: dedupBy key (xs.dropWhile (fun y => (key y).compare (key x) == .eq))
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := length_dropWhile_le' (fun y => (key y).compare (key x) == .eq) xs
  omega
/-- `lists:usort/1` and `lists:ukeysort(1, L)`: a stable sort by the key in term order, keeping
the first of each run of equal keys. Their library inputs are proper lists whose keys
hold no float and no fun (outside: stuck, not a guessed error). -/
def plainKey (v : Val) : Bool := !v.hasFloat && !v.hasFn
def usortModel (l : List Val) : List Val := dedupBy id (sortBy id l)
/-- An element `lists:ukeysort(1, _)` accepts: a tuple whose first element is a plain key. -/
def tupleKeyOk : Val → Bool
  | .tuple (k :: _) => plainKey k
  | _ => false
def key1 : Val → Val
  | .tuple (k :: _) => k
  | v => v

def evalBif (P : Program) (key : String) (args : List Val) : M Val := do
  match key,args with
  | "length/1", [a] => pure (.int (← listLength a 0))
  | "hd/1", [.cons h _] => pure h
  | "tl/1", [.cons _ t] => pure t
  | "hd/1", [_] | "tl/1", [_] => err "badarg"
  | "element/2", [.int n, .tuple vs] =>
      tick vs.length
      if 1 ≤ n ∧ n.toNat ≤ vs.length then pure vs[n.toNat-1]!
      else err "badarg"
  | "element/2", [_,_] => err "badarg"
  | "tuple_size/1", [.tuple vs] => do tick vs.length; pure (.int vs.length)
  | "tuple_size/1", [_] => err "badarg"
  | "abs/1", [.int z] => mkInt z.natAbs
  | "abs/1", [.float b] => pure (.float (if F64.isNeg b then F64.neg b else b))
  | "abs/1", [_] => err "badarg"
  | "min/2", [a,b] => do
      charge a; charge b
      if a.hasFn || b.hasFn then throw (.stuck "fun order")
      pure (if a.compare b == .gt then b else a)
  | "max/2", [a,b] => do
      charge a; charge b
      if a.hasFn || b.hasFn then throw (.stuck "fun order")
      pure (if a.compare b == .lt then b else a)
  | "is_map/1", [a] => pure (boolean (a matches .map _ _))
  | "maps:get/2", [k, .map ks vs] => do
      tick ks.length
      match mapFind k ks vs with
      | some v => pure v
      | none => errVal "badkey" k
  | "maps:get/2", [_, m] => errVal "badmap" m
  | "maps:get/3", [k, .map ks vs, d] => do
      tick ks.length
      pure ((mapFind k ks vs).getD d)
  | "maps:get/3", [_, m, _] => errVal "badmap" m
  | "lists:duplicate/2", [.int n, x] =>
      if n < 0 then err "function_clause"
      else do tick n.toNat; pure (vals (List.replicate n.toNat x))
  | "lists:duplicate/2", [_, _] => err "function_clause"
  | "is_integer/1", [a] => pure (boolean (a matches .int _))
  | "is_number/1", [a] => pure (boolean (a matches .int _ || a matches .float _))
  | "is_float/1", [a] => pure (boolean (a matches .float _))
  | "trunc/1", [.int z] => pure (.int z)
  | "trunc/1", [.float b] =>
      match F64.trunc b with
      | some z => mkInt z
      | none => throw (.stuck "non-finite float")
  | "trunc/1", [_] => err "badarg"
  -- OTP 29 `is_integer(Term, LB, UB)`: badarg unless both bounds are integers.
  | "is_integer/3", [a, .int lo, .int hi] =>
      pure (boolean (match a with | .int z => decide (lo ≤ z ∧ z ≤ hi) | _ => false))
  | "is_integer/3", [_, _, _] => err "badarg"
  | "is_atom/1", [a] => pure (boolean (a matches .atom _))
  | "is_tuple/1", [a] => pure (boolean (a matches .tuple _))
  | "is_list/1", [a] => pure (boolean a.isList)
  | "is_boolean/1", [a] => pure (boolean (a == .atom "true" || a == .atom "false"))
  | "error/1", [a] => throw (.exc "error" a)
  -- `error(Reason, Args)`: Args only annotates the stack trace (any term: OTP 29 raises
  -- Reason whatever Args is).
  | "error/2", [a, _] => throw (.exc "error" a)
  -- `is_function(F, A)`: badarg unless A is a non-negative integer, whatever F is.
  | "is_function/2", [f, .int a] =>
      if a < 0 then err "badarg"
      else pure (boolean (match f with | .fn _ ar => decide ((ar : Int) = a) | _ => false))
  | "is_function/2", [_, _] => err "badarg"
  | "round/1", [.int z] => pure (.int z)
  | "round/1", [.float b] =>
      match F64.roundHalfAway b with
      | some z => mkInt z
      | none => throw (.stuck "non-finite float")
  | "round/1", [_] => err "badarg"
  -- `math:log/1`: the argument as a float (badarith if not a number or too large); zero,
  -- negative: badarith; else the environment's value (`Program.mathLog`), a finite float.
  | "math:log/1", [a] => do
      let x ← toFloat a
      if F64.isZero x || F64.isNeg x then err "badarith"
      else match P.mathLog with
        | some f => if F64.isFinite (f x) then pure (.float (f x))
                    else throw (.stuck "environment math:log/1: not a finite float")
        | none => throw (.stuck "environment math:log/1")
  | "lists:member/2", [x, l] => listMember x l
  | "lists:reverse/2", [l, t] => do
      let r ← properRev l []
      pure (r.foldr Val.cons t)
  | "lists:usort/1", [l] =>
      match properList l with
      | some xs =>
          if xs.all plainKey then do tick xs.length; pure (vals (usortModel xs))
          else throw (.stuck "lists:usort/1: float or fun element")
      | none => throw (.stuck "lists:usort/1: improper list")
  | "lists:ukeysort/2", [.int 1, l] =>
      match properList l with
      | some xs =>
          if xs.all tupleKeyOk then do
            tick xs.length; pure (vals (dedupBy key1 (sortBy key1 xs)))
          else throw (.stuck "lists:ukeysort/2: element outside the slice")
      | none => throw (.stuck "lists:ukeysort/2: improper list")
  | "throw/1", [a] => throw (.exc "throw" a)
  | "exit/1", [a] => throw (.exc "exit" a)
  | "lists:nthtail/2", [.int n, a] =>
      if n < 0 then err "function_clause" else nthTail n.toNat a
  | "lists:nthtail/2", [_,_] => err "function_clause"
  | "lists:sublist/2", [a, .int n] =>
      if n < 0 || !a.isList then err "function_clause" else sublistLoop n.toNat a []
  | "lists:sublist/2", [_,_] => err "function_clause"
  | "lists:reverse/1", [.nil] => pure .nil
  | "lists:reverse/1", [.cons h .nil] => pure (.cons h .nil)
  | "lists:reverse/1", [.cons h (.cons j t)] => do
      pure (vals (← properRev t [j,h]))
  | "lists:reverse/1", [_] => err "function_clause"
  | _, _ => throw (.stuck ("unmodelled BIF " ++ key))

/-- Applying a fun value: `badfun` unless a fun, `badarity` unless the argument count
matches; a fun naming a function outside the translation (an untranslated reference) is stuck. -/
def applyTarget (P : Program) (f : Val) (args : List Val) : M (String × List Val) :=
  match f with
  | .fn key arity =>
      if arity != args.length then throw (.exc "error"
        (.tuple [.atom "badarity", .tuple [f, vals args]]))
      else match P.lookup key with
        | some _ => pure (key, args)
        | none => throw (.stuck ("untranslated fun " ++ key))
  | _ => errVal "badfun" f

def buildMap : List Val → List Val → List Val → List Val → M Val
  | [], [], ks, vs => pure (.map ks vs)
  | k :: kk, v :: vv, ks, vs =>
      if k.isKey then let (ks, vs) := mapPut k v ks vs; buildMap kk vv ks vs
      else throw (.stuck "map key outside slice")
  | _, _, _, _ => throw (.stuck "arity")

/-- A tail call discards its frame; callLoop dispatches without nesting it. -/
inductive Result where
  | val (v : Val)
  | tail (key : String) (args : List Val)
  deriving Inhabited

mutual
def eval (P : Program) : Nat → Expr → M Val
  | 0, _ => throw .outOfFuel
  | n+1, e => do
    tick
    match e with
    | .lit v => pure v
    | .var x =>
        match (← get).locals.lookup x with
        | some v => pure v
        | none => throw (.stuck "unbound variable")
    | .tuple es => pure (.tuple (← evalList P n es))
    | .cons h t =>
        match ← evalList P n [h, t] with
        | [h, t] => pure (.cons h t)
        | _ => throw (.stuck "arity")
    | .bin op a b =>
        match ← evalList P n [a, b] with
        | [a, b] => evalBin op a b
        | _ => throw (.stuck "arity")
    | .un op a => evalUn op (← eval P n a)
    | .andalso a b =>
        match ← eval P n a with
        | .atom "true" => eval P n b
        | .atom "false" => pure (.atom "false")
        | v => errVal "badarg" v
    | .orelse a b =>
        match ← eval P n a with
        | .atom "false" => eval P n b
        | .atom "true" => pure (.atom "true")
        | v => errVal "badarg" v
    | .call key es =>
        let args ← evalList P n es
        let saved := (← get).locals
        let v ← callLoop P n key args
        modify fun s => {s with locals := saved}
        pure v
    | .bif key es => evalBif P key (← evalList P n es)
    | .funref key arity => pure (.fn key arity)
    | .apply f es =>
        match ← evalList P n (f :: es) with
        | fv :: args =>
            let (key, args) ← applyTarget P fv args
            let saved := (← get).locals
            let v ← callLoop P n key args
            modify fun s => {s with locals := saved}
            pure v
        | [] => throw (.stuck "arity")
    | .mapNew ks vs =>
        let all ← evalList P n (ks ++ vs)
        buildMap (all.take ks.length) (all.drop ks.length) [] []
    | .match p rhs =>
        let v ← eval P n rhs
        charge v
        match matchPat p v (← get).locals with
        | none => errVal "badmatch" v
        | some env => modify fun s => {s with locals := env}; pure v
    | .case subj cs =>
        let v ← eval P n subj
        let body ← choose P n cs [v] (← get).locals (.tuple [.atom "case_clause", v])
        evalBody P n body
    | .ite cs =>
        let body ← choose P n cs [] (← get).locals (.atom "if_clause")
        evalBody P n body
    | .block es => evalBody P n es
    | .tryOf body ofCs catchCs =>
        let saved := (← get).locals
        let r ← tryCatch (do pure (Sum.inl (← evalBody P n body))) fun
          | .exc c r => pure (Sum.inr (c, r))
          | a => throw a
        match r with
        | .inl v =>
            if ofCs.isEmpty then pure v
            else
              let body ← choose P n ofCs [v] (← get).locals (.tuple [.atom "try_clause", v])
              evalBody P n body
        | .inr (c, r) =>
            -- the catch clauses see the locals at `try` (the compiler rejects uses of
            -- variables bound in the body); no matching clause re-raises the exception
            modify fun s => {s with locals := saved}
            match ← chooseOpt P n catchCs [.atom c, r] saved with
            | some body => evalBody P n body
            | none => throw (.exc c r)
    | .lc head pat gen filters =>
        let l ← eval P n gen
        let saved := (← get).locals
        let vs ← lcLoop P n head pat filters saved l
        modify fun s => {s with locals := saved}
        pure (vals vs)

/-- The first clause whose patterns match and whose guard passes, or none. -/
def chooseOpt (P : Program) : Nat → List Clause → List Val → Locals → M (Option (List Expr))
  | 0, _, _, _ => throw .outOfFuel
  | _+1, [], _, _ => pure none
  | n+1, .mk ps gs body :: cs, vs, env => do
      tick; chargeList vs
      match matchPat.matchPats ps vs env with
      | none => chooseOpt P n cs vs env
      | some bound =>
          modify fun s => {s with locals := bound}
          if gs.isEmpty || (← guardOr P n gs) then pure (some body)
          else chooseOpt P n cs vs env

/-- One generator of a comprehension over the rest of its list: each element is matched
in the locals at the comprehension (`env`); a non-matching element is skipped; a
non-list tail raises `{bad_generator, Tail}`. The head is evaluated before the rest of
the list (the frontend admits only failure-free heads, so the order is not observable). -/
def lcLoop (P : Program) : Nat → Expr → Pat → List Expr → Locals → Val → M (List Val)
  | 0, _, _, _, _, _ => throw .outOfFuel
  | n+1, head, pat, fs, env, l => do
      tick
      match l with
      | .nil => pure []
      | .cons x t =>
          match matchPat pat x env with
          | none => lcLoop P n head pat fs env t
          | some env' =>
              modify fun s => {s with locals := env'}
              if ← lcFilters P n fs then
                let h ← eval P n head
                let rest ← lcLoop P n head pat fs env t
                pure (h :: rest)
              else lcLoop P n head pat fs env t
      | v => errVal "bad_generator" v

/-- Non-guard filters, left to right: `true` continues, `false` skips the element, any
other value raises `{bad_filter, V}`; exceptions propagate. -/
def lcFilters (P : Program) : Nat → List Expr → M Bool
  | 0, _ => throw .outOfFuel
  | _+1, [] => pure true
  | n+1, f :: fs => do
      match ← eval P n f with
      | .atom "true" => lcFilters P n fs
      | .atom "false" => pure false
      | v => errVal "bad_filter" v

/-- Sibling operands, arguments and elements: Erlang leaves their order unspecified.
They are evaluated left to right; when one raises, the later ones are evaluated too
(`agree`) and must each return or raise the same exception, so every order gives
that exception. Otherwise the outcome depends on the order: stuck. The frontend
admits several fallible siblings only when they are binding-free. -/
def evalList (P : Program) : Nat → List Expr → M (List Val)
  | 0, _ => throw .outOfFuel
  | _+1, [] => pure []
  | n+1, e :: es => do
      let saved := (← get).locals
      let v ← tryCatch (eval P n e) fun
        | .exc c r => do
            -- a raising call leaves the callee's locals: restore the caller's
            modify fun s => {s with locals := saved}
            agree P n es c r; throw (.exc c r)
        | a => throw a
      let vs ← evalList P n es
      pure (v :: vs)

def agree (P : Program) : Nat → List Expr → String → Val → M Unit
  | 0, _, _, _ => throw .outOfFuel
  | _+1, [], _, _ => pure ()
  | n+1, e :: es, c, r => do
      let saved := (← get).locals
      let same ← tryCatch (do let _ ← eval P n e; pure true) fun
        | .exc d s => pure (d == c && s == r)
        | a => throw a
      modify fun s => {s with locals := saved}
      if same then agree P n es c r else throw (.stuck "evaluation order")

def guardAnd (P : Program) : Nat → List Expr → M Bool
  | 0, _ => throw .outOfFuel
  | _+1, [] => pure true
  | n+1, e :: es => do
      let ok ← tryCatch (do pure ((← eval P n e) == .atom "true")) fun
        | .exc _ _ => pure false
        -- In a guard every exception fails the guard, whichever sibling raised first.
        | .stuck "evaluation order" => pure false
        | a => throw a
      if ok then guardAnd P n es else pure false

def guardOr (P : Program) : Nat → List (List Expr) → M Bool
  | 0, _ => throw .outOfFuel
  | _+1, [] => pure false
  | n+1, g :: gs => do
      if ← guardAnd P n g then pure true else guardOr P n gs

def choose (P : Program) : Nat → List Clause → List Val → Locals → Val → M (List Expr)
  | 0, _, _, _, _ => throw .outOfFuel
  | _+1, [], _, _, reason => throw (.exc "error" reason)
  | n+1, .mk ps gs body :: cs, vs, env, reason => do
      tick; chargeList vs
      match matchPat.matchPats ps vs env with
      | none => choose P n cs vs env reason
      | some bound =>
          modify fun s => {s with locals := bound}
          if gs.isEmpty || (← guardOr P n gs) then pure body
          else choose P n cs vs env reason

def evalBody (P : Program) : Nat → List Expr → M Val
  | 0, _ => throw .outOfFuel
  | _+1, [] => throw (.stuck "empty body")
  | n+1, [e] => eval P n e
  | n+1, e :: es => do
      let _ ← eval P n e
      evalBody P n es

def tailExpr (P : Program) : Nat → Expr → M Result
  | 0, _ => throw .outOfFuel
  | n+1, e => do
      match e with
      | .call key es => pure (.tail key (← evalList P n es))
      | .apply f es =>
          match ← evalList P n (f :: es) with
          | fv :: args =>
              let (key, args) ← applyTarget P fv args
              pure (.tail key args)
          | [] => throw (.stuck "arity")
      | .case subj cs =>
          let v ← eval P n subj
          let body ← choose P n cs [v] (← get).locals (.tuple [.atom "case_clause",v])
          tailBody P n body
      | .ite cs =>
          let body ← choose P n cs [] (← get).locals (.atom "if_clause")
          tailBody P n body
      | .block es => tailBody P n es
      | _ => pure (.val (← eval P n e))

def tailBody (P : Program) : Nat → List Expr → M Result
  | 0, _ => throw .outOfFuel
  | _+1, [] => throw (.stuck "empty body")
  | n+1, [e] => tailExpr P n e
  | n+1, e :: es => do
      let _ ← eval P n e
      tailBody P n es

def callLoop (P : Program) : Nat → String → List Val → M Val
  | 0, _, _ => throw .outOfFuel
  | n+1, key, args => do
      tick
      match P.lookup key with
      | none => err "undef"
      | some fn =>
          let body ← choose P n fn.clauses args [] (.atom "function_clause")
          match ← tailBody P n body with
          | .val v => pure v
          | .tail key args => callLoop P n key args
end

/-- External application is restricted to exports, unlike internal local calls. -/
def run (P : Program) (fuel steps : Nat) (key : String) (args : List Val) : Except Abrupt Val :=
  match P.lookup key with
  | some fn =>
      if fn.exported then (callLoop P fuel key args).run.run' {locals := [], steps := steps}
      else .error (.exc "error" (.atom "undef"))
  | none => .error (.exc "error" (.atom "undef"))

end Erlang
