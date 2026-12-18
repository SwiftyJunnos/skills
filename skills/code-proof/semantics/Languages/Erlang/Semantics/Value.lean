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

@[expose] public section

namespace Erlang

/-- OTP 29.1.1, 64-bit: at most 65,535 sign-magnitude limbs. -/
def integerBits : Nat := 4194240
/-- `z.natAbs < 2 ^ integerBits` (the same as `z.natAbs >>> integerBits == 0`; a comparison,
so the kernel never unfolds a 4194240-step shift on a symbolic integer). -/
@[irreducible] def integerLimit : Nat := 2 ^ integerBits
def integerFits (z : Int) : Bool := decide (z.natAbs < integerLimit)

inductive Val where
  | int (z : Int)
  /-- A (finite) float as its IEEE binary64 bit pattern, below 2^64 (`Erlang.F64`). -/
  | float (bits : Nat)
  | atom (name : String)
  | tuple (items : List Val)
  | nil
  | cons (head tail : Val)
  /-- A local fun `fun Name/Arity` of the translated module; `key` is "Name/Arity". -/
  | fn (key : String) (arity : Nat)
  /-- A map: keys (integers and atoms only) strictly increasing in term order, and
  their values, position by position. -/
  | map (keys vals : List Val)
  deriving Repr, Inhabited

/-- Structural equality: loose and exact equality coincide without floats. -/
def Val.beq : Val → Val → Bool
  | .int a, .int b => a == b
  | .float a, .float b => a == b
  | .atom a, .atom b => a == b
  | .tuple a, .tuple b => eqList a b
  | .nil, .nil => true
  | .cons a t, .cons b u => Val.beq a b && Val.beq t u
  | .fn a _, .fn b _ => a == b
  | .map ka va, .map kb vb => eqList ka kb && eqList va vb
  | _, _ => false
where
  eqList : List Val → List Val → Bool
    | [], [] => true
    | a :: as, b :: bs => Val.beq a b && eqList as bs
    | _, _ => false
instance : BEq Val := ⟨Val.beq⟩

/-- number < atom < fun < tuple < map < nil < list (no references, ports, pids). -/
def Val.rank : Val → Nat
  | .int _ => 0 | .float _ => 0 | .atom _ => 1 | .fn _ _ => 2 | .tuple _ => 3 | .map _ _ => 4
  | .nil => 5 | .cons _ _ => 6

/-- Erlang term order restricted to integers, atoms, tuples, lists and maps.
Tuples compare arity before contents; lists compare heads then general tails; maps
compare size, then keys in term order, then values in key order. Floats are never
ordered (the interpreter refuses comparisons of terms containing a float). Two different funs
have an implementation-defined order: the result below (by key) is never used, since
the interpreter refuses ordering comparisons of terms containing a fun (`Val.hasFn`). -/
def Val.compare : Val → Val → Ordering
  | .int a, .int b => Ord.compare a b
  | .float a, .float b => Ord.compare a b
  | .atom a, .atom b => Ord.compare a b
  | .tuple a, .tuple b =>
      match Ord.compare a.length b.length with
      | .eq => cmpList a b
      | o => o
  | .nil, .nil => .eq
  | .cons a t, .cons b u =>
      match Val.compare a b with
      | .eq => Val.compare t u
      | o => o
  | .fn a _, .fn b _ => Ord.compare a b
  | .map ka va, .map kb vb =>
      match Ord.compare ka.length kb.length with
      | .eq =>
          match cmpList ka kb with
          | .eq => cmpList va vb
          | o => o
      | o => o
  | a, b => Ord.compare a.rank b.rank
where
  cmpList : List Val → List Val → Ordering
    | [], [] => .eq
    | a :: as, b :: bs =>
        match Val.compare a b with
        | .eq => cmpList as bs
        | o => o
    | [], _ => .lt
    | _, [] => .gt

/-- Does the term contain a fun? Ordering such terms is implementation-defined. -/
def Val.hasFn : Val → Bool
  | .fn _ _ => true
  | .tuple vs => anyList vs
  | .cons h t => Val.hasFn h || Val.hasFn t
  | .map ks vs => anyList ks || anyList vs
  | _ => false
where
  anyList : List Val → Bool
    | [] => false
    | v :: vs => Val.hasFn v || anyList vs

/-- Does the term contain a float? Comparisons of such terms (numeric equality,
mixed integer/float order, signed zeros) are outside the slice: stuck. -/
def Val.hasFloat : Val → Bool
  | .float _ => true
  | .tuple vs => anyList vs
  | .cons h t => Val.hasFloat h || Val.hasFloat t
  | .map ks vs => anyList ks || anyList vs
  | _ => false
where
  anyList : List Val → Bool
    | [] => false
    | v :: vs => Val.hasFloat v || anyList vs

/-- Map keys of the slice: integers and atoms (their term order is total and simple). -/
def Val.isKey : Val → Bool
  | .int _ | .atom _ => true | _ => false

/-- Insert or replace `k ↦ v` in a sorted key list (later associations win). -/
def mapPut (k v : Val) : List Val → List Val → List Val × List Val
  | [], _ => ([k], [v])
  | k' :: ks, vs =>
      let v' := vs.headD .nil
      let vs' := vs.tail
      match Val.compare k k' with
      | .lt => (k :: k' :: ks, v :: v' :: vs')
      | .eq => (k :: ks, v :: vs')
      | .gt => let (a, b) := mapPut k v ks vs'; (k' :: a, v' :: b)

def mapFind (k : Val) : List Val → List Val → Option Val
  | k' :: ks, v :: vs => if Val.beq k k' then some v else mapFind k ks vs
  | _, _ => none

/-- Erlang integers are two's complement of infinite width. -/
def ldiff (m n : Nat) : Nat := m - (m &&& n)
def land : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m &&& n)
  | .ofNat m, .negSucc n => .ofNat (ldiff m n)
  | .negSucc m, .ofNat n => .ofNat (ldiff n m)
  | .negSucc m, .negSucc n => .negSucc (m ||| n)
def lor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ||| n)
  | .ofNat m, .negSucc n => .negSucc (ldiff n m)
  | .negSucc m, .ofNat n => .negSucc (ldiff m n)
  | .negSucc m, .negSucc n => .negSucc (m &&& n)
def lxor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ^^^ n)
  | .ofNat m, .negSucc n => .negSucc (m ^^^ n)
  | .negSucc m, .ofNat n => .negSucc (m ^^^ n)
  | .negSucc m, .negSucc n => .ofNat (m ^^^ n)

def vals (vs : List Val) : Val := vs.foldr Val.cons .nil
def ints (zs : List Int) : Val := vals (zs.map Val.int)
def boolean (b : Bool) : Val := .atom (if b then "true" else "false")
/-- `is_list` checks the outer constructor, not properness. -/
def Val.isList : Val → Bool
  | .nil | .cons _ _ => true | _ => false

end Erlang
