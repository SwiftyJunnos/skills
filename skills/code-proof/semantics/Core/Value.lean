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

public import Core.Int

/-!
# Types and values of the C++ slice

No heap and no pointers: every value is a tree. `bytes` is `std::string` as a
byte sequence, never Lean's `String` (A5). Records are positional, fields in
declaration order (A6, A12). An unordered map is a list of entries with distinct
keys whose order is not observable: iteration picks a permutation (A11).
-/

@[expose] public section

namespace Cxx

inductive Ty where
  | void
  | bool
  | int (k : IntKind)
  | bytes
  | record (name : String)
  | seq (t : Ty)
  | opt (t : Ty)
  | omap (k v : Ty)
  | umap (k v : Ty)
  | uset (k : Ty)
  | f64
  deriving Repr, DecidableEq, Inhabited

inductive Val where
  | unit
  | bool (b : Bool)
  | int (k : IntKind) (z : Int)
  | bytes (bs : List UInt8)
  | record (name : String) (fields : List Val)
  | seq (t : Ty) (vs : List Val)
  | opt (t : Ty) (v : Option Val)
  /-- `std::map`: entries sorted by key, keys distinct. -/
  | omap (k v : Ty) (es : List (Val × Val))
  /-- `F14FastMap`: keys distinct; the list order is not observable. -/
  | umap (k v : Ty) (es : List (Val × Val))
  /-- `std::unordered_set`: elements distinct; the list order is not observable. -/
  | uset (k : Ty) (es : List Val)
  /-- An `optional` Thrift field: its isset bit and its stored value of type
  `t`. The stored value exists even when unset (`value_unchecked()` reads it;
  `reset()` restores the default), so this is not an `opt`. -/
  | tfield (t : Ty) (set : Bool) (v : Val)
  /-- An IEEE binary64 value, as its bit pattern. Its arithmetic and its
  comparisons are library models over FloatLib (`CLib.F64`); `beq` below
  compares bits, which is structural identity, not IEEE `==`. -/
  | f64 (bits : UInt64)
  deriving Repr, Inhabited

namespace Val

mutual
/-- Structural equality. For `umap` and `uset` this compares entry lists in
order, so compare canonical forms when the order is not observable. -/
def beq : Val → Val → Bool
  | .unit, .unit => true
  | .bool a, .bool b => a == b
  | .int k a, .int k' b => k == k' && a == b
  | .bytes a, .bytes b => a == b
  | .record n as, .record n' bs => n == n' && beqList as bs
  | .seq t as, .seq t' bs => t == t' && beqList as bs
  | .opt t a, .opt t' b => t == t' && beqOpt a b
  | .omap k v as, .omap k' v' bs => k == k' && v == v' && beqPairs as bs
  | .umap k v as, .umap k' v' bs => k == k' && v == v' && beqPairs as bs
  | .uset k as, .uset k' bs => k == k' && beqList as bs
  -- `optional_field_ref::operator==`: the stored value of an unset field is
  -- not compared.
  | .tfield t a v, .tfield t' b w => t == t' && a == b && (!a || beq v w)
  | .f64 a, .f64 b => a == b
  | _, _ => false
def beqList : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => beq a b && beqList as bs
  | _, _ => false
def beqOpt : Option Val → Option Val → Bool
  | none, none => true
  | some a, some b => beq a b
  | _, _ => false
def beqPairs : List (Val × Val) → List (Val × Val) → Bool
  | [], [] => true
  | (k, v) :: as, (k', v') :: bs => beq k k' && beq v v' && beqPairs as bs
  | _, _ => false
end

instance : BEq Val := ⟨beq⟩

/-- Three-way comparison, where C++ defines one for the type: integers of one
kind, `bool`, `bytes` (lexicographic over unsigned bytes, A5), records
(lexicographic over fields in declaration order: Thrift's generated `<=>` and
C++20's defaulted `<=>`, A12), sequences of the same element type
(lexicographic, as `std::vector`'s `operator<`), and `optional` (empty is
least). `none` when the operands are not comparable in the slice. -/
def cmp : Val → Val → Option Ordering
  | .int k a, .int k' b => if k = k' then some (compare a b) else none
  | .bool a, .bool b => some (compare a.toNat b.toNat)
  | .bytes a, .bytes b => some (cmpBytes a b)
  | .record n as, .record n' bs => if n = n' then cmpList as bs else none
  | .opt _ none, .opt _ none => some .eq
  | .opt _ none, .opt _ (some _) => some .lt
  | .opt _ (some _), .opt _ none => some .gt
  | .opt _ (some a), .opt _ (some b) => cmp a b
  -- `optional_field_ref::operator<=>`: unset is least, stored values of unset
  -- fields are not compared.
  | .tfield _ false _, .tfield _ false _ => some .eq
  | .tfield _ false _, .tfield _ true _ => some .lt
  | .tfield _ true _, .tfield _ false _ => some .gt
  | .tfield _ true a, .tfield _ true b => cmp a b
  | .seq t as, .seq t' bs => if t = t' then cmpSeq as bs else none
  | _, _ => none
where
  cmpBytes : List UInt8 → List UInt8 → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | a :: as, b :: bs => match compare a.toNat b.toNat with
      | .eq => cmpBytes as bs
      | o => o
  cmpList : List Val → List Val → Option Ordering
    | [], [] => some .eq
    | a :: as, b :: bs => match cmp a b with
      | some .eq => cmpList as bs
      | o => o
    | _, _ => none
  /-- Lexicographic comparison of sequences, as `std::vector`'s `operator<`:
  like `cmpBytes`, but an incomparable element pair propagates `none`. -/
  cmpSeq : List Val → List Val → Option Ordering
    | [], [] => some .eq
    | [], _ :: _ => some .lt
    | _ :: _, [] => some .gt
    | a :: as, b :: bs => match cmp a b with
      | some .eq => cmpSeq as bs
      | o => o

end Val

end Cxx
