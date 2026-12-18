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

public import CSharp.Semantics.Interp
meta import CSharp.Semantics.Interp

/-! Unit tests of the C# slice's interpreter, each against what the pinned .NET
(SDK 10.0.401, runtime 10.0.12, unchecked) gives (`Languages/CSharp/oracle.toml`;
measured with the pinned toolchain). -/

@[expose] public section

namespace CSharpTests.Interp
open CSharp

def P0 : Program := { funcs := [] }
def ev (e : Expr) : Except Abrupt Val := (eval P0 100 e).run.run' {}

def i (z : Int) : Expr := .const (.int z)
def lit (zs : List Int) : Expr := .newList (zs.map i)
def nul : Expr := .const .null

instance : BEq (Except Abrupt Val) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

-- long wraps: long.MaxValue + 1 == long.MinValue; -long.MinValue == long.MinValue
#guard ev (.bin .i64 .add (i Width.i64.max) (i 1)) == .ok (.int Width.i64.min)
#guard ev (.neg .i64 (i Width.i64.min)) == .ok (.int Width.i64.min)
#guard ev (.bin .i64 .mul (i Width.i64.min) (i (-1))) == .ok (.int Width.i64.min)
-- int wraps at 32 bits: int.MaxValue * 2 == -2; -int.MinValue == int.MinValue
#guard ev (.bin .i32 .mul (i Width.i32.max) (i 2)) == .ok (.int (-2))
#guard ev (.neg .i32 (i Width.i32.min)) == .ok (.int Width.i32.min)
-- (int)(2^32 + 5) == 5; (int)(-2^31 - 1) == int.MaxValue (unchecked narrowing)
#guard ev (.conv false true (i (2 ^ 32 + 5))) == .ok (.int 5)
#guard ev (.conv false true (i (-(2 ^ 31) - 1))) == .ok (.int Width.i32.max)
-- lifted operators: null + 1 == null; null < 1 == false; null == null; null != 5
#guard ev (.lifted .i64 .add nul (i 1)) == .ok .null
#guard ev (.lifted .i64 .lt nul (i 1)) == .ok (.bool false)
#guard ev (.lifted .i64 .ge nul (i 1)) == .ok (.bool false)
#guard ev (.lifted .i64 .eq nul nul) == .ok (.bool true)
#guard ev (.lifted .i64 .ne nul (i 5)) == .ok (.bool true)
-- null.Value throws InvalidOperationException; null ?? 7 == 7
#guard ev (.conv true false nul) == .error (.exc "InvalidOperationException")
#guard ev (.coalesce nul (i 7)) == .ok (.int 7)
-- the indexer: [1,2,3][3] and [-1] throw ArgumentOutOfRangeException
#guard ev (.index (lit [1, 2, 3]) (i 3)) == .error (.exc "ArgumentOutOfRangeException")
#guard ev (.index (lit [1, 2, 3]) (i (-1))) == .error (.exc "ArgumentOutOfRangeException")
-- GetRange: a negative index or count: ArgumentOutOfRangeException; past the end:
-- ArgumentException; (3, 0) on three elements is empty
#guard ev (.getRange (lit [1, 2, 3]) (i (-1)) (i 1)) == .error (.exc "ArgumentOutOfRangeException")
#guard ev (.getRange (lit [1, 2, 3]) (i 0) (i (-1))) == .error (.exc "ArgumentOutOfRangeException")
#guard ev (.getRange (lit [1, 2, 3]) (i 2) (i 2)) == .error (.exc "ArgumentException")
#guard ev (.count (.getRange (lit [1, 2, 3]) (i 3) (i 0))) == .ok (.int 0)
-- Math.Min, && and || short-circuit (the right operand would throw)
#guard ev (.minMax true (i 3) (i (-2))) == .ok (.int (-2))
#guard ev (.and (.const (.bool false)) (.bin .i64 .eq (.index (lit []) (i 0)) (i 0))) == .ok (.bool false)
#guard ev (.or (.const (.bool true)) (.bin .i64 .eq (.index (lit []) (i 0)) (i 0))) == .ok (.bool true)
-- two new lists with equal elements are different references
#guard ev (.refEq true (lit [1]) (lit [1])) == .ok (.bool false)

/-- `static (List<long>, long) F(List<long> xs) { var a = xs; var c = xs.GetRange(0, 1);
a.Add(9); a.AddRange(a); c[0] = 5; return (xs, c[0] + xs.Count); }`, slots xs 0, a 1, c 2:
an alias sees the writes, the GetRange copy does not; self-AddRange doubles. -/
def aliasProg : Program := { funcs := [{
  name := "F", params := [(0, .list)], body := .block [
    .assign 1 (.var 0),
    .assign 2 (.getRange (.var 0) (i 0) (i 1)),
    .expr (.add (.var 1) (i 9)),
    .expr (.addRange (.var 1) (.var 1)),
    .expr (.setIndex (.var 2) (i 0) (i 5)),
    .ret (some (.tuple [.var 0, .bin .i64 .add (.index (.var 2) (i 0)) (.count (.var 0))]))] }] }

def isOk (r : Except Abrupt (Option Out)) (v : Out) : Bool :=
  match r with
  | .ok (some w) => w == v
  | _ => false

#guard isOk (run aliasProg 100 "F" [.list [1, 2]]) (.tuple [.list [1, 2, 9, 1, 2, 9], .int 11])
-- The kernel runs the interpreter (refutation by computation).
example : isOk (run aliasProg 100 "F" [.list [1, 2]]) (.tuple [.list [1, 2, 9, 1, 2, 9], .int 11]) = true := by
  decide +kernel

/-- `static long S(List<long> xs) { long t = 0; for (int k = 0; k < xs.Count; k++) t += xs[k];
return t; }`, slots xs 0, t 1, k 2. -/
def sumProg : Program := { funcs := [{
  name := "S", params := [(0, .list)], body := .block [
    .assign 1 (i 0),
    .assign 2 (i 0),
    .loop (some (.bin .i32 .lt (.var 2) (.count (.var 0))))
      (.assign 2 (.bin .i32 .add (.var 2) (i 1)))
      (.assign 1 (.bin .i64 .add (.var 1) (.index (.var 0) (.var 2)))),
    .ret (some (.var 1))] }] }

-- long.MaxValue + 1 wraps inside the loop, by kernel evaluation.
example : isOk (run sumProg 200 "S" [.list [Width.i64.max, 1]]) (.int Width.i64.min) = true := by
  decide +kernel
-- Arguments outside the parameter types are refused, never run.
#guard match run sumProg 200 "S" [.int 1] with
  | .error (.stuck _) => true
  | _ => false

end CSharpTests.Interp
