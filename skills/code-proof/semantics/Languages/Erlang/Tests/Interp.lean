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

public import Erlang.Semantics.Interp
meta import Erlang.Semantics.Interp

@[expose] public section

namespace ErlangTests
open Erlang

def same : Except Abrupt Val → Except Abrupt Val → Bool
  | .ok a, .ok b => a == b
  | .error (.exc c a), .error (.exc d b) => c == d && a == b
  | .error .outOfFuel, .error .outOfFuel => true
  | _, _ => false

def identity : Program := {funcs := [{name := "f/1",exported := true,clauses := [
  .mk [.var 0] [] [.var 0]]}]}
example : same (run identity 50 100 "f/1" [ints [0,1]]) (.ok (ints [0,1])) = true := by
  decide +kernel

example : integerFits (2^4194240 - 1) = true := by decide +kernel
example : integerFits (-(2^4194240)) = false := by decide +kernel

def ev (e : Expr) := (eval {funcs := []} 100 e).run.run' {locals := [],steps := 10000}
def i (x : Int) : Expr := .lit (.int x)
example : same (ev (.bin .div (i (-7)) (i 2))) (.ok (.int (-3))) = true := by decide +kernel
#guard same (ev (.bin .rem (i (-7)) (i 2))) (.ok (.int (-1)))
#guard same (ev (.andalso (i 1) (i 2))) (.error (.exc "error" (.tuple [.atom "badarg",.int 1])))
#guard same ((evalBif {funcs := []} "lists:reverse/1" [ints [1,2,3]]).run.run' {locals := [],steps := 100}) (.ok (ints [3,2,1]))
#guard same ((evalBif {funcs := []} "lists:sublist/2" [.cons (.int 1) (.int 2),.int 1]).run.run' {locals := [],steps := 100}) (.ok (ints [1]))
#guard same ((evalBif {funcs := []} "lists:nthtail/2" [.int 1,.cons (.int 1) (.int 2)]).run.run' {locals := [],steps := 100}) (.ok (.int 2))
#guard Val.compare (.tuple [.int 99]) (.tuple [.int 0,.int 0]) == .lt
#guard Val.compare (.cons (.int 1) (.int 2)) (.cons (.int 1) (.atom "a")) == .lt

-- Bitwise operators, two's complement (kernel-evaluated).
example : same (ev (.bin .band (i (-12)) (i 10))) (.ok (.int 0)) = true := by decide +kernel
example : same (ev (.bin .bor (i (-12)) (i 10))) (.ok (.int (-2))) = true := by decide +kernel
example : same (ev (.bin .bxor (i (-12)) (i (-10)))) (.ok (.int 2)) = true := by decide +kernel
example : same (ev (.bin .bsr (i (-5)) (i 1))) (.ok (.int (-3))) = true := by decide +kernel
example : same (ev (.bin .bsl (i 1) (i (2^70)))) (.error (.exc "error" (.atom "system_limit"))) = true := by
  decide +kernel
#guard same (ev (.un .bnot (i 5))) (.ok (.int (-6)))
-- Floats: 1/3 and the exact quotient (2^64-1)/2^64 rounding to 1.0.
example : same (ev (.bin .fdiv (i 1) (i 3))) (.ok (.float 0x3FD5555555555555)) = true := by decide +kernel
example : same (ev (.bin .fdiv (i (2^64-1)) (i (2^64)))) (.ok (.float 0x3FF0000000000000)) = true := by
  decide +kernel
#guard same (ev (.bin .fdiv (i 1) (i 0))) (.error (.exc "error" (.atom "badarith")))
-- Maps and funs.
def mp : Expr := .mapNew [.lit (.atom "b"), .lit (.int 1), .lit (.atom "b")] [i 2, i 3, i 4]
#guard same (ev mp) (.ok (.map [.int 1, .atom "b"] [.int 3, .int 4]))
#guard same (ev (.bif "maps:get/3" [.lit (.atom "z"), mp, i 0])) (.ok (.int 0))
#guard same (ev (.bif "maps:get/2" [.lit (.atom "z"), mp])) (.error (.exc "error" (.tuple [.atom "badkey", .atom "z"])))
#guard same (run {funcs := [{name := "f/1", exported := true, clauses := [
  .mk [.var 0] [] [.apply (.funref "g/1" 1) [.var 0]]]},
  {name := "g/1", exported := false, clauses := [.mk [.var 0] [] [.bin .add (.var 0) (i 1)]]}]}
  50 1000 "f/1" [.int 41]) (.ok (.int 42))
#guard same (ev (.apply (i 3) [i 1])) (.error (.exc "error" (.tuple [.atom "badfun", .int 3])))

-- binary64 rounding (Erlang.F64).
open Erlang.F64 in
#guard ofInt 1 == some 0x3FF0000000000000
open Erlang.F64 in
#guard ofInt (2 ^ 64 - 1) == some 0x43F0000000000000
open Erlang.F64 in
#guard ofInt (2 ^ 53 + 1) == some 0x4340000000000000
open Erlang.F64 in
#guard ofInt (2 ^ 53 + 3) == some 0x4340000000000002
open Erlang.F64 in
#guard ofInt (-3) == some 0xC008000000000000
open Erlang.F64 in
#guard ofInt (2 ^ 1024) == none
open Erlang.F64 in
#guard ofInt (2 ^ 1024 - 2 ^ 970) == none
open Erlang.F64 in
#guard ofInt (2 ^ 1024 - 2 ^ 971) == some 0x7FEFFFFFFFFFFFFF
open Erlang.F64 in
#guard div 0x3FF0000000000000 0x4008000000000000 == some 0x3FD5555555555555
open Erlang.F64 in
#guard mul 0x0000000000000001 0x3FE0000000000000 == some 0
open Erlang.F64 in
#guard mul 0x0000000000000003 0x3FE0000000000000 == some 2
open Erlang.F64 in
#guard trunc 0xC00C000000000000 == some (-3)
open Erlang.F64 in
#guard add 0x3FF0000000000000 0xBFF0000000000000 == some 0

-- try/catch, comprehensions, and the library entries of the gb_trees/gb_sets/queue slice.
def thr (v : Expr) : Expr := .bif "throw/1" [v]
-- try throw(x) of _ -> no catch throw:x -> yes end
#guard same (ev (.tryOf [thr (.lit (.atom "x"))] [.mk [.wild] [] [.lit (.atom "no")]]
  [.mk [.lit (.atom "throw"), .lit (.atom "x")] [] [.lit (.atom "yes")]])) (.ok (.atom "yes"))
-- an unmatched catch clause re-raises the same exception
#guard same (ev (.tryOf [thr (.lit (.atom "y"))] [] [.mk [.lit (.atom "throw"), .lit (.atom "x")] [] [i 1]]))
  (.error (.exc "throw" (.atom "y")))
-- try 1 of 2 -> ... : try_clause
#guard same (ev (.tryOf [i 1] [.mk [.lit (.int 2)] [] [i 0]] [])) (.error (.exc "error" (.tuple [.atom "try_clause", .int 1])))
-- [X || X <- [1,2,3]] and bad_generator
#guard same (ev (.lc (.var 0) (.var 0) (.lit (ints [1,2,3])) [])) (.ok (ints [1,2,3]))
#guard same (ev (.lc (.var 0) (.var 0) (.lit (.cons (.int 1) (.atom "foo"))) [])) (.error (.exc "error" (.tuple [.atom "bad_generator", .atom "foo"])))
#guard same (ev (.lc (.var 0) (.var 0) (.lit (ints [1])) [.lit (.int 7)])) (.error (.exc "error" (.tuple [.atom "bad_filter", .int 7])))
def bifR (k : String) (vs : List Val) := (evalBif {funcs := []} k vs).run.run' {locals := [], steps := 1000}
#guard same (bifR "lists:usort/1" [ints [3,1,2,1,3]]) (.ok (ints [1,2,3]))
#guard same (bifR "lists:ukeysort/2" [.int 1, vals [.tuple [.int 2, .atom "a"], .tuple [.int 1, .atom "b"], .tuple [.int 2, .atom "c"]]])
  (.ok (vals [.tuple [.int 1, .atom "b"], .tuple [.int 2, .atom "a"]]))
#guard same (bifR "lists:reverse/2" [ints [1,2], .atom "t"]) (.ok (.cons (.int 2) (.cons (.int 1) (.atom "t"))))
#guard same (bifR "lists:member/2" [.int 1, .cons (.int 2) (.int 3)]) (.error (.exc "error" (.atom "badarg")))
#guard same (bifR "is_function/2" [.atom "x", .atom "a"]) (.error (.exc "error" (.atom "badarg")))
#guard same (bifR "round/1" [.float 0xC004000000000000]) (.ok (.int (-3)))

end ErlangTests
