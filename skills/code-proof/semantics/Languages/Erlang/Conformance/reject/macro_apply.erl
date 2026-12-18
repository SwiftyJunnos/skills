% expect-reject: invalid_call
-module(macro_apply).
-export([f/0]).
-define(A, 1).
f() -> ?A(2).
