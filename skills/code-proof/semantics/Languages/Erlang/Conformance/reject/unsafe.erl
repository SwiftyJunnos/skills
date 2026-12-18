% expect-reject: compile error/warning
-module(unsafe).
-export([f/1]).
f(X) -> case X of 1 -> A=2; _ -> ok end, A.
