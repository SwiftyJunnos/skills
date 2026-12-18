% expect-reject: remote call lists:usort
-module(usort2).
-export([f/1]).
f(L) -> lists:usort(fun(A, B) -> A =< B end, L).
