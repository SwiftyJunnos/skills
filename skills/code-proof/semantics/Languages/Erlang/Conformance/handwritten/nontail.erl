-module(nontail).
-export([count/1, build/2, ev/1]).
% Non-tail recursion (frames nest; depth bounded by the input here).
% lhl-case: count [0]
% lhl-case: count [500]
% lhl-case: build [5,7]
% lhl-case: build [0,7]
% lhl-case: ev [11]
% lhl-case: ev [-1]
count(0) -> 0;
count(N) -> 1 + count(N - 1).
build(0, _) -> [];
build(N, X) -> [X * N | build(N - 1, X)].
% Mutual non-tail recursion; the guard fails at -1 (function_clause from the innermost).
ev(0) -> 0;
ev(N) when N > 0 -> 1 + od(N - 1).
od(N) -> 1 + ev(N).
