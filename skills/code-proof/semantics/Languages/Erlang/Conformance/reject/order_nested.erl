% expect-reject: evaluation order
-module(order_nested).
-export([f/1]).
% The same in call arguments.
f(X) -> g(case X of [] -> 0; _ -> 1 end, case X of [_] -> 1; _ -> 0 end).
g(A, B) -> A + B.
