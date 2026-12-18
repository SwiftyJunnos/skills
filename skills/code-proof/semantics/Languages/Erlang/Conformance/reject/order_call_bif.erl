% expect-reject: evaluation order
-module(order_call_bif).
-export([f/1]).
% Two siblings that are not order-free (case expressions).
f(X) -> {case X of [] -> 0; _ -> 1 end, case X of [_] -> 1; _ -> 0 end}.
