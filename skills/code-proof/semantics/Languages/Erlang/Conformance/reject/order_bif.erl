% expect-reject: evaluation order
-module(order_bif).
-export([f/1]).
% The binding sibling binds A, which the other sibling names.
f(X) -> {begin A = hd(X), A end, A = 3}.
