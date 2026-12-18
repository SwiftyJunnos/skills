% expect-reject: evaluation order
-module(order_prebound).
-export([f/1]).
% A is bound before the tuple: order-free in fact, but the frontend conservatively
% refuses a sibling naming a variable that the binding sibling matches.
f(X) -> A = 1, {begin A = hd(X), A end, A + 1}.
