% expect-reject: evaluation order
-module(order_test).
-export([f/1]).
% Two siblings that bind: not admitted (only one may bind).
f(X) -> {begin A = hd(X), A end, begin B = tl(X), B end}.
