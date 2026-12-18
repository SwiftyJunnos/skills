% expect-reject: comprehension head (only failure-free terms)
-module(lc_head).
-export([f/1]).
f(L) -> [g(X) || X <- L].
g(X) -> X + 1.
