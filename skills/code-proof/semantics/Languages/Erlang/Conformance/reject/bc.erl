% expect-reject: comprehension shape (one generator first)
-module(bc).
-export([f/1]).
f(L) -> [X || X <- L] ++ [Y || <<Y>> <= L].
