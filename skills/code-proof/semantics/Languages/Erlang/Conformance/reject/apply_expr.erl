% expect-reject: dynamic call
-module(apply_expr).
-export([f/1]).
f(X) -> (g(X))(X).
g(_) -> fun f/1.
