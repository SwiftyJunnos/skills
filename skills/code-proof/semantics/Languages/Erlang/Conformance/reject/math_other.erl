% expect-reject: remote call math:sqrt
-module(math_other).
-export([f/1]).
f(X) -> math:sqrt(X).
