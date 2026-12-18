% expect-reject: BIF float/1
-module(conversion).
-export([f/1]).
f(X) -> float(X).
