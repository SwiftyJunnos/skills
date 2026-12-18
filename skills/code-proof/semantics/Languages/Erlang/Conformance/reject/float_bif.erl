% expect-reject: BIF float/1
-module(float_bif).
-export([f/1]).
f(X) -> float(X).
