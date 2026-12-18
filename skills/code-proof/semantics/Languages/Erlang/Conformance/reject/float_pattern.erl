% expect-reject: pattern float
-module(float_pattern).
-export([f/1]).
f(1.5) -> a.
