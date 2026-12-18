% expect-reject: string literal
-module(slice_raw).
% lhl-slice: f/1
-export([f/1, g/0]).
f(X) -> h(X).
h(X) -> {X, "s"}.
g() -> 1.
