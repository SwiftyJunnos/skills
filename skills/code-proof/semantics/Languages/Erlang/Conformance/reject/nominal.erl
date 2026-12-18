% expect-reject: attribute nominal
-module(nominal).
-export([f/0]).
-nominal n() :: integer().
f() -> 1.
