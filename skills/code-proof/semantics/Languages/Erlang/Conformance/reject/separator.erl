% expect-reject: integer literal spelling/range
-module(separator).
-export([f/0]).
f() -> 1_000.
