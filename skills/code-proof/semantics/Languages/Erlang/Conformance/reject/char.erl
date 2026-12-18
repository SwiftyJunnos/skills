% expect-reject: char literal
-module(char_test).
-export([f/0]).
f() -> $a.
