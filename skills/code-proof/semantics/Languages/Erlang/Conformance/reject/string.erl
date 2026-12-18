% expect-reject: string literal
-module(string_test).
-export([f/0]).
f() -> "abc".
