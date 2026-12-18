% expect-reject: string literal
-module(define_string).
-export([f/0]).
-define(S, "x").
f() -> ?S.
