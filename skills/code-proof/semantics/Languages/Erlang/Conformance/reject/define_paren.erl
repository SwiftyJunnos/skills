% expect-reject: attribute define: unbalanced parentheses
-module(define_paren).
-export([f/0]).
-define(S, (1 + 2).
f() -> 1.
