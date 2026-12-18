% expect-reject: attribute define: redefinition
-module(define_redef).
-export([f/0]).
-define(S, 1).
-define(S, 2).
f() -> ?S.
