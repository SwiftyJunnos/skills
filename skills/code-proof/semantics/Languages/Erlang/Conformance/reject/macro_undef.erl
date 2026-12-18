% expect-reject: macro
-module(macro_undef).
-export([f/0]).
-define(A, 1).
f() -> ?B.
