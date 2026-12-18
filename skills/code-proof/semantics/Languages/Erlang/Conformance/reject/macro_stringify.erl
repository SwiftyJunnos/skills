% expect-reject: macro
-module(macro_stringify).
-export([f/0]).
-define(A, 1).
f() -> ??A.
