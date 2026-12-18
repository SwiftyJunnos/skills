% expect-reject: macro stringify
-module(macro_str).
-export([f/1]).
-define(S(X), ??X).
f(X) -> ?S(X).
