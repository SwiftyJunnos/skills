% expect-reject: compile error/warning
-module(warning_test).
-export([f/1]).
f(X) -> 1.
