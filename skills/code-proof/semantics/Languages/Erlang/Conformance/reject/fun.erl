% expect-reject: fun expression (only local fun F/A)
-module(fun_test).
-export([f/0]).
f() -> fun(X) -> X end.
