% expect-reject: fun expression (only local fun F/A)
-module(fun_remote).
-export([f/0]).
f() -> fun lists:reverse/1.
