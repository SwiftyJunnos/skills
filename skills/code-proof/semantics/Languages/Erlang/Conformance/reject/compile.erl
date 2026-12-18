% expect-reject: attribute compile
-module(compile_test).
-compile({parse_transform,lhl_bad}).
-export([f/0]).
f() -> 1.
