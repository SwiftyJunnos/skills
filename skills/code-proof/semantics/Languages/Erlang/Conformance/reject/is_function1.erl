% expect-reject: BIF is_function/1
-module(is_function1).
-export([f/1]).
f(F) -> is_function(F).
