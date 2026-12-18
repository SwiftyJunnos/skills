% expect-reject: node receive
-module(receive_test).
-export([f/0]).
f() -> receive X -> X end.
