% expect-reject: BIF spawn/3
-module(spawn_test).
-export([f/1]).
f(X) -> spawn(erlang,abs,[X]).
