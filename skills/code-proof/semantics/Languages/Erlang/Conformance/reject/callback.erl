% expect-reject: attribute callback
-module(callback).
-export([f/0]).
-callback g() -> ok.
f() -> 1.
