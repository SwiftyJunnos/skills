% expect-reject: attribute include
-include("hidden.hrl").
-module(include).
-export([f/0]).
f() -> 1.
