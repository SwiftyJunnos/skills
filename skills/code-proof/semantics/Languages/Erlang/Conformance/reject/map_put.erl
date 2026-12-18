% expect-reject: remote call maps:put
-module(map_put).
-export([f/1]).
f(M) -> maps:put(a, 1, M).
