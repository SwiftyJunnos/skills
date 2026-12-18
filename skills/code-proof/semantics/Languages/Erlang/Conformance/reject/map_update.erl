% expect-reject: map update
-module(map_update).
-export([f/1]).
f(M) -> M#{x=>1}.
