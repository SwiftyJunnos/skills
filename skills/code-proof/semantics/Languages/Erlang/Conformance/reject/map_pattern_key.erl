% expect-reject: map pattern key
-module(map_pattern_key).
-export([f/1]).
f(#{{a} := V}) -> V.
