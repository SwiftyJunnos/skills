% expect-reject: comprehension filter (only a fun application or a local call)
-module(lc_bif_filter).
-export([f/1]).
f(L) -> [X || X <- L, is_atom(X)].
