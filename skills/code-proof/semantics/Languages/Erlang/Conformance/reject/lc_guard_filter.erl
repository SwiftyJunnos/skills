% expect-reject: comprehension filter (only a fun application or a local call)
-module(lc_guard_filter).
-export([f/1]).
f(L) -> [X || X <- L, X > 1].
