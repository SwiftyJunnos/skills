% expect-reject: try ... after
-module(try_test).
-export([f/1]).
f(X) -> try X after ok end.
