% expect-reject: catch stack trace variable
-module(try_stack).
-export([f/1]).
f(X) -> try length(X) catch _:_:S -> S end.
