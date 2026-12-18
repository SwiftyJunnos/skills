% expect-reject: comprehension with several generators
-module(comprehension).
-export([f/2]).
f(X, Y) -> [{A, B} || A <- X, B <- Y].
