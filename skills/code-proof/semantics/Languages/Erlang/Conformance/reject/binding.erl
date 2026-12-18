% expect-reject: evaluation order
-module(binding).
-export([f/1]).
f(X) -> {A = X,A = X}.
