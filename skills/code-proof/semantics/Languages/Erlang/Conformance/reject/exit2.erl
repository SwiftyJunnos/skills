% expect-reject: BIF exit/2
-module(exit2).
-export([f/2]).
f(A,B) -> exit(A,B).
