% expect-reject: remote call io:format
-module(unknown_call).
-export([f/1]).
f(X) -> io:format(X).
