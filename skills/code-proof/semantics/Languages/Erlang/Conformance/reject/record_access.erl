% expect-reject: record syntax (#)
-module(record_access).
-export([f/1]).
f(X) -> X#r.x.
