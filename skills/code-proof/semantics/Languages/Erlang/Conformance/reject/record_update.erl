% expect-reject: record syntax (#)
-module(record_update).
-export([f/1]).
f(X) -> X#r{x=1}.
