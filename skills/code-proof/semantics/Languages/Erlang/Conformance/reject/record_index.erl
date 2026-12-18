% expect-reject: record syntax (#)
-module(record_index).
-export([f/0]).
f() -> #r.x.
