% expect-reject: record syntax (#)
-module(record_defined).
-export([f/0]).
f() -> #r{x=1}.
-record(r,{x}).
