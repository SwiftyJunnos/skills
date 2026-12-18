% expect-reject: attribute record
-module(record_test).
-record(r,{x}).
-export([f/0]).
f() -> #r{x=1}.
