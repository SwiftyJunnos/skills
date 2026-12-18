% expect-reject: record syntax (#)
-module(record_undefined).
-export([f/0]).
f() -> #some{x=1}.
