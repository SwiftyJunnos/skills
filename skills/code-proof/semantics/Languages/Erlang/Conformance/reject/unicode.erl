% expect-reject: atom spelling
-module(unicode).
-export([f/0]).
f() -> café.
