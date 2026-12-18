% expect-reject: macro
-module(macro).
-export([f/0]).
f() -> ?FILE.
