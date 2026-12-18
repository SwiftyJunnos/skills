% expect-reject: attribute ifdef
-ifdef(X).
-module(conditional).
-endif.
-export([f/0]).
f() -> 1.
