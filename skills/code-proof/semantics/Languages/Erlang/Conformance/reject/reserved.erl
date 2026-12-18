% expect-reject: reserved name
-module(reserved).
-export([lhl_run/0]).
lhl_run() -> 1.
