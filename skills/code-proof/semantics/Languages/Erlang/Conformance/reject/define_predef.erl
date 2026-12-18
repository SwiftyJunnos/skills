% expect-reject: attribute define: predefined macro
-module(define_predef).
-export([f/0]).
-define(MODULE_STRING, 1).
f() -> 1.
