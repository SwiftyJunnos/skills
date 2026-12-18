% expect-reject: OTP module name
-module(lists).
-export([f/0]).
f() -> 1.
