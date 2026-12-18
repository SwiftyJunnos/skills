% expect-reject: OTP module name
-module(lists).
% lhl-slice: f/1
-export([f/1]).
f(X) -> X.
