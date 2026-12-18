% expect-reject: attribute record
-module(slice_attr).
% lhl-slice: f/1
-export([f/1]).
-record(r, {a}).
f(X) -> X.
