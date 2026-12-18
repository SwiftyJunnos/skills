% expect-reject: slice entry g/1
-module(slice_entry).
% lhl-slice: g/1
-export([f/1]).
f(X) -> X.
