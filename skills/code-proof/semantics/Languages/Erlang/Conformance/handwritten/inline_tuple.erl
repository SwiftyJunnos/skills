-module(inline_tuple).
-export([f/1, g/2]).
% -compile({inline, [{F,A}]}) and -compile({no_auto_import, [F/A]}): a local max/2
% shadows the auto-imported BIF.
-compile({inline, [{dbl, 1}, {sq, 1}]}).
-compile({no_auto_import, [max/2]}).
% lhl-case: f [3]
% lhl-case: g [1,2]
% lhl-case: g [5,2]
dbl(X) -> 2 * X.
sq(X) -> X * X.
f(X) -> dbl(sq(X)).
max(A, B) -> {mine, A, B}.
g(A, B) -> max(A, B).
