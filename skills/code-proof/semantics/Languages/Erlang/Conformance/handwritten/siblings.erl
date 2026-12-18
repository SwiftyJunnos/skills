-module(siblings).
-export([divrem/2, nest/2, calls/2, restore/2, pair/2]).
% Several fallible binding-free siblings (arithmetic and local calls): every order
% gives the same exception, so each case has one outcome.
% lhl-case: divrem [7,2]
% lhl-case: divrem [-7,2]
% lhl-case: divrem [7,0]
% lhl-case: divrem [{"a":"x"},0]
% lhl-case: nest [10,3]
% lhl-case: nest [10,0]
% lhl-case: calls [6,3]
% lhl-case: calls [6,0]
% lhl-case: restore [0,{"a":"a"}]
% lhl-case: restore [1,2]
% lhl-case: pair [3,4]
% lhl-case: pair [{"a":"x"},{"a":"y"}]
divrem(X, Y) -> {X div Y, X rem Y}.
nest(X, Y) -> (X div Y) * (X rem Y) + (Y - X div Y).
calls(X, Y) -> h(X, Y) + h(Y, X) * h(X, Y).
h(A, B) -> A div B.
% A raising callee leaves its own locals; the caller's are restored for Y + 1.
restore(X, Y) -> {k(X), Y + 1}.
k(A) -> 1 div A.
pair(X, Y) -> [X + 1 | Y + 1].
