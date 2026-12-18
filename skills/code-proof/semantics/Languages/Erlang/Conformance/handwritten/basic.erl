-module(basic).
-export([identity/1, add/2]).
% lhl-case: identity [1]
% lhl-case: identity [{"t":[1,{"a":"hi"}]}]
% lhl-case: add [7,-2]
identity(X) -> X.
add(A,B) -> A+B.
