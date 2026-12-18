-module(bounds).
-export([g/3, b/3, q/3]).
% OTP 29 is_integer/3: true iff Term is an integer within [LB, UB]; badarg if a bound
% is not an integer (a failed guard in a guard).
% lhl-case: g [5,0,9]
% lhl-case: g [0,0,9]
% lhl-case: g [9,0,9]
% lhl-case: g [10,0,9]
% lhl-case: g [-1,0,9]
% lhl-case: g [5,9,0]
% lhl-case: g [{"a":"x"},0,9]
% lhl-case: g [5,{"a":"x"},9]
% lhl-case: g [-18446744073709551617,-18446744073709551617,18446744073709551616]
% lhl-case: b [5,0,9]
% lhl-case: b [{"a":"x"},0,9]
% lhl-case: b [5,{"a":"x"},9]
% lhl-case: b [5,0,{"t":[]}]
% lhl-case: b [{"a":"x"},{"a":"y"},9]
% lhl-case: b [10,9,0]
% lhl-case: q [5,0,9]
% lhl-case: q [5,0,[]]
g(X, L, U) when is_integer(X, L, U) -> in;
g(_, _, _) -> out.
b(X, L, U) -> is_integer(X, L, U).
q(X, L, U) -> erlang:is_integer(X, L, U).
