-module(attributes).
-moduledoc """
Non-semantic attributes: accepted and ignored.
""".
-export([f/1, g/2]).
-export_type([t/0, o/0]).
-deprecated([{g,2,"use f/1"}]).
-type t() :: integer() | {t(), t()}.
-opaque o() :: {o, integer()}.
-type r() :: 1..10.
% lhl-case: f [5]
% lhl-case: f [{"t":[1,2]}]
% lhl-case: f [{"t":[1,{"a":"x"}]}]
% lhl-case: f [{"a":"x"}]
% lhl-case: g [1,2]
% lhl-case: g [1,{"a":"b"}]
-doc "Doubles integers, sums pairs of integers.".
-doc(#{since => <<"OTP 29.0">>}).
-spec f(t()) -> integer().
f(X) when is_integer(X) -> 2*X;
f({A,B}) -> A + B.
-doc false.
-spec g(r(), integer()) -> o().
g(A, B) -> {o, A+B}.
