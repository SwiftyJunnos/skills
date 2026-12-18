-module(floats).
-export([ar/3, un/2, lits/0, conv/1, pairs/2, edge/1]).
% Floats are IEEE binary64, always finite: overflow and division by zero raise badarith.
% Printed as their bit patterns (f:<bits>) on both sides.
% lhl-case: ar [{"a":"div"},1,3]
% lhl-case: ar [{"a":"div"},-1,3]
% lhl-case: ar [{"a":"div"},1,0]
% lhl-case: ar [{"a":"div"},0,-5]
% lhl-case: ar [{"a":"div"},18446744073709551615,18446744073709551616]
% lhl-case: ar [{"a":"div"},288230376151711743,288230376151711744]
% lhl-case: ar [{"a":"div"},{"a":"x"},1]
% lhl-case: ar [{"a":"mul"},3,{"a":"half"}]
% lhl-case: ar [{"a":"mul"},-3,{"a":"half"}]
% lhl-case: ar [{"a":"mul"},0,{"a":"mhalf"}]
% lhl-case: ar [{"a":"mul"},1180591620717411303424,{"a":"half"}]
% lhl-case: ar [{"a":"add"},9007199254740993,{"a":"zero"}]
% lhl-case: ar [{"a":"add"},1,{"a":"mhalf"}]
% lhl-case: ar [{"a":"sub"},0,{"a":"zero"}]
% lhl-case: ar [{"a":"sub"},{"a":"zero"},{"a":"zero"}]
% lhl-case: ar [{"a":"div"},{"a":"half"},{"a":"zero"}]
% lhl-case: ar [{"a":"mul"},{"a":"huge"},{"a":"huge"}]
% lhl-case: ar [{"a":"add"},{"a":"huge"},{"a":"huge"}]
% lhl-case: ar [{"a":"mul"},{"a":"tiny"},{"a":"half"}]
% lhl-case: ar [{"a":"mul"},{"a":"tiny"},{"a":"tiny"}]
% lhl-case: ar [{"a":"mul"},{"a":"mtiny"},{"a":"tiny"}]
% lhl-case: ar [{"a":"div"},{"a":"tiny"},4]
% lhl-case: ar [{"a":"div"},{"a":"tiny3"},2]
% lhl-case: ar [{"a":"div"},{"a":"tiny"},2]
% lhl-case: ar [{"a":"rem"},{"a":"half"},1]
% lhl-case: ar [{"a":"band"},{"a":"half"},1]
% lhl-case: un [{"a":"trunc"},{"a":"mhalf"}]
% lhl-case: un [{"a":"trunc"},{"a":"huge"}]
% lhl-case: un [{"a":"trunc"},{"a":"m2p53"}]
% lhl-case: un [{"a":"trunc"},7]
% lhl-case: un [{"a":"trunc"},{"a":"x"}]
% lhl-case: un [{"a":"neg"},{"a":"zero"}]
% lhl-case: un [{"a":"neg"},{"a":"half"}]
% lhl-case: un [{"a":"abs"},{"a":"mhalf"}]
% lhl-case: un [{"a":"isf"},{"a":"half"}]
% lhl-case: un [{"a":"isf"},1]
% lhl-case: un [{"a":"isn"},{"a":"half"}]
% lhl-case: un [{"a":"bnot"},{"a":"half"}]
% lhl-case: lits []
% lhl-case: conv [[0,1,-1,3,9007199254740991,9007199254740992,9007199254740993,9007199254740995,18446744073709551615,18446744073709551617,-18446744073709551615]]
% lhl-case: edge [1024]
% lhl-case: edge [1023]
% lhl-case: edge [970]
% lhl-case: edge [971]
% lhl-case: pairs [[1,2,3,7,10,100,12345678901234567890],[3,7,11,13,97,1000003,98765432109876543210]]
val(half) -> 0.5;
val(mhalf) -> -0.5;
val(zero) -> 0.0;
val(huge) -> 1.0e308;
val(tiny) -> 5.0e-324;
val(mtiny) -> -5.0e-324;
val(tiny3) -> 1.5e-323;
val(m2p53) -> -9007199254740993.0;
val(X) -> X.
ar(Op, A, B) -> ar1(Op, val(A), val(B)).
ar1('div', A, B) -> A / B;
ar1(mul, A, B) -> A * B;
ar1(add, A, B) -> A + B;
ar1(sub, A, B) -> A - B;
ar1('rem', A, B) -> A rem B;
ar1('band', A, B) -> A band B.
un(Op, A) -> un1(Op, val(A)).
un1(trunc, A) -> trunc(A);
un1(neg, A) -> -A;
un1(abs, A) -> abs(A);
un1(isf, A) -> is_float(A);
un1(isn, A) -> is_number(A);
un1('bnot', A) -> bnot A.
lits() -> {2#1.0#e-53, 16#1.8#e2, 1.0e-320, 0.1, -0.0, 1.7976931348623157e308}.
% X / 1 is float(X) (the exact quotient of a float by 1.0).
conv([]) -> [];
conv([X | T]) -> [X / 1 | conv(T)].
% Around 2^1024: float(2^1024 - 2^970) rounds to 2^1024 (badarith), 2^1024 - 2^971 is
% the largest float.
edge(K) -> ((1 bsl 1024) - (1 bsl K)) / 1.
pairs([], _) -> [];
pairs(_, []) -> [];
pairs([A | As], [B | Bs]) -> [{A / B, A * 0.1, trunc(A / B * 1.0e10)} | pairs(As, Bs)].
