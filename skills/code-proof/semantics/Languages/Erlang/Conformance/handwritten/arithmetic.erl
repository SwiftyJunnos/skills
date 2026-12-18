-module(arithmetic).
-export([calc/3, unary/2]).
% lhl-case: calc [{"a":"add"},1,2]
% lhl-case: calc [{"a":"add"},18446744073709551616,1]
% lhl-case: calc [{"a":"sub"},-18446744073709551616,1]
% lhl-case: calc [{"a":"mul"},12345678901234567890,-12345678901234567890]
% lhl-case: calc [{"a":"div"},-7,2]
% lhl-case: calc [{"a":"div"},7,-2]
% lhl-case: calc [{"a":"rem"},-7,2]
% lhl-case: calc [{"a":"rem"},7,-2]
% lhl-case: calc [{"a":"div"},7,0]
% lhl-case: calc [{"a":"add"},{"a":"x"},1]
% lhl-case: unary [{"a":"neg"},-3]
% lhl-case: unary [{"a":"pos"},{"a":"x"}]
% lhl-case: unary [{"a":"abs"},-18446744073709551616]
% lhl-case: unary [{"a":"abs"},[]]
calc(add,A,B) -> A+B;
calc(sub,A,B) -> A-B;
calc(mul,A,B) -> A*B;
calc('div',A,B) -> A div B;
calc('rem',A,B) -> A rem B.
unary(neg,X) -> -X;
unary(pos,X) -> +X;
unary(abs,X) -> abs(X).
