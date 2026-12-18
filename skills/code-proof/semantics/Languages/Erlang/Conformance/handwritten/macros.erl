-module(macros).
-export([consts/0, guarded/1, sign/1, nested/1]).
% Constant macros, expanded by epp inside the single compile:file.
-define(A, 1+2).
-define(B, (1+2)).
-define(C, ?A*?B).
-define(Big, 340282366920938463463374607431768211456).
-define(NEG, -7).
-define(DAYS, 146097).
-define(MOD, (?DAYS rem 400)).
% lhl-case: consts []
% lhl-case: guarded [3]
% lhl-case: guarded [4]
% lhl-case: guarded [-7]
% lhl-case: guarded [{"a":"x"}]
% lhl-case: sign [-7]
% lhl-case: sign [7]
% lhl-case: nested [146097]
% lhl-case: nested [-146098]
consts() -> {?A*3, ?B*3, ?C, ?Big*?Big, ?NEG - 1, ?MOD, -?A}.
guarded(X) when X =:= ?B -> three;
guarded(X) when X =< ?NEG -> low;
guarded(X) when is_integer(X), X > ?A -> more;
guarded(_) -> other.
sign(?NEG) -> neg;
sign(_) -> other.
nested(D) -> {D div ?DAYS, D rem ?DAYS, (D - ?DAYS + 1) div ?DAYS}.
