-module(sliced).
% lhl-slice: day/1,week/2
-export([day/1, week/2, show/1]).
-define(PER_DAY, 86400).
% Only the reach set of day/1 and week/2 is translated; show/1 (a string literal and
% a char literal, outside the slice) is compiled and runnable but not translated.
% lhl-case: day [90000]
% lhl-case: day [-1]
% lhl-case: week [2026,7]
% lhl-case: week [2026,0]
day(S) -> {S div ?PER_DAY, helper(S)}.
helper(S) -> S rem ?PER_DAY.
week(Y, D) when D > 0 -> {Y, (D - 1) div 7 + 1};
week(Y, _) -> {Y - 1, 52}.
show(N) -> [$# | integer_to_list(N)] ++ "!".
