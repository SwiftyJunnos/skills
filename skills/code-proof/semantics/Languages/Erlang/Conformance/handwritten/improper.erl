-module(improper).
-export([run/2]).
% lhl-case: run [{"a":"make"},2]
% lhl-case: run [{"a":"append"},2]
% lhl-case: run [{"a":"tail"},2]
% lhl-case: run [{"a":"sub"},1]
% lhl-case: run [{"a":"sub"},2]
% lhl-case: run [{"a":"length"},2]
% lhl-case: run [{"a":"is_list"},2]
% lhl-case: run [{"a":"reverse"},2]
% lhl-case: run [{"a":"reverse_long"},2]
% lhl-case: run [{"a":"badappend"},2]
run(make,T) -> [1|T];
run(append,T) -> [1,2] ++ T;
run(tail,T) -> tl([1|T]);
run(sub,N) -> L=[1|2], lists:sublist(L,N);
run(length,T) -> length([1|T]);
run(is_list,T) -> is_list([1|T]);
run(reverse,T) -> lists:reverse([1|T]);
run(reverse_long,T) -> lists:reverse([1,2,3|T]);
run(badappend,T) -> L=[1|T], L ++ [].
