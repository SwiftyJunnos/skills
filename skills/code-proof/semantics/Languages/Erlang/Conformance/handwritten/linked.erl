-module(linked).
-export([fl/1, fr/1, frimp/0, an/1, al/1, fm/1, sp/2, la/1, od/1, os/1]).
% Functions of lists, orddict and ordsets translated from the installed OTP sources into
% the same program (--link), called with local funs.
% lhl-link: lists:foldl/3,lists:foldr/3,lists:any/2,lists:all/2,lists:filtermap/2,lists:split/2,lists:last/1,orddict:from_list/1,ordsets:from_list/1
% lhl-case: fl [[1,2,3]]
% lhl-case: fl [[]]
% lhl-case: fl [{"a":"x"}]
% lhl-case: fr [[1,2,3]]
% lhl-case: frimp []
% lhl-case: an [[1,3,4]]
% lhl-case: an [[1,3]]
% lhl-case: an [[1,{"a":"x"},2]]
% lhl-case: al [[2,4]]
% lhl-case: al [[2,3,{"a":"x"}]]
% lhl-case: al [[]]
% lhl-case: fm [[1,2,3,4,5,6]]
% lhl-case: fm [[7,{"a":"x"}]]
% lhl-case: sp [2,[1,2,3]]
% lhl-case: sp [3,[1,2,3]]
% lhl-case: sp [4,[1,2,3]]
% lhl-case: sp [-1,[1,2,3]]
% lhl-case: sp [{"a":"x"},[1,2,3]]
% lhl-case: sp [1,{"a":"x"}]
% lhl-case: la [[1,2,3]]
% lhl-case: la [[]]
% lhl-case: od [[{"t":[2,{"a":"a"}]},{"t":[1,{"a":"b"}]},{"t":[2,{"a":"c"}]}]]
% lhl-case: od [[{"t":[2,{"a":"a"}]}]]
% lhl-case: od [[]]
% lhl-case: od [[{"t":[1,{"a":"a"},{"a":"b"}]},{"t":[2,{"a":"c"}]}]]
% lhl-case: os [[3,1,2,3,{"a":"a"},[1],{"t":[]}]]
add(X, A) -> X + A.
cons(X, A) -> [X | A].
even(X) -> X rem 2 =:= 0.
fmf(X) when X rem 3 =:= 0 -> {true, X * 10};
fmf(X) -> X rem 3 =:= 1.
fl(L) -> {lists:foldl(fun add/2, 0, L), lists:foldl(fun cons/2, [], L)}.
fr(L) -> lists:foldr(fun cons/2, [], L).
an(L) -> lists:any(fun even/1, L).
al(L) -> lists:all(fun even/1, L).
fm(L) -> lists:filtermap(fun fmf/1, L).
sp(N, L) -> lists:split(N, L).
la(L) -> lists:last(L).
od(L) -> orddict:from_list(L).
os(L) -> ordsets:from_list(L).
imp() -> [1 | 2].
frimp() -> lists:foldr(fun cons/2, [], imp()).
