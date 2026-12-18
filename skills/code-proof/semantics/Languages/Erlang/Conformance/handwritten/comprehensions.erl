-module(comprehensions).
-export([c1/1, c2/2, c3/1, c4/1, c5/2, c6/1, c7/1]).
% List comprehensions with one generator and fun/local-call filters: skipped
% non-matching elements, bad_generator (non-list, improper tail), bad_filter,
% exceptions from filters, outer variables in filters and patterns, loops.
% lhl-case: c1 [[1,2,3,4,5,6]]
% lhl-case: c1 [[]]
% lhl-case: c1 [{"a":"foo"}]
% lhl-case: c2 [[1,2,3],{"a":"keep"}]
% lhl-case: c2 [[1,2,3],{"a":"drop"}]
% lhl-case: c2 [[1,2,3],{"a":"bad"}]
% lhl-case: c2 [[1,2,3],{"a":"boom"}]
% lhl-case: c3 [[{"t":[1]},2,{"t":[3,4]},{"t":[5]}]]
% lhl-case: c4 [[1,2,3]]
% lhl-case: c5 [[1,2,1,3,1],1]
% lhl-case: c5 [[{"t":[1,{"a":"a"}]},{"t":[2,{"a":"b"}]},{"t":[1,{"a":"c"}]}],1]
% lhl-case: c6 [300]
% lhl-case: c7 [[5,6,7]]
even(X) -> X rem 2 =:= 0.
c1(L) -> [X || X <- L, even(X)].
mode(keep, _) -> true;
mode(drop, _) -> false;
mode(bad, _) -> perhaps;
mode(boom, X) -> error({boom, X}).
c2(L, M) -> F = fun mode/2, [{X} || X <- L, F(M, X)].
c3(L) -> [X || {X} <- L].
c4(L) -> [X || X <- [0 | L] ++ improper()].
improper() -> [9 | tail].
c5(L, K) -> [X || {K2, X} <- pairs(L), same(K, K2)].
pairs([{A, B} | T]) -> [{A, B} | pairs(T)];
pairs([A | T]) -> [{A, A} | pairs(T)];
pairs([]) -> [].
same(A, B) -> A =:= B.
c6(N) -> length(c1(seq(N))).
seq(0) -> [];
seq(N) -> [N | seq(N - 1)].
c7(L) -> {[X || X <- L], [Y || Y <- L, even(Y)]}.
