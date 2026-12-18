-module(matching).
-export([select/1, bound/2, guard_test/1, branch/1, failed/2, parity/1]).
% lhl-case: select [{"t":[1,1]}]
% lhl-case: select [{"t":[1,2]}]
% lhl-case: select [[1,2]]
% lhl-case: select [[]]
% lhl-case: select [{"a":"no"}]
% lhl-case: bound [1,{"t":[1,2]}]
% lhl-case: bound [1,{"t":[2,1]}]
% lhl-case: guard_test [[1,2]]
% lhl-case: guard_test [[]]
% lhl-case: guard_test [{"a":"x"}]
% lhl-case: branch [1]
% lhl-case: branch [2]
% lhl-case: branch [{"a":"x"}]
% lhl-case: failed [1,2]
% lhl-case: failed [1,1]
% lhl-case: parity [10]
% lhl-case: parity [11]
select({X,X}) -> {same,X};
select({A,B}) when is_integer(A), A < B -> ascending;
select([H|T]) -> {H,T};
select([]) -> empty.
bound(X,T) -> case T of {X,Y} -> Y; _ -> different end.
guard_test(X) when hd(X) == 1; is_atom(X) -> first;
guard_test(X) when length(X) > 0 -> other;
guard_test(_) -> fallback.
branch(X) ->
    Y = case X of 1 -> Z = 10, Z; _ -> Z = 20, Z end,
    {Y,Z}.
failed(A,B) -> A = B, A.
parity(N) when N >= 0 -> even(N).
even(0) -> true;
even(N) -> odd(N-1).
odd(0) -> false;
odd(N) -> even(N-1).
