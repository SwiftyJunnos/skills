-module(trycatch).
-export([t1/1, t2/1, t3/1, t4/1, t5/1, t6/1, t7/1, t8/1, loop/2]).
% try/catch: classes, re-raise of an unmatched exception, of clauses and try_clause,
% exceptions in of-clause bodies (not caught), catch guards, nesting, loops.
% lhl-case: t1 [1]
% lhl-case: t1 [2]
% lhl-case: t1 [3]
% lhl-case: t1 [4]
% lhl-case: t1 [5]
% lhl-case: t2 [1]
% lhl-case: t2 [2]
% lhl-case: t2 [3]
% lhl-case: t3 [0]
% lhl-case: t3 [1]
% lhl-case: t3 [7]
% lhl-case: t4 [1]
% lhl-case: t4 [2]
% lhl-case: t4 [3]
% lhl-case: t5 [{"a":"x"}]
% lhl-case: t5 [[1,2]]
% lhl-case: t5 [3]
% lhl-case: t6 [1]
% lhl-case: t6 [2]
% lhl-case: t6 [3]
% lhl-case: t7 [[1,2]]
% lhl-case: t7 [{"a":"x"}]
% lhl-case: t8 [5]
% lhl-case: loop [100,0]
raise(1) -> throw(one);
raise(2) -> error(two);
raise(3) -> exit(three);
raise(4) -> error({four, 4});
raise(N) -> N.
t1(N) -> try raise(N) catch throw:R -> {thrown, R}; error:R -> {err, R}; exit:R -> {exited, R} end.
t2(N) -> try raise(N) catch throw:one -> caught end.
t3(N) -> try raise(N) of 0 -> zero; 1 -> {one_was, N} catch C:R -> {C, R} end.
t4(N) -> try N of 1 -> raise(1); 2 -> ok; X -> X + 1 catch _:_ -> never end.
t5(X) -> try length(X) catch error:R when is_atom(R) -> {badarg_like, R}; C:R -> {other, C, R} end.
t6(N) -> try try raise(N) catch throw:R -> {inner, R} end catch error:R2 -> {outer, R2} end.
loop(0, A) -> A;
loop(N, A) -> loop(N - 1, A + try raise(N rem 3) catch throw:one -> 1; error:two -> 2 end).
t7(X) -> {tagged, try length(X) catch error:R -> R end}.
% The catch clauses match in the locals at try, not the raising callee's (slot 1 is B there).
boom(A) -> B = A + 1, throw({A, B - 1}).
t8(X) -> try boom(X) catch throw:R -> {caught, R} end.
