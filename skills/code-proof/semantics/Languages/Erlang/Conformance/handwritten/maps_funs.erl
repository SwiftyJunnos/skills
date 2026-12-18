-module(maps_funs).
-export([mk/2, get2/2, get3/3, pick/1, isit/1, ap/2, ap2/1, loop/2, cmp/2, eq/0, keys/0]).
% Maps with integer/atom keys, map patterns, maps:get/2,3, local funs and their application.
% lhl-case: mk [1,2]
% lhl-case: mk [{"a":"a"},2]
% lhl-case: mk [{"a":"b"},2]
% lhl-case: get2 [{"a":"b"},1]
% lhl-case: get2 [{"a":"z"},1]
% lhl-case: get2 [{"a":"b"},{"a":"notamap"}]
% lhl-case: get3 [{"a":"z"},1,{"a":"dflt"}]
% lhl-case: get3 [{"a":"a"},1,{"a":"dflt"}]
% lhl-case: get3 [{"a":"a"},[],0]
% lhl-case: pick [1]
% lhl-case: pick [2]
% lhl-case: pick [3]
% lhl-case: isit [1]
% lhl-case: isit [2]
% lhl-case: ap [{"a":"inc"},41]
% lhl-case: ap [{"a":"dbl"},41]
% lhl-case: ap [{"a":"bad"},1]
% lhl-case: ap2 [1]
% lhl-case: ap2 [2]
% lhl-case: loop [20000,0]
% lhl-case: cmp [1,2]
% lhl-case: cmp [3,3]
% lhl-case: eq []
% lhl-case: keys []
mk(K, V) -> #{K => V, b => {V}, 10 => [K]}.
handler(A) -> #{a => A, b => 2, next => fun inc/1}.
get2(K, A) -> maps:get(K, case A of 1 -> handler(1); X -> X end).
get3(K, A, D) -> maps:get(K, case A of 1 -> handler(1); X -> X end, D).
pick(1) -> m(#{a => 1, b => 2});
pick(2) -> m(#{b => 2});
pick(3) -> m(x).
m(#{a := A, b := B}) -> {both, A, B};
m(#{b := B} = M) -> {only_b, B, M};
m(_) -> none.
isit(X) when is_map(X) -> yes;
isit(1) -> isit(#{});
isit(_) -> no.
inc(X) -> X + 1.
dbl(X) -> 2 * X.
two(X, Y) -> X + Y.
ap(inc, X) -> F = fun inc/1, F(X);
ap(dbl, X) -> #{next := F} = #{next => fun dbl/1}, F(X);
ap(bad, X) -> F = X, F(X).
ap2(1) -> F = fun two/2, F(1);
ap2(2) -> {fun inc/1, fun two/2, #{f => fun dbl/1}}.
% A tail-called fun in a long loop (no frame growth).
loop(0, Acc) -> Acc;
loop(N, Acc) -> F = fun loop/2, F(N - 1, Acc + 1).
cmp(A, B) -> {#{a => A} < #{b => B}, #{a => A, b => B} > #{c => 0}, #{} < [], #{} > {}, #{a => A} == #{a => B}}.
eq() -> {fun inc/1 =:= fun inc/1, fun inc/1 =:= fun dbl/1, #{f => fun inc/1} == #{f => fun inc/1}}.
% Keys print in term order (integers before atoms).
keys() -> #{z => 1, 3 => a, a => 2, -1 => b}.
