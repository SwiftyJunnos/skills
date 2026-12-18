-module(neighbours).
-export([bifs/1, strict/3, aliased/1, block/1, short/1, private_case/1]).
% lhl-case: bifs [[1,2]]
% lhl-case: bifs [1]
% lhl-case: bifs [{"a":"true"}]
% lhl-case: bifs [{"t":[1]}]
% lhl-case: strict [{"a":"not"},{"a":"true"},0]
% lhl-case: strict [{"a":"not"},1,0]
% lhl-case: strict [{"a":"or"},{"a":"false"},{"a":"true"}]
% lhl-case: strict [{"a":"xor"},{"a":"true"},{"a":"true"}]
% lhl-case: strict [{"a":"xor"},1,{"a":"true"}]
% lhl-case: aliased [[1,2]]
% lhl-case: aliased [[]]
% lhl-case: block [5]
% lhl-case: short [{"a":"true"}]
% lhl-case: short [{"a":"false"}]
% lhl-case: private_case [5]
% lhl-case: private_fn [5]
% lhl-case: private_case []
bifs(X) ->
    A=is_integer(X), B=is_number(X), C=is_atom(X), D=is_list(X),
    E=is_tuple(X), F=is_boolean(X),
    {A,B,C,D,E,F}.
strict('not',X,_) -> not X;
strict('or',X,Y) -> X or Y;
strict('xor',X,Y) -> X xor Y.
aliased(L=[H|T]) -> {L,H,T};
aliased([]) -> {}.
block(X) -> begin A=X+1, A end.
short(X) -> X orelse error(oops).
private_case(X) -> private_fn(X).
private_fn(X) -> X.
