-module(terms).
-export([compare_terms/2, logic/3, list_op/3, tuple_op/2, raised/2, choice/1]).
% lhl-case: compare_terms [1,{"a":"a"}]
% lhl-case: compare_terms [{"a":"a"},{"t":[]}]
% lhl-case: compare_terms [{"t":[99]},{"t":[0,0]}]
% lhl-case: compare_terms [{"t":[]},[]]
% lhl-case: compare_terms [[],[0]]
% lhl-case: compare_terms [[1],[1,2]]
% lhl-case: compare_terms [{"a":"ab"},{"a":"abc"}]
% lhl-case: compare_terms [1,1]
% lhl-case: logic [{"a":"andalso"},{"a":"true"},7]
% lhl-case: logic [{"a":"andalso"},1,7]
% lhl-case: logic [{"a":"orelse"},{"a":"false"},7]
% lhl-case: logic [{"a":"and"},{"a":"true"},{"a":"false"}]
% lhl-case: logic [{"a":"and"},{"a":"true"},7]
% lhl-case: list_op [{"a":"tail"},1,[1,2]]
% lhl-case: list_op [{"a":"tail"},3,[1,2]]
% lhl-case: list_op [{"a":"sub"},-1,[1,2]]
% lhl-case: list_op [{"a":"sub"},0,[1,2]]
% lhl-case: list_op [{"a":"sub"},3,[1,2]]
% lhl-case: list_op [{"a":"reverse"},0,[1,2,3]]
% lhl-case: list_op [{"a":"reverse"},0,{"a":"x"}]
% lhl-case: list_op [{"a":"hd"},0,[]]
% lhl-case: tuple_op [1,{"t":[3,4]}]
% lhl-case: tuple_op [3,{"t":[3,4]}]
% lhl-case: tuple_op [1,[]]
% lhl-case: raised [{"a":"error"},{"t":[{"a":"why"},3]}]
% lhl-case: raised [{"a":"throw"},[1,2]]
% lhl-case: raised [{"a":"exit"},{"a":"normal"}]
% lhl-case: choice [2]
% lhl-case: choice [0]
% lhl-case: choice [{"a":"a"}]
compare_terms(A,B) ->
    C1=A<B, C2=A=<B, C3=A==B, C4=A=:=B, C5=A/=B,
    C6=A=/=B, C7=A>B, C8=A>=B, Lo=min(A,B), Hi=max(A,B),
    {C1,C2,C3,C4,C5,C6,C7,C8,Lo,Hi}.
logic('andalso',A,B) -> A andalso B;
logic('orelse',A,B) -> A orelse B;
logic('and',A,B) -> A and B.
list_op(tail,N,L) -> lists:nthtail(N,L);
list_op(sub,N,L) -> lists:sublist(L,N);
list_op(reverse,_,L) -> lists:reverse(L);
list_op(hd,_,L) -> hd(L).
tuple_op(N,T) -> element(N,T).
raised(error,R) -> error(R);
raised(throw,R) -> throw(R);
raised(exit,R) -> exit(R).
choice(N) -> if is_integer(N), N>0 -> positive; is_integer(N), N<0 -> negative end.
