-module(pager_shapes).
-export([window/4, collect/3, boundary/1]).
% lhl-case: window [[0,1,2],0,1,0]
% lhl-case: window [[0,1,2],0,1,1]
% lhl-case: window [[0,1],7,1,1]
% lhl-case: window [[0,1],0,0,0]
% lhl-case: window [[0,1],0,-1,0]
% lhl-case: window [[0,1],-1,1,0]
% lhl-case: collect [[0,1],1,1]
% lhl-case: collect [[0,1],1,0]
% lhl-case: collect [[0,1,2,3,4],2,1]
% lhl-case: collect [[0,1,2,3,4],2,0]
% lhl-case: collect [[0,1],0,1]
% lhl-case: collect [[0,1],-1,0]
% lhl-case: boundary [0]
% lhl-case: boundary [1]
% lhl-case: boundary [2]
% lhl-case: boundary [3]
% lhl-case: boundary [4]

window(Data, Pos, Count, Gap) ->
    Total = length(Data),
    Start = min(Pos,Total),
    Tail = lists:nthtail(Start,Data),
    Chunk = lists:sublist(Tail,Count),
    Stop = Start + length(Chunk),
    case Stop >= Total of
        true -> {Chunk,none};
        false -> {Chunk,Stop+Gap}
    end.
collect(Data,Count,Gap) when Count >= 1 -> walk(Data,Count,Gap,0,[]);
collect(_,_,_) -> error(badarg).
walk(Data,Count,Gap,Pos,Acc) ->
    {Chunk,Next} = window(Data,Pos,Count,Gap),
    Acc1 = Acc ++ Chunk,
    case Next of none -> Acc1; _ -> walk(Data,Count,Gap,Next,Acc1) end.

% Construct the 4,194,240-bit implementation boundary without shift operators
% or million-digit literals. Square-and-multiply is tail recursive.
power(N) -> power(N,2,1).
power(0,_,Acc) -> Acc;
power(1,Base,Acc) -> Acc*Base;
power(N,Base,Acc) ->
    Acc1 = case N rem 2 of 0 -> Acc; _ -> Acc*Base end,
    N1 = N div 2,
    Base1 = Base*Base,
    power(N1,Base1,Acc1).
boundary(K) ->
    Half = power(4194239),
    Almost = Half-1,
    Biggest = Almost+Half,
    case K of
        0 -> window([0,1],Biggest,1,1);
        1 -> window([0,1],0,Biggest,0);
        2 -> Biggest+1;
        3 -> Negative = -Biggest, Negative-1;
        4 -> Biggest rem 1000
    end.
