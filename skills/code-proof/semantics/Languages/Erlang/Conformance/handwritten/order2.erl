-module(order2).
-export([bifs/1, lone/2, both/1]).
% Pure BIF siblings are order-free; one sibling may bind when the others are order-free
% and name none of its variables. Inputs where siblings raise different exceptions are
% STUCK by design (DIVERGENCES.md), so no case here makes two siblings raise differently.
% lhl-case: bifs [[1,2,3]]
% lhl-case: bifs [[1]]
% lhl-case: lone [3,4]
% lhl-case: lone [{"a":"x"},4]
% lhl-case: lone [3,{"a":"x"}]
% lhl-case: both [[]]
bifs(X) -> {hd(X), lists:nthtail(1, X), length(X)}.
lone(A, B) -> {A + B, begin C = A * 2, C + 1 end, B - 1}.
% Both siblings raise badarg on []: the same exception in every order.
both(X) -> {hd(X), tl(X)}.
