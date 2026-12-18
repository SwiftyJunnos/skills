% expect-reject: remote call lists:nth
-module(link_missing).
-export([f/1]).
% lhl-link: lists:last/1
f(L) -> {lists:last(L), lists:nth(1, L)}.
