% expect-reject: link entry string:length/1
-module(link_module).
-export([f/1]).
% lhl-link: string:length/1
f(L) -> string:length(L).
