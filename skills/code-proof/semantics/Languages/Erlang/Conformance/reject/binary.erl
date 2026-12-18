% expect-reject: node bin
-module(binary_test).
-export([f/1]).
f(X) -> <<X>>.
