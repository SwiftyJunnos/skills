% expect-reject: binary operator !
-module(send_test).
-export([f/2]).
f(A,B) -> A ! B.
