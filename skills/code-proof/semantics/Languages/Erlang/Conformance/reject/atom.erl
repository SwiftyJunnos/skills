% expect-reject: atom spelling
-module(atom_test).
-export([f/0]).
f() -> 'a,b'.
