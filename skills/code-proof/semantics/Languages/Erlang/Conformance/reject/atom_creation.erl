% expect-reject: BIF list_to_atom/1
-module(atom_creation).
-export([f/1]).
f(X) -> list_to_atom(X).
