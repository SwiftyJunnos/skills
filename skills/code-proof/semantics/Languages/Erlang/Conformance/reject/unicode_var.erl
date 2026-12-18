% expect-reject: non-ASCII token
-module(unicode_var).
-export([f/1]).
f(Ä) -> Ä.
