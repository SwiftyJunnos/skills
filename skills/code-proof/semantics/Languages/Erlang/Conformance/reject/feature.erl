% expect-reject: attribute feature
-feature(maybe_expr,enable).
-module(feature).
-export([f/0]).
f() -> 1.
