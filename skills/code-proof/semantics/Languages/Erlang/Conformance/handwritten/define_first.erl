-define(X,1).
-module(define_first).
-export([f/0]).
% The program reject/define.erl held before constant macros were accepted.
% lhl-case: f []
f() -> ?X.
