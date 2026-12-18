-module(docs_unicode).
-moduledoc """
Non-ASCII text in doc strings and comments is skipped: Box-Müller, ½.
""".
-export([f/1]).
% lhl-case: f [2]
%% comment: Müller
-doc "Doubles — the argument.".
f(X) -> 2 * X.
