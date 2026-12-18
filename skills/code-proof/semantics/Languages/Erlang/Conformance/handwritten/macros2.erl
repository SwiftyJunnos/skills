-module(macros2).
-export([bits/1, rot/2, loop/2, pair/2, cap/1, where/0]).
-compile({inline, [rot/2]}).
-dialyzer({no_improper_lists, pair/2}).
% Parameterized macros (overloaded by arity), bodies with begin/end blocks that bind,
% ?FUNCTION_NAME recursion, unhygienic capture, ?MODULE and ?LINE.
-define(BIT(Bits), (1 bsl (Bits))).
-define(MASK(Bits), (?BIT(Bits) - 1)).
-define(MASK(Bits, X), ((X) band ?MASK(Bits))).
-define(BSL(Bits, X, N), (?MASK((Bits)-(N), (X)) bsl (N))).
-define(ROTL(Bits, X, N), (?BSL((Bits), (X), (N)) bor ((X) bsr ((Bits)-(N))))).
-define(STEP(S, T), begin T = ?MASK(58, S * 5), T bxor (T bsr 7) end).
-define(AGAIN(N, A), ?FUNCTION_NAME((N) - 1, (A) + 1)).
-define(CAPTURE, Y + 1).
-define(HALF, 2#1.0#e-1).
% lhl-case: bits [0]
% lhl-case: bits [-1]
% lhl-case: bits [123456789012345678901234567890]
% lhl-case: rot [1,57]
% lhl-case: rot [288230376151711743,13]
% lhl-case: loop [10,0]
% lhl-case: pair [3,4]
% lhl-case: cap [5]
% lhl-case: where []
bits(X) -> {?MASK(58), ?MASK(58, X), ?BSL(58, X, 24), ?ROTL(58, ?MASK(58, X), 7)}.
rot(X, N) -> ?ROTL(58, X, N).
loop(0, A) -> A;
loop(N, A) -> ?AGAIN(N, A).
pair(S0, S1) -> {?STEP(S0, T0), [S1 | S0 + 1], [S1 | ?MASK(3, S0)]}.
cap(Y) -> ?CAPTURE * ?HALF.
where() -> {?MODULE, ?FUNCTION_NAME, ?FUNCTION_ARITY}.
