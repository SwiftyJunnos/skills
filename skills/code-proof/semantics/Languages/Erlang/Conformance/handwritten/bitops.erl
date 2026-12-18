-module(bitops).
-export([op/3, un/2, cap/2]).
% Bitwise operators on arbitrary-precision two's complement integers.
% lhl-case: op [{"a":"band"},12,10]
% lhl-case: op [{"a":"band"},-12,10]
% lhl-case: op [{"a":"band"},-12,-10]
% lhl-case: op [{"a":"band"},340282366920938463463374607431768211457,-18446744073709551616]
% lhl-case: op [{"a":"band"},-340282366920938463463374607431768211457,18446744073709551615]
% lhl-case: op [{"a":"bor"},12,10]
% lhl-case: op [{"a":"bor"},-12,10]
% lhl-case: op [{"a":"bor"},-12,-10]
% lhl-case: op [{"a":"bor"},-340282366920938463463374607431768211457,18446744073709551615]
% lhl-case: op [{"a":"bxor"},12,10]
% lhl-case: op [{"a":"bxor"},-12,10]
% lhl-case: op [{"a":"bxor"},-12,-10]
% lhl-case: op [{"a":"bxor"},-340282366920938463463374607431768211457,340282366920938463463374607431768211455]
% lhl-case: op [{"a":"bsl"},1,64]
% lhl-case: op [{"a":"bsl"},-3,70]
% lhl-case: op [{"a":"bsl"},5,-1]
% lhl-case: op [{"a":"bsl"},-5,-1]
% lhl-case: op [{"a":"bsl"},0,1180591620717411303424]
% lhl-case: op [{"a":"bsl"},1,1180591620717411303424]
% lhl-case: op [{"a":"bsl"},7,-1180591620717411303424]
% lhl-case: op [{"a":"bsl"},-7,-1180591620717411303424]
% lhl-case: op [{"a":"bsr"},-5,1]
% lhl-case: op [{"a":"bsr"},-1,1000]
% lhl-case: op [{"a":"bsr"},18446744073709551615,63]
% lhl-case: op [{"a":"bsr"},18446744073709551615,64]
% lhl-case: op [{"a":"bsr"},-18446744073709551616,64]
% lhl-case: op [{"a":"bsr"},-18446744073709551617,64]
% lhl-case: op [{"a":"bsr"},3,-2]
% lhl-case: op [{"a":"bsr"},3,-4194240]
% lhl-case: op [{"a":"bsr"},0,-4194240]
% lhl-case: op [{"a":"band"},{"a":"x"},1]
% lhl-case: op [{"a":"bor"},1,{"a":"x"}]
% lhl-case: op [{"a":"bsl"},1,{"a":"x"}]
% lhl-case: op [{"a":"bsr"},{"a":"x"},1]
% lhl-case: un [{"a":"bnot"},0]
% lhl-case: un [{"a":"bnot"},-1]
% lhl-case: un [{"a":"bnot"},18446744073709551615]
% lhl-case: un [{"a":"bnot"},{"a":"x"}]
% lhl-case: cap [{"a":"shl"},4194239]
% lhl-case: cap [{"a":"shl_neg"},4194239]
% lhl-case: cap [{"a":"shl_neg"},4194240]
% lhl-case: cap [{"a":"shl1"},4194239]
% lhl-case: cap [{"a":"bnot_max"},4194239]
% lhl-case: cap [{"a":"bnot_negmax"},4194239]
% lhl-case: cap [{"a":"bxor_m1"},4194239]
% lhl-case: cap [{"a":"bxor_negm1"},4194239]
% lhl-case: cap [{"a":"bor_neg"},4194239]
% lhl-case: cap [{"a":"band_pos"},4194239]
% lhl-case: cap [{"a":"bsr_negmax"},4194239]
op('band',A,B) -> A band B;
op('bor',A,B) -> A bor B;
op('bxor',A,B) -> A bxor B;
op('bsl',A,B) -> A bsl B;
op('bsr',A,B) -> A bsr B.
un('bnot',A) -> bnot A.
% Near the integer cap (2^4194240): built at run time from K = 4194239; results are
% shifted down before printing.
cap(Op, K) ->
    H = 1 bsl K,
    M = H - 1 + H,
    capr(Op, H, M, K) bsr 4194200.
capr(shl, H, _, _) -> H;
capr(shl_neg, _, _, K) -> -1 bsl K;
capr(shl1, H, _, _) -> H bsl 1;
capr(bnot_max, _, M, _) -> bnot M;
capr(bnot_negmax, _, M, _) -> bnot (-M);
capr(bxor_m1, _, M, _) -> M bxor -1;
capr(bxor_negm1, _, M, _) -> (-M) bxor -1;
capr(bor_neg, _, M, _) -> (-M) bor 1;
capr(band_pos, _, M, _) -> M band (-2);
capr(bsr_negmax, _, M, _) -> (-M) bsr 1.
