// A call chain of 64 methods: the longest the frontend admits (Analyser.MaxCallDepth),
// and the most methods a program may have (Analyser.MaxMethods).
static class Chain {
    static long M0(long x) => x + 1;
    static long M1(long x) => M0(x) + 1;
    static long M2(long x) => M1(x) + 1;
    static long M3(long x) => M2(x) + 1;
    static long M4(long x) => M3(x) + 1;
    static long M5(long x) => M4(x) + 1;
    static long M6(long x) => M5(x) + 1;
    static long M7(long x) => M6(x) + 1;
    static long M8(long x) => M7(x) + 1;
    static long M9(long x) => M8(x) + 1;
    static long M10(long x) => M9(x) + 1;
    static long M11(long x) => M10(x) + 1;
    static long M12(long x) => M11(x) + 1;
    static long M13(long x) => M12(x) + 1;
    static long M14(long x) => M13(x) + 1;
    static long M15(long x) => M14(x) + 1;
    static long M16(long x) => M15(x) + 1;
    static long M17(long x) => M16(x) + 1;
    static long M18(long x) => M17(x) + 1;
    static long M19(long x) => M18(x) + 1;
    static long M20(long x) => M19(x) + 1;
    static long M21(long x) => M20(x) + 1;
    static long M22(long x) => M21(x) + 1;
    static long M23(long x) => M22(x) + 1;
    static long M24(long x) => M23(x) + 1;
    static long M25(long x) => M24(x) + 1;
    static long M26(long x) => M25(x) + 1;
    static long M27(long x) => M26(x) + 1;
    static long M28(long x) => M27(x) + 1;
    static long M29(long x) => M28(x) + 1;
    static long M30(long x) => M29(x) + 1;
    static long M31(long x) => M30(x) + 1;
    static long M32(long x) => M31(x) + 1;
    static long M33(long x) => M32(x) + 1;
    static long M34(long x) => M33(x) + 1;
    static long M35(long x) => M34(x) + 1;
    static long M36(long x) => M35(x) + 1;
    static long M37(long x) => M36(x) + 1;
    static long M38(long x) => M37(x) + 1;
    static long M39(long x) => M38(x) + 1;
    static long M40(long x) => M39(x) + 1;
    static long M41(long x) => M40(x) + 1;
    static long M42(long x) => M41(x) + 1;
    static long M43(long x) => M42(x) + 1;
    static long M44(long x) => M43(x) + 1;
    static long M45(long x) => M44(x) + 1;
    static long M46(long x) => M45(x) + 1;
    static long M47(long x) => M46(x) + 1;
    static long M48(long x) => M47(x) + 1;
    static long M49(long x) => M48(x) + 1;
    static long M50(long x) => M49(x) + 1;
    static long M51(long x) => M50(x) + 1;
    static long M52(long x) => M51(x) + 1;
    static long M53(long x) => M52(x) + 1;
    static long M54(long x) => M53(x) + 1;
    static long M55(long x) => M54(x) + 1;
    static long M56(long x) => M55(x) + 1;
    static long M57(long x) => M56(x) + 1;
    static long M58(long x) => M57(x) + 1;
    static long M59(long x) => M58(x) + 1;
    static long M60(long x) => M59(x) + 1;
    static long M61(long x) => M60(x) + 1;
    static long M62(long x) => M61(x) + 1;
    static long M63(long x) => M62(x) + 1;
}
// lhl-case: M63 [0]
// lhl-case: M63 [9223372036854775800]
// lhl-case: M0 [-1]
