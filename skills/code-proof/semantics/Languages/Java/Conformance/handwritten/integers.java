// int and long arithmetic: two's-complement wrapping of + - and unary -, binary
// numeric promotion, widening, (int) narrowing, compound assignment with its
// implicit cast, ++/--, Math.min overloads, boxing and unboxing of Long, literals
// at the limits of their types.
class Integers {
    static long addL(long a, long b) { return a + b; }
    static int addI(int a, int b) { return a + b; }
    static long subL(long a, long b) { return a - b; }
    static int subI(int a, int b) { return a - b; }
    static long negL(long a) { return -a; }
    static int negI(int a) { return -a; }
    // int + int overflows before the widening to long
    static long widenLate(int a, int b) { long r = a + b; return r; }
    static long widenEarly(int a, int b) { long r = (long) a + b; return r; }
    static int narrow(long a) { return (int) a; }
    static int narrowSum(long a, long b) { return (int) (a + b); }
    static int compound(int a, long b) { a += b; return a; }
    static int compoundSub(int a, long b) { a -= b; return a; }
    static long incr(long a) { a++; ++a; a--; return a; }
    static int incrInt(int a) { a++; return a; }
    static Long boxedIncr(Long a) { a++; return a; }
    static Long boxedAdd(Long a, long b) { a += b; return a; }
    static long minL(long a, long b) { return Math.min(a, b); }
    static int minI(int a, int b) { return Math.min(a, b); }
    static long minMixed(int a, long b) { return Math.min(a, b); }
    static long unboxAdd(Long a, Long b) { return a + b; }
    static boolean unboxEq(Long a, long b) { return a == b; }
    static boolean unboxLess(Long a, int b) { return a < b; }
    static boolean mixedEq(int a, long b) { return a == b; }
    static long limits() {
        long a = 9223372036854775807L;
        long b = -9223372036854775808L;
        int c = 2147483647;
        int d = -2147483648;
        return a + b + c + d;
    }
    static int intLimits() { int a = 2147483647; return a + 1; }
    static long cmp(long a, long b) {
        long s = 0L;
        if (a < b) s = s + 1;
        if (a <= b) s = s + 10;
        if (a > b) s = s + 100;
        if (a >= b) s = s + 1000;
        if (a == b) s = s + 10000;
        if (a != b) s = s + 100000;
        return s;
    }
}
// lhl-case: addL [9223372036854775807, 1]
// lhl-case: addL [-9223372036854775808, -1]
// lhl-case: addL [3, -5]
// lhl-case: addI [2147483647, 1]
// lhl-case: addI [-2147483648, -2147483648]
// lhl-case: subL [-9223372036854775808, 1]
// lhl-case: subI [-2147483648, 1]
// lhl-case: subI [5, 7]
// lhl-case: negL [-9223372036854775808]
// lhl-case: negL [5]
// lhl-case: negI [-2147483648]
// lhl-case: negI [0]
// lhl-case: widenLate [2147483647, 1]
// lhl-case: widenEarly [2147483647, 1]
// lhl-case: narrow [4294967296]
// lhl-case: narrow [2147483648]
// lhl-case: narrow [-1]
// lhl-case: narrow [9223372036854775807]
// lhl-case: narrowSum [2147483647, 2147483647]
// lhl-case: compound [2147483647, 1]
// lhl-case: compound [0, 4294967301]
// lhl-case: compoundSub [0, 2147483649]
// lhl-case: incr [9223372036854775806]
// lhl-case: incrInt [2147483647]
// lhl-case: boxedIncr [9223372036854775807]
// lhl-case: boxedIncr [null]
// lhl-case: boxedAdd [1, 2]
// lhl-case: boxedAdd [null, 2]
// lhl-case: minL [-9223372036854775808, 9223372036854775807]
// lhl-case: minI [7, -7]
// lhl-case: minMixed [-1, -2]
// lhl-case: minMixed [-2147483648, 9223372036854775807]
// lhl-case: unboxAdd [9223372036854775807, 1]
// lhl-case: unboxAdd [null, 1]
// lhl-case: unboxAdd [1, null]
// lhl-case: unboxEq [128, 128]
// lhl-case: unboxEq [null, 0]
// lhl-case: unboxLess [-1, 0]
// lhl-case: unboxLess [null, 0]
// lhl-case: mixedEq [-1, -1]
// lhl-case: mixedEq [-1, 4294967295]
// lhl-case: limits []
// lhl-case: intLimits []
// lhl-case: cmp [1, 2]
// lhl-case: cmp [2, 2]
// lhl-case: cmp [3, 2]
// lhl-case: cmp [-9223372036854775808, 9223372036854775807]
