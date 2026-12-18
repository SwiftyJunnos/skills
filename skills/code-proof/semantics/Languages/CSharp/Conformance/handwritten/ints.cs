// int (32-bit) and long (64-bit) arithmetic in the default unchecked context:
// wrap-around, widening in mixed expressions, unchecked narrowing casts.
using System;
using System.Collections.Generic;

static class Ints {
    static long Add(long a, long b) => a + b;
    static long Sub(long a, long b) => a - b;
    static long Mul(long a, long b) => a * b;
    static long Neg(long a) => -a;
    static int AddI(int a, int b) => a + b;
    static int MulI(int a, int b) => a * b;
    static int NegI(int a) => -a;
    // int * int wraps at 32 bits before the widening to long.
    static long MulThenWiden(int a, int b) { long r = a * b; return r; }
    // A long operand makes the whole expression long.
    static long MulWide(int a, int b) { long r = (long)a * b; return r; }
    static int Narrow(long a) => (int)a;
    static long NarrowWiden(long a) => (int)a + 1L;
    static long CountPlusMax(List<long> xs) { long w = xs.Count + int.MaxValue; return w; }
    static bool Cmp(long a, int b) => a < b || a == b && b >= 0;
    static (bool, bool, bool, bool) Rel(long a, long b) => (a <= b, a > b, a != b, a >= b);
    static long Limits() => long.MaxValue + long.MinValue + int.MaxValue - int.MinValue;
    // Constant expressions are folded by the compiler (an overflowing one is error CS0220).
    static long LimitsWrap(long one) => long.MaxValue + one + int.MaxValue;
    static long Compound(long a, int b) {
        a += b;
        a -= 3;
        a *= 2;
        b++;
        ++b;
        b--;
        a += b;
        long c = a;
        c++;
        return c;
    }
    static long MinMax(long a, long b, int c, int d) => Math.Min(a, b) * 2 + Math.Max(c, d) + Math.Min(c, b);
    // 2147483648 alone is a uint literal, converted to long by the compiler (folded).
    static long Literals() { long big = 4294967295L; return 1_000 + 2147483648L + big - 9223372036854775807L - -2147483648; }
}
// lhl-case: Add [9223372036854775807, 1]
// lhl-case: Add [-9223372036854775808, -1]
// lhl-case: Sub [-9223372036854775808, 1]
// lhl-case: Mul [4294967296, 4294967296]
// lhl-case: Mul [-9223372036854775808, -1]
// lhl-case: Mul [3037000500, 3037000500]
// lhl-case: Neg [-9223372036854775808]
// lhl-case: Neg [5]
// lhl-case: AddI [2147483647, 1]
// lhl-case: MulI [2147483647, 2]
// lhl-case: MulI [65536, 65536]
// lhl-case: NegI [-2147483648]
// lhl-case: MulThenWiden [65536, 65536]
// lhl-case: MulThenWiden [-2147483648, -1]
// lhl-case: MulWide [65536, 65536]
// lhl-case: MulWide [-2147483648, -1]
// lhl-case: Narrow [4294967296]
// lhl-case: Narrow [4294967301]
// lhl-case: Narrow [-2147483649]
// lhl-case: Narrow [2147483648]
// lhl-case: Narrow [-9223372036854775808]
// lhl-case: NarrowWiden [6442450943]
// lhl-case: CountPlusMax [[1, 2]]
// lhl-case: CountPlusMax [[]]
// lhl-case: Cmp [-1, 0]
// lhl-case: Cmp [4, 4]
// lhl-case: Cmp [-4, -4]
// lhl-case: Cmp [2147483648, 2147483647]
// lhl-case: Rel [1, 2]
// lhl-case: Rel [2, 2]
// lhl-case: Rel [-9223372036854775808, 9223372036854775807]
// lhl-case: Limits []
// lhl-case: LimitsWrap [1]
// lhl-case: Compound [9223372036854775807, 2147483647]
// lhl-case: Compound [0, -2147483648]
// lhl-case: MinMax [3, -3, 7, -7]
// lhl-case: MinMax [-9223372036854775808, 9223372036854775807, -2147483648, 2147483647]
// lhl-case: Literals []
