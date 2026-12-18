// int? and long?: lifted operators, ==/!= null, HasValue, Value, ??, casts.
using System;

static class Nullables {
    static long? Plus(long? a, long? b) => a + b;
    static long? Times(long? a, int? b) => a * b;
    static long? Negate(long? a) => -a;
    static bool Less(long? a, long? b) => a < b;
    static bool LessEq(long? a, long b) => a <= b;
    static bool Eq(long? a, int? b) => a == b;
    static bool Ne(long? a, long? b) => a != b;
    static bool IsNull(long? a) => a == null;
    static bool NotNull(int? a) => null != a;
    static bool Has(long? a) => a.HasValue;
    static long Value(long? a) => a.Value;
    static long Cast(long? a) => (long)a;
    static int CastNarrow(long? a) => (int)a;
    static int? NullableNarrow(long? a) => (int?)a;
    static long Or(long? a, long b) => a ?? b;
    static long? OrNull(long? a, long? b) => a ?? b;
    static long OrChain(int? a, long? b) => a ?? b ?? -1;
    static long? Pick(bool c, long x) => c ? x : null;
    static long? PickNull(bool c, long x) => c ? null : x + 1;
    static long? Bump(long? a) {
        a++;
        a += 10;
        a *= 2;
        long? b = a;
        b -= 1;
        return b;
    }
    static long? Widen(int? a) { long? b = a; return b; }
    static int? Wrap(int? a) => a + 1;
}
// lhl-case: Plus [1, 2]
// lhl-case: Plus [null, 2]
// lhl-case: Plus [9223372036854775807, 1]
// lhl-case: Times [null, null]
// lhl-case: Times [4294967296, 2147483647]
// lhl-case: Negate [null]
// lhl-case: Negate [-9223372036854775808]
// lhl-case: Less [null, 1]
// lhl-case: Less [1, null]
// lhl-case: Less [null, null]
// lhl-case: Less [0, 1]
// lhl-case: LessEq [null, 0]
// lhl-case: LessEq [0, 0]
// lhl-case: Eq [null, null]
// lhl-case: Eq [null, 0]
// lhl-case: Eq [5, 5]
// lhl-case: Eq [4294967296, 0]
// lhl-case: Ne [null, null]
// lhl-case: Ne [null, 5]
// lhl-case: Ne [5, 5]
// lhl-case: IsNull [null]
// lhl-case: IsNull [0]
// lhl-case: NotNull [null]
// lhl-case: NotNull [-1]
// lhl-case: Has [null]
// lhl-case: Has [7]
// lhl-case: Value [null]
// lhl-case: Value [7]
// lhl-case: Cast [null]
// lhl-case: Cast [-7]
// lhl-case: CastNarrow [null]
// lhl-case: CastNarrow [4294967297]
// lhl-case: NullableNarrow [null]
// lhl-case: NullableNarrow [4294967297]
// lhl-case: Or [null, 3]
// lhl-case: Or [4, 3]
// lhl-case: OrNull [null, null]
// lhl-case: OrNull [null, 3]
// lhl-case: OrChain [null, null]
// lhl-case: OrChain [null, 9]
// lhl-case: OrChain [-2147483648, 9]
// lhl-case: Pick [true, 3]
// lhl-case: Pick [false, 3]
// lhl-case: PickNull [true, 3]
// lhl-case: PickNull [false, 9223372036854775807]
// lhl-case: Bump [null]
// lhl-case: Bump [1]
// lhl-case: Bump [9223372036854775807]
// lhl-case: Widen [null]
// lhl-case: Widen [-2147483648]
// lhl-case: Wrap [2147483647]
// lhl-case: Wrap [null]
