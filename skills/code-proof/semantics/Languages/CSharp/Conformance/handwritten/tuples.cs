// Value tuples: literals, named and ItemN elements, nesting, copies, deconstruction
// into new and existing variables and discards, swaps, tuples of nullables.
using System;
using System.Collections.Generic;

static class Tuples {
    static (long, long) Swap(long a, long b) {
        (a, b) = (b, a);
        return (a, b);
    }
    static (long lo, long hi) Order(long a, long b) => a < b ? (a, b) : (b, a);
    static long Named(long a, long b) {
        var t = Order(a, b);
        return t.hi - t.lo + t.Item1 * 0;
    }
    static ((int, long?), bool) Nest(int a, long? b) => ((a, b), b.HasValue);
    static long? Inner(int a, long? b) {
        var n = Nest(a, b);
        var m = n;
        return n.Item1.Item2 ?? m.Item1.Item1;
    }
    static (List<long> chunk, long? rest) Split(List<long> xs, int k) =>
        (xs.GetRange(0, k), k < xs.Count ? xs.Count - k : null);
    static long Deconstruct(List<long> xs) {
        var (c, r) = Split(xs, 1);
        (List<long> c2, long? r2) = Split(xs, 0);
        long? r3;
        List<long> c3;
        (c3, r3) = Split(xs, xs.Count);
        var (_, r4) = Split(xs, 1);
        return c.Count * 1000 + (r ?? -1) * 100 + c2.Count * 10 + (r3 ?? 7) + (r4 ?? 0);
    }
    static (int, int, int, int, int, int, int) Seven(int a) => (a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6);
    static int SevenSum(int a) {
        var s = Seven(a);
        return s.Item1 + s.Item7;
    }
    static (bool, (long, (long?, List<long>))) Deep(long a) => (a > 0, (a, (null, new List<long> { a })));
    // 64 scalar fields of long? (1 KiB): the largest tuple type the frontend admits
    // (Analyser.MaxTupleLeaves).
    static long? Largest(long? a) {
        var t1 = (a, a, a, a);
        var t2 = (t1, t1, t1, t1);
        var t3 = (t2, t2, t2, t2);
        var u = t3;
        return u.Item4.Item4.Item4 + t3.Item1.Item2.Item3;
    }
}
// lhl-case: Swap [1, 2]
// lhl-case: Order [5, -5]
// lhl-case: Order [-5, 5]
// lhl-case: Named [9, 2]
// lhl-case: Nest [3, null]
// lhl-case: Nest [3, 4]
// lhl-case: Inner [3, null]
// lhl-case: Inner [3, -9223372036854775808]
// lhl-case: Split [[1, 2, 3], 1]
// lhl-case: Split [[1, 2, 3], 3]
// lhl-case: Split [[1, 2, 3], 4]
// lhl-case: Deconstruct [[1, 2, 3]]
// lhl-case: Deconstruct [[1]]
// lhl-case: Deconstruct [[]]
// lhl-case: Seven [2147483647]
// lhl-case: SevenSum [2147483640]
// lhl-case: Deep [3]
// lhl-case: Deep [-3]
// lhl-case: Largest [21]
// lhl-case: Largest [null]
