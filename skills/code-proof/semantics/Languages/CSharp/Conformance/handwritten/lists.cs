// List<long>: a reference type. Aliases see writes; GetRange copies; AddRange of
// itself doubles; == is reference equality; indexer and GetRange bounds errors.
using System;
using System.Collections.Generic;

static class Lists {
    static long At(List<long> xs, int i) => xs[i];
    static List<long> Range(List<long> xs, int i, int n) => xs.GetRange(i, n);
    static int Count(List<long> xs) => xs.Count;
    static List<long> Literal(long a) => new List<long> { a, a + 1, -a };
    static List<long> Empty() => new List<long>();
    static List<long> Alias(List<long> xs) {
        var ys = xs;
        ys.Add(9);
        ys[0] = -1;
        return xs;
    }
    static (List<long>, List<long>) CopyIsIndependent(List<long> xs) {
        var c = xs.GetRange(0, xs.Count);
        c.Add(5);
        xs[0] = 100;
        return (xs, c);
    }
    static List<long> SelfAddRange(List<long> xs) {
        xs.AddRange(xs);
        return xs;
    }
    static List<long> AddRangeOther(List<long> xs, List<long> ys) {
        xs.AddRange(ys);
        ys.Add(0);
        return xs;
    }
    static (bool, bool, bool) Equality(List<long> xs) {
        var ys = xs;
        var zs = new List<long>();
        zs.AddRange(xs);
        return (xs == ys, xs == zs, xs != zs);
    }
    // The callee mutates the caller's list through its parameter.
    static void Push(List<long> xs, long v) { xs.Add(v); }
    static List<long> Mutated(List<long> xs) {
        Push(xs, 4);
        Push(xs, xs.Count);
        return xs;
    }
    static long Store(List<long> xs, int i, long v) {
        xs[i] = v;
        return xs[i] + xs.Count;
    }
    // A tuple copy keeps the list reference.
    static List<long> TupleAlias(List<long> xs) {
        var t = (xs, 1L);
        var u = t;
        u.Item1.Add(42);
        return t.Item1;
    }
    static List<long> Build(int n) {
        var acc = new List<long>();
        for (int i = 0; i < n; i++) acc.Add(i * i);
        return acc;
    }
    static long Sum(List<long> xs) {
        long s = 0;
        int i = 0;
        while (i < xs.Count) { s += xs[i]; i++; }
        return s;
    }
}
// lhl-case: At [[1, 2, 3], 0]
// lhl-case: At [[1, 2, 3], 2]
// lhl-case: At [[1, 2, 3], 3]
// lhl-case: At [[1, 2, 3], -1]
// lhl-case: At [[], 0]
// lhl-case: At [[1], -2147483648]
// lhl-case: Range [[1, 2, 3], 0, 3]
// lhl-case: Range [[1, 2, 3], 1, 1]
// lhl-case: Range [[1, 2, 3], 3, 0]
// lhl-case: Range [[1, 2, 3], 2, 2]
// lhl-case: Range [[1, 2, 3], 4, 0]
// lhl-case: Range [[1, 2, 3], -1, 1]
// lhl-case: Range [[1, 2, 3], 0, -1]
// lhl-case: Range [[1, 2, 3], -1, -1]
// lhl-case: Range [[1, 2, 3], 2147483647, 1]
// lhl-case: Range [[1, 2, 3], 1, 2147483647]
// lhl-case: Range [[], 0, 0]
// lhl-case: Count [[]]
// lhl-case: Count [[5, 6, 7]]
// lhl-case: Literal [9223372036854775807]
// lhl-case: Literal [-9223372036854775808]
// lhl-case: Empty []
// lhl-case: Alias [[1, 2]]
// lhl-case: Alias [[]]
// lhl-case: CopyIsIndependent [[1, 2]]
// lhl-case: CopyIsIndependent [[]]
// lhl-case: SelfAddRange [[4, 5]]
// lhl-case: SelfAddRange [[]]
// lhl-case: AddRangeOther [[1], [2, 3]]
// lhl-case: Equality [[1]]
// lhl-case: Mutated [[]]
// lhl-case: Store [[1, 2], 1, 7]
// lhl-case: Store [[1, 2], 2, 7]
// lhl-case: Store [[1, 2], -1, 7]
// lhl-case: TupleAlias [[]]
// lhl-case: Build [0]
// lhl-case: Build [5]
// lhl-case: Build [-3]
// lhl-case: Sum [[9223372036854775807, 1, 5]]
// lhl-case: Sum [[]]
