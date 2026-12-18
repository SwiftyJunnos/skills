// Names the harness or the framework also use: the class is called Math and declares
// Min, Count, Main, Harness and ToString-like names. The harness is a separate
// assembly calling by reflection, and the frontend resolves every name through the
// compiler's semantic model, so nothing here changes what List<long>, the real
// System.Math or the harness mean.
using System;
using System.Collections.Generic;

static class Math {
    static long Min(long a, long b) => a + b;
    static int Count(List<long> xs) => xs.Count * 2;
    static long Harness(long x) => Min(x, 1) + System.Math.Min(x, 1);
    static void Main() { }
    static long Render(List<long> List) => List.Count + Count(List);
    static long Value(long? Value) => Value ?? -1;
    // A verbatim identifier: the method's name is `class`.
    static long @class(long @int) => @int + 1;
}
// lhl-case: Min [3, 4]
// lhl-case: Count [[1, 2, 3]]
// lhl-case: Harness [5]
// lhl-case: Harness [-5]
// lhl-case: Main []
// lhl-case: Render [[1]]
// lhl-case: Value [null]
// lhl-case: Value [8]
// lhl-case: class [41]
