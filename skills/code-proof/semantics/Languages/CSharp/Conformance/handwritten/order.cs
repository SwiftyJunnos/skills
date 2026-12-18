// Evaluation order: operands left to right, the receiver before the arguments,
// every argument before the call, the index and value of an element store before
// its bounds check; the first exception wins.
using System;
using System.Collections.Generic;

static class Order {
    static long Boom(long code) {
        if (code == 1) throw new InvalidOperationException();
        if (code == 2) throw new ArgumentException();
        return code;
    }
    static long Log(List<long> log, long v) { log.Add(v); return v; }
    static long IndexThenCall(List<long> xs, long c) => xs[3] + Boom(c);
    static long CallThenIndex(List<long> xs, long c) => Boom(c) + xs[3];
    static List<long> RangeArgs(List<long> xs, long c) => xs.GetRange((int)Boom(c), xs[2] > 0 ? 1 : 0);
    static List<long> Sequence() {
        var log = new List<long>();
        long r = Log(log, 1) * 10 + Log(log, 2) - Log(log, 3);
        Log(log, r);
        bool b = Log(log, 4) < Log(log, 5) && Log(log, 6) == 6 || Log(log, 7) == 7;
        Log(log, b ? 1 : 0);
        return log;
    }
    static List<long> StoreOrder(List<long> xs, long c) {
        var log = new List<long>();
        xs[(int)Log(log, 5)] = Log(log, Boom(c));
        return log;
    }
    static long Args(long a, long b, long c) => a * 100 + b * 10 + c;
    static List<long> ArgOrder(List<long> log) {
        long r = Args(Log(log, 1), Log(log, 2), Log(log, 3));
        log.Add(r);
        return log;
    }
    // A store into an alias, then a read through the other name, in one expression.
    static long Interleave(List<long> xs) {
        var ys = xs;
        long before = xs[0];
        ys[0] = 9;
        return before * 10 + xs[0];
    }
}
// lhl-case: IndexThenCall [[1, 2], 1]
// lhl-case: IndexThenCall [[1, 2, 3, 4], 1]
// lhl-case: IndexThenCall [[1, 2, 3, 4], 3]
// lhl-case: CallThenIndex [[1, 2], 2]
// lhl-case: CallThenIndex [[1, 2], 0]
// lhl-case: RangeArgs [[1, 2], 1]
// lhl-case: RangeArgs [[1, 2], 0]
// lhl-case: RangeArgs [[1, 2, 3], 0]
// lhl-case: RangeArgs [[1, 2, 3], 3]
// lhl-case: Sequence []
// lhl-case: StoreOrder [[0], 0]
// lhl-case: StoreOrder [[0, 0, 0, 0, 0, 0], 4]
// lhl-case: StoreOrder [[0], 2]
// lhl-case: ArgOrder [[]]
// lhl-case: Interleave [[3]]
