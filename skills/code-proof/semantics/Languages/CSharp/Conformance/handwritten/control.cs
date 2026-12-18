// if/else, while, do-while, for (several initialisers and steps), break, continue,
// &&, || and ! with short-circuit, conditional expressions, void methods, throw.
using System;
using System.Collections.Generic;

static class Control {
    static long Classify(long x) {
        if (x < 0) return -1;
        else if (x == 0) return 0;
        else if (x > 100 && x != 200) return 2;
        return 1;
    }
    static long Loops(int n) {
        long s = 0;
        for (int i = 0, j = n; i < j; i++, j--) {
            if (i == 2) continue;
            if (s > 1000) break;
            s += i * j;
        }
        int k = 0;
        do { k++; s += k; if (k == 3) continue; } while (k < n);
        while (true) {
            s -= 1;
            if (s < 50) break;
        }
        return s;
    }
    static int Nested(int n) {
        int c = 0;
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                if (j > i) break;
                if ((i + j) * 1 == 3) continue;
                c++;
            }
        }
        return c;
    }
    static int InfiniteFor(int n) {
        int i = 0;
        for (;;) { i++; if (i >= n) break; }
        return i;
    }
    // The right operand is not evaluated when the left decides.
    static bool Short(List<long> xs, bool a) => a && xs[5] == 0 || !a || xs[7] == 1;
    static long Cond(bool a, long x) => a ? x : !a ? -x : 0;
    static void Check(long x) {
        if (x > 10) throw new InvalidOperationException("too big");
        if (x < -10) throw new ArgumentOutOfRangeException("x", "too small");
        if (x == 0) throw new Exception();
        if (x == 1) throw new ArgumentException();
    }
    static long CallsVoid(long x) {
        Check(x);
        Check(x - 1);
        return x;
    }
    static long Forever() {
        long i = 0;
        while (true) { i++; }
    }
    static bool Bools(bool a, bool b) => (a == b) != (a != !b);
}
// lhl-case: Classify [-5]
// lhl-case: Classify [0]
// lhl-case: Classify [200]
// lhl-case: Classify [201]
// lhl-case: Classify [7]
// lhl-case: Loops [0]
// lhl-case: Loops [6]
// lhl-case: Loops [100]
// lhl-case: Nested [5]
// lhl-case: Nested [0]
// lhl-case: InfiniteFor [10]
// lhl-case: InfiniteFor [-10]
// lhl-case: Short [[], false]
// lhl-case: Short [[], true]
// lhl-case: Short [[0, 0, 0, 0, 0, 0], true]
// lhl-case: Short [[0, 0, 0, 0, 0, 1, 0, 1], true]
// lhl-case: Cond [true, 4]
// lhl-case: Cond [false, 4]
// lhl-case: Check [11]
// lhl-case: Check [-11]
// lhl-case: Check [0]
// lhl-case: Check [1]
// lhl-case: Check [5]
// lhl-case: CallsVoid [5]
// lhl-case: CallsVoid [2]
// lhl-case: CallsVoid [1]
// lhl-case: Bools [true, false]
// lhl-case: Bools [true, true]
// lhl-case: Forever []
