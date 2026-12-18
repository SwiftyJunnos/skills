// Control flow and evaluation order: if/else, while, for (several initialisers and
// updates), break, continue, return from inside loops, short-circuit && and ||,
// the conditional operator (a numeric conditional unboxes: NullPointerException),
// left-to-right evaluation of operands and arguments against throws, records,
// void methods, and throw of java.lang exceptions.
import java.util.ArrayList;
import java.util.List;

class Control {
    record Pair(long a, Long b) {}
    record Box(List<Long> xs, Pair p, boolean f) {}

    static long sumTo(long n) {
        long s = 0L;
        for (long i = 0L; i < n; i++) {
            if (i == 3L) continue;
            if (i > 6L) break;
            s += i;
        }
        return s;
    }
    static int twoVars(int n) {
        int r = 0;
        for (int i = 0, j = n; i < j; i++, j--) {
            r = r + 1;
        }
        return r;
    }
    static long firstNeg(List<Long> xs) {
        int i = 0;
        while (i < xs.size()) {
            if (xs.get(i) < 0L) {
                return xs.get(i);
            }
            i++;
        }
        return 0L;
    }
    static int nestedBreak(int n) {
        int c = 0;
        for (int i = 0; i < n; i++) {
            int j = 0;
            while (true) {
                if (j >= i) break;
                j++;
                c++;
            }
        }
        return c;
    }
    static boolean shortAnd(List<Long> xs) { return xs != null && xs.size() > 0; }
    static boolean shortOr(List<Long> xs) { return xs == null || xs.isEmpty(); }
    static boolean logic(boolean a, boolean b) { return !a && b || a && !b; }
    static boolean boolEq(boolean a, boolean b) { return a == b; }
    static long condUnbox(boolean c, Long x) { return c ? x : 0L; }
    static Long condBoxed(boolean c, Long x) { return c ? x : null; }
    static Long condMixed(boolean c, long y) { Long r = c ? y + 1 : null; return r; }
    static long condInt(boolean c, int a, long b) { return c ? a : b; }
    static long boom(long x) {
        if (x < 0L) throw new IllegalStateException("neg");
        return x;
    }
    static long order(Long a, long b) { return a + boom(b); }
    static long orderArgs(long b, Long a) { return Math.min(boom(b), a); }
    static long orderList(List<Long> xs, long b) { return xs.get((int) boom(b)); }
    static Pair mkPair(long a, Long b) { return new Pair(a, b); }
    static long pairSum(long a, Long b) { Pair p = new Pair(a, b); return p.a() + p.b(); }
    static Long pairNull() { Pair p = null; return p.b(); }
    static long pairArg(Pair p) { return p.a(); }
    static Box mkBox(List<Long> xs) {
        Box b = new Box(xs, new Pair(1L, null), xs.isEmpty());
        xs.add(4L);
        return b;
    }
    static boolean recordIdentity() {
        Pair p = new Pair(1L, 2L);
        Pair q = new Pair(1L, 2L);
        Pair r = p;
        return p != q && p == r;
    }
    static void check(long x) {
        if (x > 10L) throw new IllegalArgumentException("big");
    }
    static long useVoid(long x) {
        check(x);
        return x;
    }
    static void early(List<Long> xs) {
        if (xs.isEmpty()) return;
        xs.add(0L);
    }
    static List<Long> useEarly(List<Long> xs) {
        early(xs);
        return xs;
    }
    static long throwKinds(int k) {
        if (k == 0) throw new IllegalArgumentException();
        if (k == 1) throw new IllegalStateException("s");
        if (k == 2) throw new IndexOutOfBoundsException("i");
        if (k == 3) throw new NullPointerException();
        if (k == 4) throw new UnsupportedOperationException("u");
        if (k == 5) throw new ArithmeticException("a");
        if (k == 6) throw new RuntimeException("r");
        return k;
    }
    static long locals(long x) {
        long y;
        if (x > 0L) {
            y = 1L;
        } else {
            y = 2L;
        }
        final long z = y + x;
        ;
        { long w = z; y = w; }
        return y;
    }
}
// lhl-case: sumTo [10]
// lhl-case: sumTo [0]
// lhl-case: twoVars [7]
// lhl-case: twoVars [-3]
// lhl-case: firstNeg [[1, 2, -3, -4]]
// lhl-case: firstNeg [[1, null]]
// lhl-case: firstNeg [[]]
// lhl-case: nestedBreak [5]
// lhl-case: shortAnd [null]
// lhl-case: shortAnd [[1]]
// lhl-case: shortOr [null]
// lhl-case: shortOr [[1]]
// lhl-case: logic [true, false]
// lhl-case: logic [true, true]
// lhl-case: boolEq [false, false]
// lhl-case: condUnbox [true, null]
// lhl-case: condUnbox [false, null]
// lhl-case: condUnbox [true, -5]
// lhl-case: condBoxed [true, null]
// lhl-case: condMixed [true, 9223372036854775807]
// lhl-case: condMixed [false, 0]
// lhl-case: condInt [true, -1, 5]
// lhl-case: order [null, -1]
// lhl-case: order [1, -1]
// lhl-case: orderArgs [-1, null]
// lhl-case: orderArgs [1, null]
// lhl-case: orderList [null, -1]
// lhl-case: orderList [null, 0]
// lhl-case: mkPair [1, null]
// lhl-case: pairSum [1, 2]
// lhl-case: pairSum [1, null]
// lhl-case: pairNull []
// lhl-case: mkBox [[]]
// lhl-case: recordIdentity []
// lhl-case: useVoid [3]
// lhl-case: useVoid [11]
// lhl-case: useEarly [[]]
// lhl-case: useEarly [[1]]
// lhl-case: throwKinds [0]
// lhl-case: throwKinds [1]
// lhl-case: throwKinds [2]
// lhl-case: throwKinds [3]
// lhl-case: throwKinds [4]
// lhl-case: throwKinds [5]
// lhl-case: throwKinds [6]
// lhl-case: throwKinds [7]
// lhl-case: locals [5]
// lhl-case: locals [-5]
// lhl-case: pairArg [null]
