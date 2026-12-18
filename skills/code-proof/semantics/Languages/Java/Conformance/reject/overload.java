// expect-reject: overloaded method f
class Overload {
    static long f(long a) { return a; }
    static long f(long a, long b) { return a + b; }
}
