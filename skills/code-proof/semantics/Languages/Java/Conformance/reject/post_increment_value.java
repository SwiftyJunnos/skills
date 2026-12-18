// expect-reject: assignment used as a value
class PostIncrementValue {
    static long f(long a) { long b = a++; return b + a; }
}
