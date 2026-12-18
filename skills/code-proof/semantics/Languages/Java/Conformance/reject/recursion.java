// expect-reject: recursion
// The JVM stack limit (StackOverflowError) is not modelled.
class Recursion {
    static long count(long n) {
        if (n <= 0L) return 0L;
        return 1L + count(n - 1L);
    }
}
