// expect-reject: recursion
class MutualRecursion {
    static long even(long n) { return n == 0L ? 1L : odd(n - 1L); }
    static long odd(long n) { return n == 0L ? 0L : even(n - 1L); }
}
