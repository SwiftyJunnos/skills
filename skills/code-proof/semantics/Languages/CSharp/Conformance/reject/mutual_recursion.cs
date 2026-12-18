// expect-reject: recursion
static class P {
    static long Even(long n) => n == 0 ? 1 : Odd(n - 1);
    static long Odd(long n) => n == 0 ? 0 : Even(n - 1);
}
