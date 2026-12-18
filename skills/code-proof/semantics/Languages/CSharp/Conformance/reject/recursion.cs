// expect-reject: recursion
static class P { static long F(long n) { if (n <= 0) return 0; return F(n - 1) + 1; } }
