// expect-reject: only ASCII identifiers
static class P { static long \u0046oo(long a) => a + 1; }
