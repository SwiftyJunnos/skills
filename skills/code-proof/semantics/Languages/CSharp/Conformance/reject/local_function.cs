// expect-reject: LocalFunctionStatement
static class P { static long F(long a) { long G() => a; return G(); } }
