// expect-reject: overloads
static class P { static long F(long a) => a; static long F(int a) => a; }
