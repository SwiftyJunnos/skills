// expect-reject: CheckedStatement
static class P { static long F(long a) { checked { a = a + 1; } return a; } }
