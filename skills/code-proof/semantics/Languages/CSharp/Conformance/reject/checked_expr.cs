// expect-reject: CheckedExpression
static class P { static long F(long a) => checked(a + 1); }
