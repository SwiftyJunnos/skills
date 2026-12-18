// expect-reject: UncheckedExpression
static class P { static long F(long a) => unchecked(a + 1); }
