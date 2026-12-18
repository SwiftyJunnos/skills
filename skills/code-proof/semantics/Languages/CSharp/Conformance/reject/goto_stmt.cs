// expect-reject: LabeledStatement
static class P { static long F(long a) { l: a = a + 1; if (a < 3) goto l; return a; } }
