// expect-reject: only ASCII identifiers
static class P { static long F\u200Boo(long a) => a + 2; }
