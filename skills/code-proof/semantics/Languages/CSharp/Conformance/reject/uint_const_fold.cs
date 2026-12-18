// expect-reject: in a constant expression
static class P { static long F() => 2147483648 + 1L; }
