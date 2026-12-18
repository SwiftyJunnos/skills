// expect-reject: expression outside the slice
static class P { static long F(long a) { long b; long c = (b = a); return c; } }
