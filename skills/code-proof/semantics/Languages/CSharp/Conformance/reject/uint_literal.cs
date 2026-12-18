// expect-reject: uint is not in the slice
static class P { static long F() { long x = 1; return x + 2147483648; } }
