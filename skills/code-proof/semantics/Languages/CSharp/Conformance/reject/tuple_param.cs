// expect-reject: tuple parameters are not in the slice
static class P { static long F((long, long) t) => t.Item1; }
