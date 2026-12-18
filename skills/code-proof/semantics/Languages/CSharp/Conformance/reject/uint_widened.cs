// expect-reject: uint is not in the slice
static class P { static long F() { long big = 4294967295; return big; } }
