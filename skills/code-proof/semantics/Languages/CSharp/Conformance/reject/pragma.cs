// expect-reject: PragmaWarningDirectiveTrivia
#pragma warning disable CS0219
static class P { static long F(long a) { long u = 1; return a; } }
