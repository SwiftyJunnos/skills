// expect-reject: call of System.Math.Clamp(long, long, long)
using System;
static class P { static long F(long a) => Math.Clamp(a, 0L, 5L); }
