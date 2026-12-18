// expect-reject: call of System.Math.Abs(long)
using System;
static class P { static long F(long a) => Math.Abs(a); }
