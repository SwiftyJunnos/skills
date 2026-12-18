// expect-reject: ThrowExpression
using System;
static class P { static long F(long? a) => a ?? throw new ArgumentException(); }
