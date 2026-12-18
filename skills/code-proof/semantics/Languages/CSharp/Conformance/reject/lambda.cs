// expect-reject: ParenthesizedLambdaExpression
using System;
static class P { static long F(long a) { Func<long> g = () => a; return g(); } }
