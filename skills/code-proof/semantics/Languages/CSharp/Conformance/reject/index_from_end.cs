// expect-reject: IndexExpression
using System.Collections.Generic;
static class P { static long F(List<long> xs) => xs[^1]; }
