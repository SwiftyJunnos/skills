// expect-reject: SuppressNullableWarningExpression
using System.Collections.Generic;
static class P { static int F(List<long> xs) { List<long>? ys = xs; return ys!.Count; } }
