// expect-reject: ConditionalAccessExpression
using System.Collections.Generic;
static class P { static int? F(List<long> xs) => xs?.Count; }
