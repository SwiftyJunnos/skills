// expect-reject: ForEachStatement
using System.Collections.Generic;
static class P { static long F(List<long> xs) { long s = 0; foreach (var x in xs) s += x; return s; } }
