// expect-reject: CS8600
using System.Collections.Generic;
static class P { static int F(List<long> xs) { List<long> ys = null; return xs.Count; } }
