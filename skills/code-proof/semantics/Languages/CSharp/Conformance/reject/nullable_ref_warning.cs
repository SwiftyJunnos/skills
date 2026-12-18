// expect-reject: nullable warning: CS8600
using System.Collections.Generic;
static class P { static int F(List<long> xs, bool b) { List<long> ys = b ? xs : null; return xs.Count; } }
