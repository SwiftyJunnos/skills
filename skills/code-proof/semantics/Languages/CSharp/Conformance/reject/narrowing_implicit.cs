// expect-reject: CS1503
using System.Collections.Generic;
static class P { static List<long> F(List<long> xs, long i) => xs.GetRange(i, 1); }
