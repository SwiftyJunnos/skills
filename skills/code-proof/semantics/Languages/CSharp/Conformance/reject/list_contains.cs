// expect-reject: call of System.Collections.Generic.List<long>.Contains(long)
using System.Collections.Generic;
static class P { static bool F(List<long> xs) => xs.Contains(1); }
