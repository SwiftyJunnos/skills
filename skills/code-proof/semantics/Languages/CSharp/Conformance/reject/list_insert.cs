// expect-reject: call of System.Collections.Generic.List<long>.Insert(int, long)
using System.Collections.Generic;
static class P { static void F(List<long> xs) { xs.Insert(0, 1); } }
