// expect-reject: is not in the slice
using System.Collections.Generic;
static class P { static long? F(List<long?> xs) => xs[0]; }
