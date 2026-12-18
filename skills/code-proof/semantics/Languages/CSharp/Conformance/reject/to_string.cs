// expect-reject: call of int.ToString()
using System.Collections.Generic;
static class P { static void G(List<long> xs) { xs.Count.ToString(); } }
