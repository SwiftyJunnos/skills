// expect-reject: constant `null` of type
using System.Collections.Generic;
static class P { static long F() { List<long>? xs = null; return 0; } }
