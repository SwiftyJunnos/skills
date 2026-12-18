// expect-reject: TryStatement
using System;
static class P { static long F(long a) { try { return a; } catch (Exception) { return 0; } } }
