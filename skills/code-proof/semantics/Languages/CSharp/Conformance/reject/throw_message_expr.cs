// expect-reject: exception constructor arguments must be string literals
using System;
static class P { static void F(long a) { throw new ArgumentException(a > 0 ? "a" : "b"); } }
