// expect-reject: InterpolatedStringExpression
using System;
static class P { static void F(long a) { throw new ArgumentException($"bad {a}"); } }
