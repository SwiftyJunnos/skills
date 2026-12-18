// expect-reject: throw: only
using System;
static class P { static void F() { throw new NotSupportedException(); } }
