// expect-reject: AttributeList
using System;
static class P { [Obsolete] static long F(long a) => a; }
