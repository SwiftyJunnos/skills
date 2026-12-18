// expect-reject: object creation
using System.Collections.Generic;
static class P { static List<long> F() => new List<long>(10); }
