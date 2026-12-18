// expect-reject: AttributeList
using System.Runtime.CompilerServices;
static class P { [ModuleInitializer] internal static void Init() { } static long F(long a) => a; }
