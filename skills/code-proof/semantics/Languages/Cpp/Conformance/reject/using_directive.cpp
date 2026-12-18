// expect-reject: using declaration or directive
namespace ns { int g(int x) { return x; } }
using namespace ns;
int f(int x) { return g(x); }
