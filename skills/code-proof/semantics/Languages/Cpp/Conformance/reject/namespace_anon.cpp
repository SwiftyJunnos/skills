// expect-reject: anonymous namespace
namespace { int g(int x) { return x; } }
int f(int x) { return g(x); }
