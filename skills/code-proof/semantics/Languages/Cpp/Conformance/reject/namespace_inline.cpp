// expect-reject: inline namespace
inline namespace v1 { int g(int x) { return x; } }
int f(int x) { return g(x); }
