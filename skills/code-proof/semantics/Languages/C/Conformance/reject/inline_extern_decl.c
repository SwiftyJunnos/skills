// expect-reject: inline function
// An inline definition with an external declaration beside it (C17 6.7.4p7):
// still external linkage, not an internal function.
inline int g(int a);
int g(int a) {
  return a;
}
int f(int a) {
  return g(a);
}
