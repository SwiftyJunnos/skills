// expect-reject: compiler builtin __builtin_popcount
int f(unsigned x) {
  return __builtin_popcount(x);
}
