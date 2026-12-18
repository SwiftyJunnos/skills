// expect-reject: compiler builtin __builtin_clzs
int f(unsigned short x) {
  return __builtin_clzs(x);
}
