// expect-reject: compiler builtin __builtin_clzg
int f(unsigned x) {
  return __builtin_clzg(x, 32);
}
