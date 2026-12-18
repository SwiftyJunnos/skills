// expect-reject: compiler builtin __builtin_ffs
int f(int x) {
  return __builtin_ffs(x);
}
