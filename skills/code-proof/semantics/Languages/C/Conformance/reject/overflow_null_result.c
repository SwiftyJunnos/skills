// expect-reject: result of __builtin_add_overflow other than &x or a pointer parameter
int f(int a) {
  return __builtin_add_overflow(a, 1, (int *)0);
}
