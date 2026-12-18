// expect-reject: address of a global variable
int g;
int f(int a) {
  return __builtin_add_overflow(a, 1, &g);
}
