// expect-reject: __builtin_expect with an expected value other than an integer literal
int f(int x) {
  if (__builtin_expect(x != 0, 1 + 0)) return 1;
  return 0;
}
