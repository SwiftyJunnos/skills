// expect-reject: __builtin_expect with an expected value other than an integer literal
int f(int x, int c) {
  if (__builtin_expect(x != 0, c)) return 1;
  return 0;
}
