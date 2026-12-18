// expect-reject: qualified type
int f(int i) {
  static const volatile int t[2] = {4, 5};
  return t[i];
}
