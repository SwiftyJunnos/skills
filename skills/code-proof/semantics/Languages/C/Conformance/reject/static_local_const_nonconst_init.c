// expect-reject: does not compile
int f(int a) {
  static const int t[2] = {a, 1};
  return t[0];
}
