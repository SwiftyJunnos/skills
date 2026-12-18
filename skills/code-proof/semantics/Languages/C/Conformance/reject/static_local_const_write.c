// expect-reject: does not compile
int f(int i) {
  static const int t[2] = {4, 5};
  t[i] = 3;
  return t[0];
}
