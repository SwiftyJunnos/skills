// expect-reject: constant initializer with undefined behaviour
int f(int i) {
  static const int t[2] = {2147483647 * 2 / 2, 1};
  return t[i];
}
