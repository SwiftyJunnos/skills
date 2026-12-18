// expect-reject: constant initializer outside the slice
int f(int i) {
  static const int k = 3;
  static const int t[2] = {k, 5};
  return t[i];
}
