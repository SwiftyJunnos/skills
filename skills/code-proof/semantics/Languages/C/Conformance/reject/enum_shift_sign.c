// expect-reject: constant initializer with undefined behaviour
enum e { A = 1 << 31 };
int f(int a) {
  return a + A;
}
