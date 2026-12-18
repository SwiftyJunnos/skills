// expect-reject: does not compile
int f(int a) {
  const int b = a;
  b += 1;
  return b;
}
