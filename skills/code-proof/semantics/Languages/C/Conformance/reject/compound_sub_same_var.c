// expect-reject: does not compile
int f(int a) {
  a += (a >>= 2);
  return a;
}
