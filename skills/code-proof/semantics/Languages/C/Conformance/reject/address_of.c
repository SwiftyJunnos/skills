// expect-reject: address-of operator
int f(int a) {
  int b[2] = {a, a};
  int c = 0;
  c = 0 [&b[0]];
  return c;
}
