// expect-reject: address-of operator
int f(int a) {
  int *q = &a;
  *q = 2;
  return a;
}
