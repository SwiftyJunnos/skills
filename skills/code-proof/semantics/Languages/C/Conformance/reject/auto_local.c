// expect-reject: storage class auto
int f(int x) {
  auto int y = x;
  return y;
}
