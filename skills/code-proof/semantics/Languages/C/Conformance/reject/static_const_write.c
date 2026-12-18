// expect-reject: does not compile
static const int t[2] = {1, 2};
int f(int a) {
  t[0] = a;
  return t[0];
}
