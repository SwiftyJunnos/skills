// expect-reject: reserved name _k
static const int _k = 3;
int f(int a) {
  return a + _k;
}
