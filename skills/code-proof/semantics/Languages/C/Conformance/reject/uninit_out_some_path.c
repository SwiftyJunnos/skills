// expect-reject: passed as &c to maybe, which may read *out before writing it
static int maybe(int v, int *out) {
  if (v > 0) *out = v;
  return v;
}
int f(int a) {
  int c;
  maybe(a, &c);
  return c;
}
