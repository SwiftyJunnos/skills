// expect-reject: the same object passed twice
// in->n is read by every iteration's condition after the body wrote out->n.
struct blk { int a[4]; int n; };
static void g(const struct blk *in, struct blk *out) {
  for (int k = 0; k < in->n; k++) out->n = 1;
}
int f(int x) {
  struct blk b = { { 0, 0, 0, 0 }, x };
  g(&b, &b);
  return b.n;
}
