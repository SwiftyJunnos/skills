// expect-reject: the same object passed twice
// Iteration k reads a[k] after iteration k-1 wrote it.
struct blk { int a[4]; };
static void shift(const struct blk *in, struct blk *out) {
  for (int k = 0; k < 3; k++) out->a[k + 1] = in->a[k];
}
int f(int x) {
  struct blk b = { { x, 2, 3, 4 } };
  shift(&b, &b);
  return b.a[3];
}
