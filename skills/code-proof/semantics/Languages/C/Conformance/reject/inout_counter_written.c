// expect-reject: the same object passed twice
// The counter is changed in the body: two iterations may use one index.
struct blk { int a[4]; };
static void odd(const struct blk *in, struct blk *out) {
  for (int k = 0; k < 3; k++) { out->a[k] = in->a[k] + 1; if (k == 1) k = 0; }
}
int f(int x) {
  struct blk b = { { x, 2, 3, 4 } };
  odd(&b, &b);
  return b.a[0];
}
