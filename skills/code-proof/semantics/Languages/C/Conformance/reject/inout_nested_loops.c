// expect-reject: the same object passed twice
// The outer loop's second iteration reads elements the first one wrote.
struct blk { int a[4]; };
static void twice(const struct blk *in, struct blk *out) {
  for (int j = 0; j < 2; j++)
    for (int k = 0; k < 4; k++) out->a[k] = in->a[k] + 1;
}
int f(int x) {
  struct blk b = { { x, 2, 3, 4 } };
  twice(&b, &b);
  return b.a[0];
}
