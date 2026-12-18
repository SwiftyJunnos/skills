// expect-reject: the same object passed twice
// out->x is written before in->x is read: in place, the swap loses x.
struct pt { int x, y; };
static void swap(const struct pt *in, struct pt *out) { out->x = in->y; out->y = in->x; }
int f(int a, int b) {
  struct pt p = { a, b };
  swap(&p, &p);
  return p.y;
}
