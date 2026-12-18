// expect-reject: the same object passed twice
struct v3 { int i, j, k; };
static void add(const struct v3 *a, struct v3 *out) { out->i = a->i + 1; out->j = a->i + 2; }
int f(int x) {
  struct v3 v = { x, 0, 0 };
  add(&v, &v);
  return v.j;
}
