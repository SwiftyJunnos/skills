// expect-reject: the same object passed twice or read beside the call
struct v3 { int i, j, k; };
static int geti(struct v3 v) { return v.i; }
static void set(int a, struct v3 *out) { out->i = a; }
int f(int x) {
  struct v3 v = { x, 0, 0 };
  set(geti(v), &v);
  return v.i;
}
