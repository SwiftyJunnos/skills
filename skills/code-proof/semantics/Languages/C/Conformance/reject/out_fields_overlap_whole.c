// expect-reject: the same object passed twice
// A field and its enclosing struct as out-arguments: they overlap.
struct pair { int lo; int hi; };
struct t { int top; struct pair in; };
static void w(struct pair *p, int *q) { p->lo = *q; *q = 3; }
int f(int a) {
  struct t v = {a, {a, a}};
  w(&v.in, &v.in.lo);
  return v.in.lo;
}
